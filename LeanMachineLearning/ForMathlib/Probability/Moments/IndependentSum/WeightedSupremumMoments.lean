/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.PowMemLp
import LeanMachineLearning.ForMathlib.Probability.Concentration.SupremumVariance
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.WickFormula
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.CenteredSupremumMoments
import LeanMachineLearning.ForMathlib.Probability.OrnsteinUhlenbeck.PolynomialMoments
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Suprema of weighted sums of independent variables

Let `Y i` be independent variables and let `Z = ⨆ t, ∑ i, a i t * Y i` for a countable family of
weights with `|a i t| ≤ A i`. We bound the variance of `Z` and the moments of its upper deviation by
the norms of the vector `A` and the norms of the `Y i` in `L²` and in `L^q`. If `Y i` is a
polynomial in a Gaussian variable, then the norm in `L²` is enough, because of Gaussian
hypercontractivity. The case `Y i = X i ^ 4 - 3` is in the book of Boucheron, Lugosi and Massart.

## Main results

* `MeasureTheory.eLpNorm_rpow_sum_enorm_rpow`: the norm in `L^q` of the `ℓ^q` norm of finitely many
  functions.
* `ProbabilityTheory.evariance_iSup_sum_mul_le`: the variance of the supremum.
* `ProbabilityTheory.eLpNorm_posPart_iSup_sum_mul_sub_integral_le`: its upper deviation.
* `ProbabilityTheory.eLpNorm_posPart_iSup_sum_mul_eval_sub_integral_le`: polynomials in Gaussian
  variables.
* `ProbabilityTheory.eLpNorm_sum_mul_eval_le`: one weighted sum of such polynomials.
* `ProbabilityTheory.eLpNorm_pow_four_sub_three`: the norm of `X ^ 4 - 3` in `L²`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercises 15.6 and 15.8.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Polynomial

/-- The norm in `L^q` of the `ℓ^q` norm of finitely many functions is the `ℓ^q` norm of their norms
in `L^q`. -/
theorem MeasureTheory.eLpNorm_rpow_sum_enorm_rpow {α ι ε : Type*} [MeasurableSpace α]
    {μ : Measure α} [TopologicalSpace ε] [ContinuousENorm ε] {s : Finset ι} {f : ι → α → ε}
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) {q : ℝ} (hq : 0 < q) :
    eLpNorm (fun x => (∑ i ∈ s, ‖f i x‖ₑ ^ q) ^ q⁻¹) (ENNReal.ofReal q) μ =
      (∑ i ∈ s, eLpNorm (f i) (ENNReal.ofReal q) μ ^ q) ^ q⁻¹ := by
  have hm (i : ι) (hi : i ∈ s) : AEMeasurable (fun x => ‖f i x‖ₑ ^ q) μ :=
    (hf i hi).eNorm.pow_const q
  refine (ENNReal.rpow_left_injective hq.ne') ?_
  beta_reduce
  rw [ENNReal.rpow_inv_rpow hq.ne', ← TauCeti.lintegral_rpow_eq_eLpNorm_ofReal_rpow
    ((Finset.aemeasurable_fun_sum s hm).pow_const _) hq]
  simp_rw [ENNReal.rpow_inv_rpow hq.ne']
  rw [lintegral_finsetSum' s hm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [TauCeti.lintegral_rpow_eq_eLpNorm_ofReal_rpow (hf i hi).eNorm hq]
  exact congrArg (· ^ q) (eLpNorm_eNorm _ (hf i hi))

namespace ProbabilityTheory

variable {ι T : Type*} [Fintype ι] [Countable T] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  {P : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)] {g : ∀ i, X i → ℝ} {a : ι → T → ℝ}
  {A : ι → ℝ≥0} {σ M : ℝ≥0∞}

omit [Fintype ι] [Countable T] [∀ i, IsProbabilityMeasure (P i)] in
private lemma lintegral_sq_mul_le (hg : ∀ i, Measurable (g i)) (ha : ∀ i t, ‖a i t‖ₑ ≤ A i)
    (hσ : ∀ i, eLpNorm (g i) 2 (P i) ≤ σ) (i : ι) :
    ∫⁻ y, ⨆ t, ENNReal.ofReal ((a i t * g i y) ^ 2) ∂P i ≤ (A i * σ) ^ 2 := by
  calc ∫⁻ y, ⨆ t, ENNReal.ofReal ((a i t * g i y) ^ 2) ∂P i
      ≤ ∫⁻ y, (A i : ℝ≥0∞) ^ 2 * ‖g i y‖ₑ ^ 2 ∂P i := by
        refine lintegral_mono fun y => iSup_le fun t => ?_
        rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ← Real.eNorm_eq_ofReal_abs, ← mul_pow]
        refine pow_le_pow_left ((eNorm_mul _ _).trans_le ?_) 2
        exact mul_le_mul_left (ha i t) _
    _ = (A i * eLpNorm (g i) 2 (P i)) ^ 2 := by
        rw [lintegral_const_mul _ ((hg i).eNorm.pow_const 2), mul_pow,
          TauCeti.eLpNorm_two_sq_eq_lintegral (hg i).aestronglyMeasurable]
    _ ≤ (A i * σ) ^ 2 := by gcongr; exact hσ i

omit [Countable T] [∀ i, IsProbabilityMeasure (P i)] in
private lemma sum_lintegral_sq_mul_le (hg : ∀ i, Measurable (g i)) (ha : ∀ i t, ‖a i t‖ₑ ≤ A i)
    (hσ : ∀ i, eLpNorm (g i) 2 (P i) ≤ σ) :
    ∑ i, ∫⁻ y, ⨆ t, ENNReal.ofReal ((a i t * g i y) ^ 2) ∂P i ≤
      σ ^ 2 * ∑ i, (A i : ℝ≥0∞) ^ 2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (lintegral_sq_mul_le hg ha hσ i).trans_eq
    (by rw [mul_pow, mul_comm])

/-- **The variance of the supremum of weighted sums** (Boucheron, Lugosi and Massart,
Exercise 15.8, for any independent variables). Let `Z = ⨆ t, ∑ i, a i t * g i` with
`|a i t| ≤ A i`, where the `g i` are independent and their norms in `L²` are at most `σ`. Then
`Var Z ≤ σ ^ 2 * ∑ i, A i ^ 2`. The `g i` need not be centered. -/
theorem evariance_iSup_sum_mul_le (hg : ∀ i, Measurable (g i)) (ha : ∀ i t, ‖a i t‖ₑ ≤ A i)
    (hσ : ∀ i, eLpNorm (g i) 2 (P i) ≤ σ) :
    evariance (fun x => ⨆ t, ∑ i, a i t * g i (x i)) (Measure.pi P) ≤
      σ ^ 2 * ∑ i, (A i : ℝ≥0∞) ^ 2 :=
  (evariance_iSup_sum_pi_le_sum_lintegral_iSup_sq (f := fun t i y => a i t * g i y)
    fun _ i => (hg i).const_mul _).trans (sum_lintegral_sq_mul_le hg ha hσ)

private lemma ofReal_iSup_le {T : Type*} {u : T → ℝ} {b : ℝ≥0∞}
    (h : ∀ t, ENNReal.ofReal (u t) ≤ b) : ENNReal.ofReal (⨆ t, u t) ≤ b := by
  rcases eq_or_ne b ⊤ with rfl | hb
  · exact le_top
  · exact ENNReal.ofReal_le_of_le_toReal (Real.iSup_le
      (fun t => (ENNReal.ofReal_le_iff_le_toReal hb).1 (h t)) ENNReal.toReal_nonneg)

omit [Countable T] in
private lemma eLpNorm_rpow_sum_enorm_mul_le (hg : ∀ i, Measurable (g i)) {q : ℝ} (hq : 0 < q)
    (hM : ∀ i, eLpNorm (g i) (ENNReal.ofReal q) (P i) ≤ M) :
    eLpNorm (fun x : ∀ i, X i => (∑ i, ‖(A i : ℝ) * g i (x i)‖ₑ ^ q) ^ q⁻¹) (ENNReal.ofReal q)
      (Measure.pi P) ≤ M * (∑ i, (A i : ℝ≥0∞) ^ q) ^ q⁻¹ := by
  rw [eLpNorm_rpow_sum_enorm_rpow (f := fun i (x : ∀ i, X i) => (A i : ℝ) * g i (x i))
    (fun i _ => (((hg i).comp (measurable_pi_apply i)).const_mul _).aestronglyMeasurable) hq,
    ENNReal.rpow_inv_le_iff hq]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le,
    ENNReal.rpow_inv_rpow hq.ne', Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  refine ENNReal.rpow_le_rpow ?_ hq.le
  have h := eLpNorm_comp_measurePreserving (p := ENNReal.ofReal q)
    ((hg i).const_mul (A i : ℝ)).aestronglyMeasurable (measurePreserving_eval P i)
  refine h.trans_le ?_
  have h2 := eLpNorm_const_smul (A i : ℝ) (g i) (ENNReal.ofReal q) (P i)
  simp only [Pi.smul_def, smul_eq_mul, NNReal.eNorm_eq] at h2
  rw [h2, mul_comm]
  gcongr
  exact hM i

private lemma lintegral_iSup_sum_sq_le (hg : ∀ i, Measurable (g i)) :
    ∫⁻ x, ENNReal.ofReal (⨆ t, ∑ i, (a i t * g i (x i)) ^ 2) ∂Measure.pi P ≤
      ∑ i, ∫⁻ y, ⨆ t, ENNReal.ofReal ((a i t * g i y) ^ 2) ∂P i := by
  have hm (i : ι) : Measurable fun y => ⨆ t, ENNReal.ofReal ((a i t * g i y) ^ 2) :=
    .iSup fun t => (((hg i).const_mul _).pow_const 2).ennreal_ofReal
  have he (i : ι) : ∫⁻ y, ⨆ t, ENNReal.ofReal ((a i t * g i y) ^ 2) ∂P i =
      ∫⁻ x, ⨆ t, ENNReal.ofReal ((a i t * g i (x i)) ^ 2) ∂Measure.pi P :=
    ((measurePreserving_eval P i).lintegral_comp (hm i)).symm
  rw [Finset.sum_congr rfl fun i _ => he i, ← lintegral_finsetSum
    (f := fun i (x : ∀ i, X i) => ⨆ t, ENNReal.ofReal ((a i t * g i (x i)) ^ 2)) _
    fun i _ => (hm i).comp (measurable_pi_apply i)]
  refine lintegral_mono fun x => ofReal_iSup_le fun t => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
  exact Finset.sum_le_sum fun i _ =>
    le_iSup (fun t => ENNReal.ofReal ((a i t * g i (x i)) ^ 2)) t

/-- **Upper deviation of the supremum of weighted sums** (Boucheron, Lugosi and Massart,
Exercise 15.8, for any independent centered variables). Let `Z = ⨆ t, ∑ i, a i t * g i` with
`|a i t| ≤ A i`, where the `g i` are independent and centered, with norms at most `σ` in `L²` and at
most `M` in `L^q`. Then, for all real `q ≥ 2` and with `κ = 1.271`,
`‖(Z - E Z)₊‖_q ≤ √(8 * κ * q) * σ * ‖A‖_2 + 4 * κ * q * M * ‖A‖_q`. -/
theorem eLpNorm_posPart_iSup_sum_mul_sub_integral_le (hg : ∀ i, Measurable (g i))
    (h0 : ∀ i, ∫ y, g i y ∂P i = 0) (ha : ∀ i t, ‖a i t‖ₑ ≤ A i)
    (hσ : ∀ i, eLpNorm (g i) 2 (P i) ≤ σ) {q : ℝ} (hq : 2 ≤ q)
    (hM : ∀ i, eLpNorm (g i) (ENNReal.ofReal q) (P i) ≤ M) :
    eLpNorm (fun x => max ((⨆ t, ∑ i, a i t * g i (x i)) -
        ∫ y, ⨆ t, ∑ i, a i t * g i (y i) ∂Measure.pi P) 0) (ENNReal.ofReal q) (Measure.pi P) ≤
      ENNReal.ofReal (2 * 1.271 * q) ^ (1 / 2 : ℝ) *
          (2 * (σ * (∑ i, (A i : ℝ≥0∞) ^ 2) ^ (1 / 2 : ℝ))) +
        ENNReal.ofReal (2 * 1.271 * q) * (2 * (M * (∑ i, (A i : ℝ≥0∞) ^ q) ^ q⁻¹)) := by
  have hq0 : 0 < q := two_pos.trans_le hq
  have hl (t : T) (i : ι) : ∫⁻ y, ENNReal.ofReal ((a i t * g i y) ^ 2) ∂P i ≤
      ∫⁻ y, ⨆ t, ENNReal.ofReal ((a i t * g i y) ^ 2) ∂P i :=
    lintegral_mono fun y => le_iSup (fun t => ENNReal.ofReal ((a i t * g i y) ^ 2)) t
  have hsum : ∑ i, ∫⁻ y, ⨆ t, ENNReal.ofReal ((a i t * g i y) ^ 2) ∂P i ≤
      (σ * (∑ i, (A i : ℝ≥0∞) ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := by
    refine (sum_lintegral_sq_mul_le hg ha hσ).trans_eq ?_
    rw [mul_pow, ← ENNReal.rpow_mul_natCast]
    norm_num
  have hsqrt (b : ℝ≥0∞) : (b ^ 2) ^ (1 / 2 : ℝ) = b := by
    rw [← ENNReal.rpow_natCast_mul]; norm_num
  have hsup (i : ι) (hi : i ∈ Finset.univ) : (A i : ℝ≥0∞) ≤ (∑ i, (A i : ℝ≥0∞) ^ q) ^ q⁻¹ :=
    (ENNReal.le_rpow_inv_iff hq0).2 (Finset.single_le_sum_of_canonicallyOrdered
      (f := fun i => (A i : ℝ≥0∞) ^ q) hi)
  have hσM (i : ι) : eLpNorm (g i) 2 (P i) ≤ M :=
    (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofNat_le_ofReal.2 hq)).trans (hM i)
  refine (eLpNorm_posPart_iSup_sum_sub_integral_le_of_centered (f := fun i t y => a i t * g i y)
    (s := (σ * (∑ i, (A i : ℝ≥0∞) ^ 2) ^ (1 / 2 : ℝ)) ^ 2)
    (m := (M * (∑ i, (A i : ℝ≥0∞) ^ q) ^ q⁻¹) ^ 2)
    (W := fun x => (∑ i, ‖(A i : ℝ) * g i (x i)‖ₑ ^ q) ^ q⁻¹)
    (fun i t => (hg i).const_mul _) (fun i t => by rw [integral_const_mul, h0, mul_zero])
    (fun i y => ⟨A i * |g i y|, ?_⟩)
    (fun t => (Finset.sum_le_sum fun i _ => hl t i).trans hsum) (fun i t => ?_) ?_
    (.of_forall fun x i t => ?_) hq).trans ?_
  · rintro - ⟨t, rfl⟩
    beta_reduce
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (eNorm_le_coe.1 (ha i t)) (abs_nonneg _)
  · refine ((hl t i).trans (lintegral_sq_mul_le hg ha hσM i)).trans ?_
    rw [mul_comm M]
    gcongr
    exact hsup i (Finset.mem_univ i)
  · exact ((Finset.measurable_fun_sum _ fun i _ => ((((hg i).comp (measurable_pi_apply i)).const_mul
      _).eNorm.pow_const q)).pow_const _).aemeasurable
  · rw [ENNReal.le_rpow_inv_iff hq0]
    refine le_trans ?_ (Finset.single_le_sum_of_canonicallyOrdered
      (f := fun i => ‖(A i : ℝ) * g i (x i)‖ₑ ^ q) (Finset.mem_univ i))
    rw [eNorm_mul, eNorm_mul, NNReal.eNorm_eq]
    gcongr
    exact ha i t
  · rw [hsqrt, hsqrt, two_mul (σ * _), two_mul (M * _)]
    gcongr
    · exact (ENNReal.rpow_le_rpow ((lintegral_iSup_sum_sq_le hg).trans hsum)
        one_half_pos.le).trans_eq (hsqrt _)
    · exact eLpNorm_rpow_sum_enorm_mul_le hg hq0 hM

/-! ### Polynomials in Gaussian variables -/

variable {γ : ι → Measure ℝ} [∀ i, IsGaussian (γ i)] {p : ι → ℝ[X]} {k : ℕ} {q : ℝ}

private lemma totalDegree_toMvPolynomial_le {κ : Type*} (P : ℝ[X]) (i : κ) :
    (P.toMvPolynomial i).totalDegree ≤ P.natDegree := by
  rw [Polynomial.toMvPolynomial, Polynomial.aeval_eq_sum_range]
  refine MvPolynomial.totalDegree_finsetSum_le fun n hn => ?_
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  rw [MvPolynomial.totalDegree_X_pow]
  exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)

private lemma integrable_eval (P : ℝ[X]) (ν : Measure ℝ) [IsGaussian ν] :
    Integrable (fun y => P.eval y) ν := by
  rw [IsGaussian.eq_gaussianReal ν ‹_›]
  simp_rw [Polynomial.eval_eq_sum_range]
  exact integrable_finsetSum _ fun n _ => (TauCeti.integrable_pow_gaussianReal _ _ n).const_mul _

private lemma integral_sum_mul_eval_eq_zero (h0 : ∀ i, ∫ y, (p i).eval y ∂γ i = 0) {b : ι → ℝ} :
    ∫ x, ∑ i, b i * (p i).eval (x i) ∂Measure.pi γ = 0 := by
  have hi (i : ι) : Integrable (fun x : ι → ℝ => b i * (p i).eval (x i)) (Measure.pi γ) :=
    ((measurePreserving_eval γ i).integrable_comp_of_integrable
      (integrable_eval (p i) (γ i))).const_mul (b i)
  rw [integral_finsetSum _ fun i _ => hi i]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_const_mul, integral_comp_eval (μ := γ) (f := fun y => (p i).eval y)
    (p i).continuous.aestronglyMeasurable, h0, mul_zero]

omit [Fintype ι] in
private lemma eLpNorm_eval_le (hp : ∀ i, (p i).natDegree ≤ k)
    (hσ : ∀ i, eLpNorm (fun y => (p i).eval y) 2 (γ i) ≤ σ) (hq : 2 ≤ q) (i : ι) :
    eLpNorm (fun y => (p i).eval y) (ENNReal.ofReal q) (γ i) ≤
      ENNReal.ofReal ((q - 1) ^ ((k : ℝ) / 2)) * σ :=
  (HasGaussianLaw.eLpNorm_eval_le (X := id) (P := γ i)
    ⟨aemeasurable_id, by rw [Measure.map_id]; infer_instance⟩ hq (p i) (hp i)).trans
    (mul_le_mul_right (hσ i) _)

/-- **Upper deviation of the supremum of weighted sums of polynomials in independent Gaussian
variables** (Boucheron, Lugosi and Massart, Exercise 15.8, there for `p i = X ^ 4 - 3`). Let
`Z = ⨆ t, ∑ i, a i t * p i (x i)` with `|a i t| ≤ A i`, where the `p i (x i)` are centered, of
degree at most `k` and with norms at most `σ` in `L²`. Then, for all real `q ≥ 2` and with
`κ = 1.271`,
`‖(Z - E Z)₊‖_q ≤ √(8 * κ * q) * σ * ‖A‖_2 + 4 * κ * q * (q - 1) ^ (k / 2) * σ * ‖A‖_q`. -/
theorem eLpNorm_posPart_iSup_sum_mul_eval_sub_integral_le (hp : ∀ i, (p i).natDegree ≤ k)
    (h0 : ∀ i, ∫ y, (p i).eval y ∂γ i = 0) (ha : ∀ i t, ‖a i t‖ₑ ≤ A i)
    (hσ : ∀ i, eLpNorm (fun y => (p i).eval y) 2 (γ i) ≤ σ) (hq : 2 ≤ q) :
    eLpNorm (fun x => max ((⨆ t, ∑ i, a i t * (p i).eval (x i)) -
        ∫ y, ⨆ t, ∑ i, a i t * (p i).eval (y i) ∂Measure.pi γ) 0) (ENNReal.ofReal q)
        (Measure.pi γ) ≤
      ENNReal.ofReal (2 * 1.271 * q) ^ (1 / 2 : ℝ) *
          (2 * (σ * (∑ i, (A i : ℝ≥0∞) ^ 2) ^ (1 / 2 : ℝ))) +
        ENNReal.ofReal (2 * 1.271 * q) * (2 * (ENNReal.ofReal ((q - 1) ^ ((k : ℝ) / 2)) * σ *
          (∑ i, (A i : ℝ≥0∞) ^ q) ^ q⁻¹)) :=
  eLpNorm_posPart_iSup_sum_mul_sub_integral_le (g := fun i y => (p i).eval y)
    (fun i => (p i).continuous.measurable) h0 ha hσ hq (eLpNorm_eval_le hp hσ hq)

/-- **Moments of a weighted sum of polynomials in independent Gaussian variables** (Boucheron,
Lugosi and Massart, Exercise 15.6, there for `p i = X ^ 4 - 3`). Let the `p i (x i)` be centered, of
degree at most `k` and with norms at most `σ` in `L²`. Then
`‖∑ i, b i * p i (x i)‖_q ≤ (q - 1) ^ (k / 2) * σ * ‖b‖_2` for all real `q ≥ 2`. -/
theorem eLpNorm_sum_mul_eval_le (hp : ∀ i, (p i).natDegree ≤ k)
    (h0 : ∀ i, ∫ y, (p i).eval y ∂γ i = 0) (b : ι → ℝ)
    (hσ : ∀ i, eLpNorm (fun y => (p i).eval y) 2 (γ i) ≤ σ) (hq : 2 ≤ q) :
    eLpNorm (fun x => ∑ i, b i * (p i).eval (x i)) (ENNReal.ofReal q) (Measure.pi γ) ≤
      ENNReal.ofReal ((q - 1) ^ ((k : ℝ) / 2)) *
        (σ * (∑ i, ‖b i‖ₑ ^ 2) ^ (1 / 2 : ℝ)) := by
  have hX : IsGaussianProcess (fun i (x : ι → ℝ) => x i) (Measure.pi γ) :=
    iIndepFun.isGaussianProcess_of_hasGaussianLaw
      (fun i => ⟨(measurable_pi_apply i).aemeasurable, by
        rw [(measurePreserving_eval γ i).map_eq]; infer_instance⟩)
      (iIndepFun_pi fun _ => aemeasurable_id)
  have hm : Measurable fun x : ι → ℝ => ∑ i, b i * (p i).eval (x i) := by fun_prop
  have h2 : eLpNorm (fun x => ∑ i, b i * (p i).eval (x i)) 2 (Measure.pi γ) ≤
      σ * (∑ i, ‖b i‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
    have h := evariance_iSup_sum_mul_le (T := Unit) (P := γ) (g := fun i y => (p i).eval y)
      (a := fun i _ => b i) (A := fun i => ‖b i‖₊) (fun i => (p i).continuous.measurable)
      (fun _ _ => le_rfl) hσ
    simp only [ciSup_const, evariance, integral_sum_mul_eval_eq_zero h0, sub_zero] at h
    rw [← TauCeti.eLpNorm_two_sq_eq_lintegral hm.aestronglyMeasurable] at h
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (h.trans_eq ?_)
    rw [mul_pow, ← ENNReal.rpow_mul_natCast]
    norm_num
    rfl
  have h := hX.eLpNorm_eval_le hq (∑ i, MvPolynomial.C (b i) * (p i).toMvPolynomial i)
    (MvPolynomial.totalDegree_finsetSum_le fun i _ => (MvPolynomial.totalDegree_mul _ _).trans
      (by simpa using (totalDegree_toMvPolynomial_le (p i) i).trans (hp i)))
  simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_toMvPolynomial] at h
  exact h.trans (mul_le_mul_right h2 _)

/-- The norm of `X ^ 4 - 3` in `L²`, for a standard Gaussian variable, is `√96`. -/
theorem eLpNorm_pow_four_sub_three :
    eLpNorm (fun y : ℝ => y ^ 4 - 3) 2 (gaussianReal 0 1) = ENNReal.ofReal √96 := by
  have hi (n : ℕ) := TauCeti.integrable_pow_gaussianReal 0 1 n
  have hsq (y : ℝ) : (y ^ 4 - 3) ^ 2 = y ^ (2 * 4) - 6 * y ^ (2 * 2) + 9 := by ring
  have hmem : MemLp (fun y : ℝ => y ^ 4 - 3) 2 (gaussianReal 0 1) :=
    (memLp_pow_gaussianReal 0 1 4 ENNReal.ofNat_ne_top).sub (memLp_const 3)
  rw [hmem.eLpNorm_two_eq_ofReal_sqrt_integral]
  simp only [Real.norm_eq_abs, sq_abs, hsq]
  have hd : Integrable (fun y : ℝ => y ^ (2 * 4) - 6 * y ^ (2 * 2)) (gaussianReal 0 1) :=
    (hi _).sub ((hi _).const_mul 6)
  rw [integral_add hd (integrable_const _),
    integral_sub (hi _) ((hi _).const_mul 6), integral_const_mul]
  simp only [integral_pow_gaussianReal_even]
  norm_num [Nat.factorial]

end ProbabilityTheory
