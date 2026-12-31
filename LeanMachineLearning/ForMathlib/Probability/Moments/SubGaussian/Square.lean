/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.SubExponential
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.Symmetrization
import LeanMachineLearning.ForMathlib.Probability.Moments.TailMoment
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.ExpSq
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import TauCeti.Probability.Moments.SubGaussian.ExponentialMoments
public import TauCeti.Probability.Moments.SubGamma
import TauCeti.Probability.Concentration.SubgaussianTail
import TauCeti.Probability.Moments.Bernstein.Moment
import TauCeti.Probability.Moments.SubGaussian.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The centered square of a sub-Gaussian variable is sub-exponential

Talagrand, Appendix A.9. If `X` has a sub-Gaussian mgf with parameter `c` under a probability
measure `μ`, then `X ^ 2 - 𝔼 X ^ 2` has a sub-exponential mgf with variance parameter
`32 c ^ 2` and scale parameter `4 c`. The proof bounds the even moments of `X` and applies
Bernstein's inequality under moment conditions, which gives the sub-gamma form.

* `ProbabilityTheory.HasSubgaussianMGF.integrable_and_integral_le_of_le_mul_exp_sq`: the integral of
  a function that is dominated by `exp (s X ^ 2)`.
* `ProbabilityTheory.HasSubgaussianMGF.integrable_exp_sq_div_and_integral_le`:
  `exp (X ^ 2 / (4 c))` is integrable with `𝔼 exp (X ^ 2 / (4 c)) ≤ √2`.
* `ProbabilityTheory.HasSubgaussianMGF.integrable_and_integral_pow_two_mul_le`: even moments.
* `ProbabilityTheory.HasSubgaussianMGF.hasSubgammaMGF_sq_sub_integral` and
  `ProbabilityTheory.HasSubgaussianMGF.hasSubgammaMGF_integral_sub_sq`: the two sub-gamma bounds.
* `ProbabilityTheory.HasSubgaussianMGF.hasSubexponentialMGF_sq_sub_integral`: the sub-exponential
  form.
* `ProbabilityTheory.HasSubgaussianMGF.measureReal_abs_sum_sq_sub_integral_ge_le_exp`: the tail of
  a sum of independent centered squares.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses, Volume I*, Springer (2011), Appendix A.9.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorems 2.1 and 2.10.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Nat

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Functions that are dominated by the exponential of the square.** Let `X` be sub-Gaussian with
the parameter `v`, and let `0 ≤ F ≤ A exp (s X ^ 2)` with `2 v s < 1`. Then `F` is integrable, and
its integral is at most `A (1 - 2 v s⁺)^(-1/2)`. The number `s` may be negative. -/
theorem HasSubgaussianMGF.integrable_and_integral_le_of_le_mul_exp_sq {X F : Ω → ℝ} {v : ℝ≥0}
    (hX : HasSubgaussianMGF X v μ) (hF : AEStronglyMeasurable F μ) {A s : ℝ} (hs : 2 * v * s < 1)
    (hA : 0 ≤ A) (hF0 : ∀ ω, 0 ≤ F ω) (h : ∀ ω, F ω ≤ A * Real.exp (s * X ω ^ 2)) :
    Integrable F μ ∧ ∫ ω, F ω ∂μ ≤ A * (1 - 2 * v * max s 0) ^ (-1 / 2 : ℝ) := by
  have hs' : 2 * (v : ℝ) * max s 0 < 1 := by
    rcases max_choice s 0 with h | h <;> rw [h]
    · exact hs
    · simp
  have hi := (hX.integrable_exp_mul_sq hs').const_mul A
  have h' (ω : Ω) : F ω ≤ A * Real.exp (max s 0 * X ω ^ 2) := (h ω).trans (by
    gcongr
    exact le_max_left _ _)
  have hFi : Integrable F μ := hi.mono' hF (ae_of_all _ fun ω => by
    rw [Real.norm_of_nonneg (hF0 ω)]; exact h' ω)
  refine ⟨hFi, (integral_mono hFi hi h').trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hX.integral_exp_mul_sq_le (le_max_right _ _) hs') hA

/-- `exp (X ^ 2 / (4 c))` is integrable with integral at most `√2`: the case `s = 1 / (4 c)` of
`HasSubgaussianMGF.integrable_exp_mul_sq` and `HasSubgaussianMGF.integral_exp_mul_sq_le`. -/
theorem HasSubgaussianMGF.integrable_exp_sq_div_and_integral_le {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) (hc : c ≠ 0) :
    Integrable (fun ω => Real.exp (X ω ^ 2 / (4 * c))) μ ∧
      ∫ ω, Real.exp (X ω ^ 2 / (4 * c)) ∂μ ≤ √2 := by
  have hhalf : 2 * (c : ℝ) * (1 / (4 * c)) = 1 / 2 := by
    field_simp
    ring
  have hs : 2 * (c : ℝ) * (1 / (4 * c)) < 1 := by rw [hhalf]; norm_num
  have hsqrt : (1 - 1 / 2 : ℝ) ^ (-1 / 2 : ℝ) = √2 := by
    rw [show (1 - 1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.inv_rpow (by norm_num), Real.sqrt_eq_rpow]
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg (by norm_num), inv_inv]
  have hi := h.integrable_exp_mul_sq hs
  have hle := h.integral_exp_mul_sq_le (by positivity) hs
  simp only [one_div_mul_eq_div, hhalf, hsqrt] at hi hle
  exact ⟨hi, hle⟩

/-- **Even moments of a sub-Gaussian variable**: `𝔼 X ^ (2 k) ≤ 2 k! (2 c) ^ k` for `k ≥ 1`. -/
theorem HasSubgaussianMGF.integrable_and_integral_pow_two_mul_le [IsFiniteMeasure μ] {X : Ω → ℝ}
    {c : ℝ≥0} (h : HasSubgaussianMGF X c μ) {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun ω ↦ X ω ^ (2 * k)) μ ∧
      ∫ ω, X ω ^ (2 * k) ∂μ ≤ 2 * k ! * (2 * c) ^ k := by
  rcases eq_or_ne c 0 with rfl | hc
  · have h0 : (fun ω ↦ X ω ^ (2 * k)) =ᵐ[μ] 0 :=
      (ae_eq_zero_of_hasSubgaussianMGF_zero h).mono fun ω hω ↦ by
        simp [hω, Nat.one_le_iff_ne_zero.1 hk]
    exact ⟨(integrable_zero _ _ _).congr h0.symm, by
      rw [integral_congr_ae h0]; simp [Nat.one_le_iff_ne_zero.1 hk]⟩
  · exact integral_pow_le_of_measureReal_abs_ge_le h.aemeasurable (by positivity)
      (fun u hu ↦ (h.measureReal_abs_ge_le hu.le).trans_eq (by rw [neg_div])) hk

/-- The centered square of a sub-Gaussian variable is sub-gamma on both sides, by Bernstein's
inequality under moment conditions. -/
private theorem HasSubgaussianMGF.hasSubgammaMGF_sq_aux [IsProbabilityMeasure μ] {X : Ω → ℝ}
    {c : ℝ≥0} (h : HasSubgaussianMGF X c μ) :
    TauCeti.HasSubgammaMGF (fun ω ↦ X ω ^ 2 - ∫ ω', X ω' ^ 2 ∂μ) (16 * c ^ 2) (2 * c) μ ∧
      TauCeti.HasSubgammaMGF (fun ω ↦ ∫ ω', X ω' ^ 2 ∂μ - X ω ^ 2) (16 * c ^ 2) 0 μ := by
  have hm : AEMeasurable (fun ω ↦ X ω ^ 2) μ := h.aemeasurable.pow_const 2
  have hpow {q : ℕ} (hq : 1 ≤ q) :
      ∫⁻ ω, ENNReal.ofReal ((X ω ^ 2) ^ q) ∂μ ≤ ((2 * q ! * (2 * c) ^ q : ℝ≥0) : ℝ≥0∞) := by
    obtain ⟨hi, hle⟩ := h.integrable_and_integral_pow_two_mul_le hq
    simp only [← pow_mul]
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun ω ↦ (even_two_mul q).pow_nonneg _), ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hle)
  have h2 : ∫⁻ ω, ENNReal.ofReal ((X ω ^ 2) ^ 2) ∂μ ≤ ((16 * c ^ 2 : ℝ≥0) : ℝ≥0∞) :=
    (hpow one_le_two).trans_eq (by congr 1; rw [Nat.factorial_two]; push_cast; ring)
  constructor
  · have := iIndepFun.hasSubgammaMGF_sum_sub_of_moment_le (X := fun (_ : Unit) ω ↦ X ω ^ 2)
      (s := Finset.univ) (v := 16 * c ^ 2) (c := 2 * c) .of_subsingleton (fun _ _ ↦ hm)
      (by simpa using h2) fun q hq ↦ ?_
    · simpa using this
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ q by lia)
      simp only [max_eq_left (sq_nonneg _), Finset.univ_unique, Finset.sum_singleton]
      refine (hpow (by lia)).trans_eq ?_
      congr 1
      rw [Nat.add_sub_cancel, pow_add, eq_div_iff two_ne_zero]
      ring
  · have := iIndepFun.hasSubgammaMGF_sum_sub_of_moment_le (X := fun (_ : Unit) ω ↦ -X ω ^ 2)
      (s := Finset.univ) (v := 16 * c ^ 2) (c := 0) .of_subsingleton (fun _ _ ↦ hm.neg)
      (by simpa using h2) fun q hq ↦ ?_
    · simpa [integral_neg, neg_add_eq_sub] using this
    · have h0 (ω : Ω) : max (-X ω ^ 2) 0 = 0 := max_eq_right (neg_nonpos.2 (sq_nonneg _))
      simp [h0, show q ≠ 0 by lia]

/-- **The centered square of a sub-Gaussian variable is sub-gamma.** If `X` is sub-Gaussian with
parameter `c`, then `X ^ 2 - 𝔼 X ^ 2` is sub-gamma with variance factor `16 c ^ 2` and scale
`2 c`. -/
theorem HasSubgaussianMGF.hasSubgammaMGF_sq_sub_integral [IsProbabilityMeasure μ] {X : Ω → ℝ}
    {c : ℝ≥0} (h : HasSubgaussianMGF X c μ) :
    TauCeti.HasSubgammaMGF (fun ω ↦ X ω ^ 2 - ∫ ω', X ω' ^ 2 ∂μ) (16 * c ^ 2) (2 * c) μ :=
  h.hasSubgammaMGF_sq_aux.1

/-- If `X` is sub-Gaussian with parameter `c`, then the lower tail of `X ^ 2` is Gaussian:
`𝔼 X ^ 2 - X ^ 2` is sub-gamma with variance factor `16 c ^ 2` and scale `0`. -/
theorem HasSubgaussianMGF.hasSubgammaMGF_integral_sub_sq [IsProbabilityMeasure μ] {X : Ω → ℝ}
    {c : ℝ≥0} (h : HasSubgaussianMGF X c μ) :
    TauCeti.HasSubgammaMGF (fun ω ↦ ∫ ω', X ω' ^ 2 ∂μ - X ω ^ 2) (16 * c ^ 2) 0 μ :=
  h.hasSubgammaMGF_sq_aux.2

/-- **The centered square of a sub-Gaussian variable is sub-exponential.** If `X` has a
sub-Gaussian mgf with parameter `c` under a probability measure `μ`, then `X ^ 2 - 𝔼 X ^ 2` has a
sub-exponential mgf with parameters `(32 c ^ 2, 4 c)`. -/
theorem HasSubgaussianMGF.hasSubexponentialMGF_sq_sub_integral [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF X c μ) :
    HasSubexponentialMGF (fun ω => X ω ^ 2 - ∫ ω', X ω' ^ 2 ∂μ) (32 * (c : ℝ) ^ 2) (4 * c) μ := by
  have key (t : ℝ) (ht : 4 * (c : ℝ) * |t| ≤ 1) :
      Integrable (fun ω ↦ Real.exp (t * (X ω ^ 2 - ∫ ω', X ω' ^ 2 ∂μ))) μ ∧
        mgf (fun ω ↦ X ω ^ 2 - ∫ ω', X ω' ^ 2 ∂μ) μ t ≤ Real.exp (32 * c ^ 2 * t ^ 2 / 2) := by
    rcases le_total 0 t with h0 | h0
    · rw [abs_of_nonneg h0] at ht
      have hct : ((2 * c : ℝ≥0) : ℝ) * t < 1 := by push_cast; linarith
      refine ⟨h.hasSubgammaMGF_sq_sub_integral.integrable_exp_mul h0 hct,
        (h.hasSubgammaMGF_sq_sub_integral.mgf_le h0 hct).trans (Real.exp_le_exp.2 ?_)⟩
      push_cast at hct ⊢
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg (sq_nonneg ((c : ℝ) * t)) (sub_nonneg.2 ht)]
    · rw [abs_of_nonpos h0] at ht
      have h0' : 0 ≤ -t := neg_nonneg.2 h0
      have hct : ((0 : ℝ≥0) : ℝ) * -t < 1 := by simp
      have he (ω : Ω) : -t * (∫ ω', X ω' ^ 2 ∂μ - X ω ^ 2) =
          t * (X ω ^ 2 - ∫ ω', X ω' ^ 2 ∂μ) := by ring
      have h1 := h.hasSubgammaMGF_integral_sub_sq.integrable_exp_mul h0' hct
      have h2 := h.hasSubgammaMGF_integral_sub_sq.mgf_le h0' hct
      simp only [mgf, he] at h1 h2
      refine ⟨h1, h2.trans (Real.exp_le_exp.2 ?_)⟩
      push_cast
      rw [neg_sq, zero_mul, sub_zero]
      linarith [mul_nonneg (sq_nonneg (c : ℝ)) (sq_nonneg t)]
  exact ⟨fun t ht ↦ (key t ht).1, fun t ht ↦ (key t ht).2⟩

/-- **Bernstein's inequality for a sum of centered squares.** Let `Z i`, `i ∈ J`, be independent and
sub-Gaussian with parameters `c i ≤ b`. Then for `s ≥ 0`
`ℙ(s ≤ |∑ i ∈ J, (Z i ^ 2 - 𝔼 Z i ^ 2)|) ≤ 2 exp (-s ^ 2 / (32 ∑ i ∈ J, c i ^ 2 + 4 b s))`. -/
theorem HasSubgaussianMGF.measureReal_abs_sum_sq_sub_integral_ge_le_exp [IsProbabilityMeasure μ]
    {ι : Type*} {Z : ι → Ω → ℝ} {c : ι → ℝ≥0} {b : ℝ≥0} (h_indep : iIndepFun Z μ) {J : Finset ι}
    (h : ∀ i ∈ J, HasSubgaussianMGF (Z i) (c i) μ) (hb : ∀ i ∈ J, c i ≤ b) {s : ℝ} (hs : 0 ≤ s) :
    μ.real {ω | s ≤ |∑ i ∈ J, (Z i ω ^ 2 - ∫ ω', Z i ω' ^ 2 ∂μ)|} ≤
      2 * Real.exp (-(s ^ 2 / (32 * ∑ i ∈ J, (c i : ℝ) ^ 2 + 4 * b * s))) := by
  have h1 := TauCeti.HasSubgammaMGF.sum_of_iIndepFun
    (h_indep.comp (fun i x ↦ x ^ 2 - ∫ ω', Z i ω' ^ 2 ∂μ) fun i ↦
      (measurable_id.pow_const 2).sub_const _) (s := J) (c₀ := 2 * b)
    (fun i hi ↦ (h i hi).hasSubgammaMGF_sq_sub_integral) fun i hi ↦ by gcongr; exact hb i hi
  have h2 := TauCeti.HasSubgammaMGF.sum_of_iIndepFun
    (h_indep.comp (fun i x ↦ ∫ ω', Z i ω' ^ 2 ∂μ - x ^ 2) fun i ↦
      (measurable_id.pow_const 2).const_sub _) (s := J) (c₀ := 2 * b)
    (fun i hi ↦ (h i hi).hasSubgammaMGF_integral_sub_sq) fun _ _ ↦ zero_le
  have hsub : {ω | s ≤ |∑ i ∈ J, (Z i ω ^ 2 - ∫ ω', Z i ω' ^ 2 ∂μ)|} ⊆
      {ω | s ≤ ∑ i ∈ J, (Z i ω ^ 2 - ∫ ω', Z i ω' ^ 2 ∂μ)} ∪
        {ω | s ≤ ∑ i ∈ J, (∫ ω', Z i ω' ^ 2 ∂μ - Z i ω ^ 2)} := fun ω hω ↦ by
    refine (le_abs.1 (show s ≤ |_| from hω)).imp id fun h ↦ ?_
    rw [← Finset.sum_neg_distrib] at h
    simpa only [Set.mem_ofPred_eq, neg_sub] using h
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [two_mul]
  refine add_le_add ((h1.measureReal_ge_le hs).trans_eq ?_) ((h2.measureReal_ge_le hs).trans_eq ?_)
  all_goals
    push_cast
    rw [← Finset.mul_sum]
    congr 3
    ring

/-- **Bernstein tail for sums of centered squares.** Let `Z i`, `i ∈ J`, be independent
sub-Gaussian variables with common parameter `c`. Then for every real `s`
`ℙ(s ≤ |∑ i ∈ J, (Z i ^ 2 - 𝔼 Z i ^ 2)|) ≤ 2 exp (-min (s ^ 2 / (1600 c ^ 2 |J|)) (s / (16 c)))`
(for `s < 0` the right-hand side is at least `2`). The bound
`measureReal_abs_sum_sq_sub_integral_ge_le_exp` has better constants; this one is Talagrand's
form. -/
theorem HasSubgaussianMGF.measureReal_abs_sum_sq_sub_integral_ge_le [IsProbabilityMeasure μ]
    {ι : Type*} {Z : ι → Ω → ℝ} {c : ℝ≥0} (h_indep : iIndepFun Z μ)
    (h : ∀ i, HasSubgaussianMGF (Z i) c μ) (J : Finset ι) (s : ℝ) :
    μ.real {ω | s ≤ |∑ i ∈ J, (Z i ω ^ 2 - ∫ ω', Z i ω' ^ 2 ∂μ)|} ≤
      2 * Real.exp (-min (s ^ 2 / (2 * (J.card * (800 * (c : ℝ) ^ 2))))
        (s / (2 * (8 * (c : ℝ))))) := by
  rcases lt_or_ge s 0 with hs0 | hs
  · -- for `s < 0` the right-hand side is at least `2`
    have h2 : 1 ≤ Real.exp (-min (s ^ 2 / (2 * (J.card * (800 * (c : ℝ) ^ 2))))
        (s / (2 * (8 * (c : ℝ))))) := by
      refine Real.one_le_exp (neg_nonneg.2 ((min_le_right _ _).trans ?_))
      exact div_nonpos_of_nonpos_of_nonneg hs0.le (by positivity)
    calc _ ≤ (1 : ℝ) := measureReal_le_one
      _ ≤ _ := by linarith
  have hind : iIndepFun (fun i ω => Z i ω ^ 2 - ∫ ω', Z i ω' ^ 2 ∂μ) μ :=
    h_indep.comp (fun i x => x ^ 2 - ∫ ω', Z i ω' ^ 2 ∂μ) fun i =>
      (measurable_id.pow_const 2).sub_const _
  have hsum := HasSubexponentialMGF.sum_of_iIndepFun (b := 8 * (c : ℝ)) hind (V := fun _ => 800 *
    (c : ℝ) ^ 2) J fun i _ => (h i).hasSubexponentialMGF_sq_sub_integral.mono (by gcongr; norm_num)
      (by gcongr; norm_num)
  have := hsum.measure_abs_ge_le hs
  simpa only [Finset.sum_apply, Finset.sum_const, nsmul_eq_mul] using this

end ProbabilityTheory
