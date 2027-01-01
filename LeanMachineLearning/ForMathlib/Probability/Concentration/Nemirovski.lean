/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import LeanMachineLearning.ForMathlib.Probability.Distributions.RademacherProduct
import LeanMachineLearning.ForMathlib.Probability.Independence.SignAveraging
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.MaximumSecondMoment
import LeanMachineLearning.ForMathlib.Topology.Instances.ENNReal.Lemmas
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableISup
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqrtCauchySchwarz
import LeanMachineLearning.ForMathlib.Probability.Concentration.SupremumVariance
import LeanMachineLearning.ForMathlib.Probability.Moments.SignedSumEntropy
import LeanMachineLearning.ForMathlib.Probability.Moments.Symmetrization

/-!
# Nemirovski's inequality

Let `x i` be random vectors in `ℝ^d`. Nemirovski's inequality bounds the second moment of the
largest coordinate of `∑ i, x i` by the weak variance `Σ² = 𝔼 max_j ∑ i, x i j ^ 2`, up to a factor
of the order `log d`. For fixed vectors with random signs, this is the bound for the maximum of `d`
sub-Gaussian variables. All integrals have values in `[0, ∞]`, and no moment is assumed.

## Main results

* `ProbabilityTheory.lintegral_iSup_sq_sum_le_of_measurePreserving_zsmul`: the factor is
  `2 (1 + log (2 d))` for laws that are invariant under changes of the signs of the vectors.
* `ProbabilityTheory.lintegral_iSup_sq_sum_pi_le`: the factor is `2 (1 + 4 log (2 d))` for
  independent centered vectors.
* `ProbabilityTheory.lintegral_iSup_sum_le_and_sum_lintegral_iSup_le`: the strong variance
  `V = ∑ i, 𝔼 max_j x i j ^ 2` satisfies `Σ² ≤ V ≤ min(n, d) Σ²`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 11.2, Section 11.2 and Exercise 11.8.
-/

public section

open MeasureTheory Real TauCeti
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {Ω κ ι : Type*} [MeasurableSpace Ω] [Fintype κ] [Fintype ι]

private theorem one_add_log_two_mul_card_nonneg : 0 ≤ 1 + log (2 * Fintype.card κ) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp
  have hd : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos
  linarith [log_nonneg (by linarith : (1 : ℝ) ≤ 2 * Fintype.card κ)]

/-- The second moment of the largest coordinate of a sum of fixed vectors with random signs. -/
private theorem lintegral_iSup_sq_sum_rademacher_le (a : ι → κ → ℝ) :
    ∫⁻ ε : ι → ℝ, ⨆ j, ENNReal.ofReal ((∑ i, ε i * a i j) ^ 2)
        ∂Measure.pi (fun _ ↦ TauCeti.Probability.rademacherMeasure) ≤
      ENNReal.ofReal (2 * (1 + log (2 * Fintype.card κ))) *
        ⨆ j, ENNReal.ofReal (∑ i, a i j ^ 2) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp
  set P := Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = ⨆ j, ∑ i, a i j ^ 2 :=
    ⟨⟨_, Real.iSup_nonneg fun j ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i j)⟩, rfl⟩
  have hle (j : κ) : ∑ i, a i j ^ 2 ≤ c :=
    hc ▸ le_ciSup (f := fun j ↦ ∑ i, a i j ^ 2) (Set.finite_range _).bddAbove j
  have hX (j : κ) : HasSubgaussianMGF (fun ε : ι → ℝ ↦ ∑ i, ε i * a i j) c P := by
    have hind : iIndepFun (fun i (ε : ι → ℝ) ↦ a i j * ε i) P :=
      iIndepFun_pi (μ := fun _ : ι ↦ TauCeti.Probability.rademacherMeasure)
        (X := fun i (x : ℝ) ↦ a i j * x) fun i ↦ (measurable_const_mul _).aemeasurable
    have h1 := HasSubgaussianMGF.sum_of_iIndepFun hind (s := Finset.univ) fun i _ ↦
      (TauCeti.Probability.hasSubgaussianMGF_eval_pi_rademacherMeasure i).const_mul (a i j)
    simp only [mul_comm _ (a _ j)]
    refine ⟨h1.integrable_exp_mul, fun t ↦ (h1.mgf_le t).trans (exp_le_exp.2 ?_)⟩
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_trans (le_of_eq ?_) (hle j)) (sq_nonneg t)) zero_le_two
    rw [NNReal.coe_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (NNReal.coe_mul _ _).trans (mul_one _)
  refine (lintegral_iSup_sq_le_of_hasSubgaussianMGF hX).trans_eq ?_
  rw [mul_right_comm, ENNReal.ofReal_mul (mul_nonneg zero_le_two one_add_log_two_mul_card_nonneg),
    hc]
  rw [ENNReal.iSup_ofReal_of_bddAbove (Set.finite_range _).bddAbove]

/-- **Nemirovski's inequality for symmetric vectors.** Let `x i` be random vectors in `ℝ^d` whose
joint law does not change if some of the `x i` are replaced by `-x i`; for example, independent
vectors with symmetric laws. Then
`𝔼 ‖∑ i, x i‖∞ ^ 2 ≤ 2 (1 + log (2 d)) 𝔼 max_j ∑ i, x i j ^ 2`. -/
theorem lintegral_iSup_sq_sum_le_of_measurePreserving_zsmul {Q : Measure (ι → κ → ℝ)} [SFinite Q]
    (hQ : ∀ s : ι → ℤˣ, MeasurePreserving (fun x i ↦ (s i : ℤ) • x i) Q Q) :
    ∫⁻ x, ⨆ j, ENNReal.ofReal ((∑ i, x i j) ^ 2) ∂Q ≤
      ENNReal.ofReal (2 * (1 + log (2 * Fintype.card κ))) *
        ∫⁻ x, ⨆ j, ENNReal.ofReal (∑ i, x i j ^ 2) ∂Q := by
  refine lintegral_le_mul_lintegral_of_measurePreserving_zsmul hQ (by fun_prop)
    ENNReal.ofReal_ne_top (ae_of_all _ fun x ↦ ?_)
  simpa only [Pi.smul_apply, smul_eq_mul] using lintegral_iSup_sq_sum_rademacher_le x

variable (μ : ι → Measure (κ → ℝ)) [∀ i, IsProbabilityMeasure (μ i)]

omit [Fintype κ] in
/-- If the weak variance is finite, then all coordinates are square integrable. -/
private theorem memLp_two_eval_of_lintegral_iSup_ne_top
    (h : ∫⁻ x, ⨆ j, ENNReal.ofReal (∑ i, x i j ^ 2) ∂Measure.pi μ ≠ ∞) (i : ι) (j : κ) :
    MemLp (fun y : κ → ℝ ↦ y j) 2 (μ i) := by
  refine (memLp_two_iff_integrable_sq (measurable_pi_apply j).aestronglyMeasurable).2
    ⟨((measurable_pi_apply j).pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _),
    ← (measurePreserving_eval μ i).lintegral_comp (by fun_prop)]
  refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) (lt_top_iff_ne_top.2 h)
  exact (ENNReal.ofReal_le_ofReal (Finset.single_le_sum (f := fun i ↦ x i j ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))).trans
      (le_iSup (fun j ↦ ENNReal.ofReal (∑ i, x i j ^ 2)) j)

omit [Fintype κ] in
/-- The largest sum of squares is integrable. -/
private theorem integrable_iSup_sum_sq [Finite κ] (hL : ∀ i j, MemLp (fun y ↦ y j) 2 (μ i)) :
    Integrable (fun x : ι → κ → ℝ ↦ ⨆ j, ∑ i, x i j ^ 2) (Measure.pi μ) := by
  have := Fintype.ofFinite κ
  have hi (i : ι) (j : κ) : Integrable (fun x : ι → κ → ℝ ↦ x i j ^ 2) (Measure.pi μ) :=
    integrable_comp_eval (μ := μ) (i := i) (f := fun y ↦ y j ^ 2) (hL i j).integrable_sq
  refine integrable_iSup_of_abs_le (fun j ↦ Measurable.aemeasurable (by fun_prop))
    (integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hi i j)
    (ae_of_all _ fun x j ↦ ?_)
  rw [abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  exact Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum (f := fun j ↦ x i j ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)

/-- The mean of the largest absolute value of a sum of independent centered vectors. -/
private theorem integral_iSup_abs_sum_pi_le [Nonempty κ] (hL : ∀ i j, MemLp (fun y ↦ y j) 2 (μ i))
    (h0 : ∀ i j, ∫ y, y j ∂μ i = 0) :
    ∫ x, ⨆ j, |∑ i, x i j| ∂Measure.pi μ ≤
      2 * √(2 * log (2 * Fintype.card κ) * ∫ x, ⨆ j, ∑ i, x i j ^ 2 ∂Measure.pi μ) := by
  classical
  have hlog : 0 ≤ log (2 * Fintype.card κ) := log_nonneg (by
    have hd : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos
    linarith)
  have hF (i : ι) : Integrable (fun y : κ → ℝ ↦ ∑ j, |y j|) (μ i) :=
    integrable_finsetSum _ fun j _ ↦ ((hL i j).integrable one_le_two).abs
  have hle (i : ι) : ∀ᵐ y ∂μ i, ∀ j, |y j| ≤ ∑ j, |y j| := ae_of_all _ fun y j ↦
    Finset.single_le_sum (f := fun j ↦ |y j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
  have hm (j : κ) (i : ι) : Measurable fun y : κ → ℝ ↦ y j := measurable_pi_apply j
  have hsym := integral_iSup_abs_sum_sub_integral_le_two_mul μ (f := fun j _ y ↦ y j) hm hF hle
  simp only [h0, sub_zero] at hsym
  have hi (σ : ι → Bool) : Integrable
      (fun x : ι → κ → ℝ ↦ ⨆ j, |∑ i, labelSign (σ i) * x i j|) (Measure.pi μ) := by
    refine integrable_iSup_of_abs_le (fun j ↦ Measurable.aemeasurable (by fun_prop))
      (integrable_finsetSum Finset.univ fun i _ ↦ integrable_comp_eval (hF i))
      (ae_of_all _ fun x j ↦ ?_)
    rw [abs_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    simpa [abs_mul, abs_labelSign] using
      Finset.single_le_sum (f := fun j ↦ |x i j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
  have hmi := integrable_iSup_sum_sq μ hL
  -- for fixed vectors, the sums with random signs are sub-Gaussian
  have hpt (x : ι → κ → ℝ) : ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
      ∑ σ : ι → Bool, ⨆ j, |∑ i, labelSign (σ i) * x i j| ≤
        √(2 * log (2 * Fintype.card κ) * ⨆ j, ∑ i, x i j ^ 2) := by
    have h0' : 0 ≤ ⨆ j, ∑ i, x i j ^ 2 :=
      Real.iSup_nonneg fun j ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have h := average_iSup_abs_sum_labelSign_mul_le_of_cover (a := fun j i ↦ x i j)
      (A := Finset.univ) (r := 0) (D := Real.toNNReal √(⨆ j, ∑ i, x i j ^ 2))
      (fun j ↦ ⟨j, Finset.mem_univ j, by simp⟩) fun j _ ↦ by
        rw [Real.coe_toNNReal _ (sqrt_nonneg _), sq_sqrt h0']
        exact le_ciSup (f := fun j ↦ ∑ i, x i j ^ 2) (Set.finite_range _).bddAbove j
    simp only [Real.coe_toNNReal _ (sqrt_nonneg _), sq_sqrt h0', mul_zero, zero_add,
      Finset.card_univ] at h
    exact h.trans_eq (by rw [mul_right_comm])
  have h0' : 0 ≤ᵐ[Measure.pi μ] fun x ↦ 2 * log (2 * Fintype.card κ) * ⨆ j, ∑ i, x i j ^ 2 :=
    ae_of_all _ fun x ↦ mul_nonneg (by positivity)
      (Real.iSup_nonneg fun j ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  refine hsym.trans ?_
  rw [← Finset.mul_sum, mul_left_comm]
  gcongr
  rw [← integral_finsetSum _ fun σ _ ↦ hi σ, ← integral_const_mul, ← integral_const_mul]
  refine le_trans (integral_mono ((integrable_finsetSum _ fun σ _ ↦ hi σ).const_mul _)
    ((memLp_two_sqrt_of_integrable (hmi.const_mul _) h0').integrable one_le_two) hpt) ?_
  exact integral_sqrt_le_sqrt_integral_of_integrable (hmi.const_mul _) h0'

omit [Fintype κ] in
/-- The variance of the largest absolute value of a sum of independent centered vectors. -/
private theorem memLp_and_variance_iSup_abs_sum_pi_le [Finite κ] [Nonempty κ]
    (hL : ∀ i j, MemLp (fun y ↦ y j) 2 (μ i)) (h0 : ∀ i j, ∫ y, y j ∂μ i = 0) :
    MemLp (fun x : ι → κ → ℝ ↦ ⨆ j, |∑ i, x i j|) 2 (Measure.pi μ) ∧
      Var[fun x : ι → κ → ℝ ↦ ⨆ j, |∑ i, x i j|; Measure.pi μ] ≤
        2 * ∫ x, ⨆ j, ∑ i, x i j ^ 2 ∂Measure.pi μ := by
  have := Fintype.ofFinite κ
  have hmi := integrable_iSup_sum_sq μ hL
  have hi (i : ι) (j : κ) : Integrable (fun x : ι → κ → ℝ ↦ x i j ^ 2) (Measure.pi μ) :=
    integrable_comp_eval (μ := μ) (i := i) (f := fun y ↦ y j ^ 2) (hL i j).integrable_sq
  have hsq (b : Bool) (y : ℝ) : (labelSign b * y) ^ 2 = y ^ 2 := by cases b <;> simp
  have h := memLp_and_variance_iSup_sum_pi_le_of_abs_le (P := μ) (T := κ × Bool)
    (f := fun p _ y ↦ labelSign p.2 * y p.1) (F := fun _ y ↦ ∑ j, |y j|)
    (v := ∫ x, ⨆ j, ∑ i, x i j ^ 2 ∂Measure.pi μ) (fun p i ↦ by fun_prop)
    (fun p i ↦ by rw [integral_const_mul, h0, mul_zero])
    (fun i ↦ memLp_finsetSum _ fun j _ ↦ (hL i j).abs)
    (fun i ↦ ae_of_all _ fun y p ↦ by
      rw [abs_mul, abs_labelSign, one_mul]
      exact Finset.single_le_sum (f := fun j ↦ |y j|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ p.1)) fun p ↦ by
      simp only [hsq]
      have he (i : ι) : ∫ y, y p.1 ^ 2 ∂μ i = ∫ x, x i p.1 ^ 2 ∂Measure.pi μ :=
        (integral_comp_eval (μ := μ) (i := i) (f := fun y ↦ y p.1 ^ 2)
          (hL i p.1).integrable_sq.aestronglyMeasurable).symm
      simp only [he]
      rw [← integral_finsetSum _ fun i _ ↦ hi i p.1]
      exact integral_mono (integrable_finsetSum _ fun i _ ↦ hi i p.1) hmi fun x ↦
        le_ciSup (f := fun j ↦ ∑ i, x i j ^ 2) (Set.finite_range _).bddAbove p.1
  have h1 (x : ι → κ → ℝ) : ⨆ p : κ × Bool, ∑ i, labelSign p.2 * x i p.1 = ⨆ j, |∑ i, x i j| := by
    simp only [← Finset.mul_sum]
    exact iSup_labelSign_mul_eq_iSup_abs (S := fun j ↦ ∑ i, x i j) (Set.finite_range _).bddAbove
  have h2 (x : ι → κ → ℝ) : ⨆ p : κ × Bool, ∑ i, x i p.1 ^ 2 = ⨆ j, ∑ i, x i j ^ 2 :=
    Prod.fst_surjective.iSup_comp fun j ↦ ∑ i, x i j ^ 2
  simp only [hsq, h1, h2, ← two_mul] at h
  exact h

/-- **Nemirovski's inequality for centered vectors** (Boucheron, Lugosi and Massart,
Exercise 11.8). For independent centered random vectors `x i` in `ℝ^d`,
`𝔼 ‖∑ i, x i‖∞ ^ 2 ≤ 2 (1 + 4 log (2 d)) 𝔼 max_j ∑ i, x i j ^ 2`. -/
theorem lintegral_iSup_sq_sum_pi_le (h0 : ∀ i j, ∫ y, y j ∂μ i = 0) :
    ∫⁻ x, ⨆ j, ENNReal.ofReal ((∑ i, x i j) ^ 2) ∂Measure.pi μ ≤
      ENNReal.ofReal (2 * (1 + 4 * log (2 * Fintype.card κ))) *
        ∫⁻ x, ⨆ j, ENNReal.ofReal (∑ i, x i j ^ 2) ∂Measure.pi μ := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp
  have hlog : 0 ≤ log (2 * Fintype.card κ) := log_nonneg (by
    have hd : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos
    linarith)
  rcases eq_or_ne (∫⁻ x, ⨆ j, ENNReal.ofReal (∑ i, x i j ^ 2) ∂Measure.pi μ) ∞ with htop | htop
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  have hL (i : ι) (j : κ) := memLp_two_eval_of_lintegral_iSup_ne_top μ htop i j
  have hmi := integrable_iSup_sum_sq μ hL
  obtain ⟨hZ, hvar⟩ := memLp_and_variance_iSup_abs_sum_pi_le μ hL h0
  have hmean := integral_iSup_abs_sum_pi_le μ hL h0
  have hm0 (x : ι → κ → ℝ) : 0 ≤ ⨆ j, ∑ i, x i j ^ 2 :=
    Real.iSup_nonneg fun j ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  set M := ∫ x, ⨆ j, ∑ i, x i j ^ 2 ∂Measure.pi μ
  have hM : 0 ≤ M := integral_nonneg hm0
  -- the second moment is the variance plus the square of the mean
  have hsecond : ∫ x, (⨆ j, |∑ i, x i j|) ^ 2 ∂Measure.pi μ ≤
      2 * (1 + 4 * log (2 * Fintype.card κ)) * M := by
    have h1 := pow_le_pow_left₀ (integral_nonneg fun x ↦ Real.iSup_nonneg fun j ↦ abs_nonneg _)
      hmean 2
    rw [mul_pow, sq_sqrt (by positivity)] at h1
    rw [variance_eq_sub hZ] at hvar
    simp only [Pi.pow_apply] at hvar
    linarith
  calc ∫⁻ x, ⨆ j, ENNReal.ofReal ((∑ i, x i j) ^ 2) ∂Measure.pi μ
      ≤ ∫⁻ x, ENNReal.ofReal ((⨆ j, |∑ i, x i j|) ^ 2) ∂Measure.pi μ :=
        lintegral_mono fun x ↦ iSup_le fun j ↦ ENNReal.ofReal_le_ofReal
          (sq_le_sq.2 ((le_ciSup (f := fun j ↦ |∑ i, x i j|) (Set.finite_range _).bddAbove j).trans
            (le_abs_self _)))
    _ = ENNReal.ofReal (∫ x, (⨆ j, |∑ i, x i j|) ^ 2 ∂Measure.pi μ) :=
        (ofReal_integral_eq_lintegral_ofReal hZ.integrable_sq
          (ae_of_all _ fun x ↦ sq_nonneg _)).symm
    _ ≤ ENNReal.ofReal (2 * (1 + 4 * log (2 * Fintype.card κ))) * ENNReal.ofReal M := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal hsecond
    _ = _ := by
        rw [ofReal_integral_eq_lintegral_ofReal hmi (ae_of_all _ hm0)]
        simp only [ENNReal.iSup_ofReal_of_bddAbove (Set.finite_range _).bddAbove]

/-- **The strong and the weak variance**: `Σ² ≤ V ≤ n Σ²` and `V ≤ d Σ²`, where
`Σ² = 𝔼 max_j ∑ i, g j i` and `V = ∑ i, 𝔼 max_j g j i`, for `n` indices `i` and `d` indices `j`. -/
theorem lintegral_iSup_sum_le_and_sum_lintegral_iSup_le {P : Measure Ω} {g : κ → ι → Ω → ℝ≥0∞}
    (hg : ∀ j i, Measurable (g j i)) :
    ∫⁻ ω, ⨆ j, ∑ i, g j i ω ∂P ≤ ∑ i, ∫⁻ ω, ⨆ j, g j i ω ∂P ∧
      ∑ i, ∫⁻ ω, ⨆ j, g j i ω ∂P ≤
        (min (Fintype.card ι) (Fintype.card κ) : ℕ) * ∫⁻ ω, ⨆ j, ∑ i, g j i ω ∂P := by
  have h1 : ∑ i, ∫⁻ ω, ⨆ j, g j i ω ∂P = ∫⁻ ω, ∑ i, ⨆ j, g j i ω ∂P :=
    (lintegral_finsetSum _ fun i _ ↦ .iSup fun j ↦ hg j i).symm
  refine ⟨h1 ▸ lintegral_mono fun ω ↦ iSup_le fun j ↦ Finset.sum_le_sum fun i _ ↦
    le_iSup (fun j ↦ g j i ω) j, ?_⟩
  rw [h1, ← lintegral_const_mul _ (.iSup fun j ↦ Finset.measurable_fun_sum _ fun i _ ↦ hg j i)]
  refine lintegral_mono fun ω ↦ ?_
  have hi : ∑ i, ⨆ j, g j i ω ≤ Fintype.card ι * ⨆ j, ∑ i, g j i ω :=
    (Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ iSup_mono fun j ↦
      Finset.single_le_sum (f := fun i ↦ g j i ω) (fun _ _ ↦ zero_le) (Finset.mem_univ i)).trans_eq
        (by rw [nsmul_eq_mul, Finset.card_univ])
  have hj : ∑ i, ⨆ j, g j i ω ≤ Fintype.card κ * ⨆ j, ∑ i, g j i ω := calc
    ∑ i, ⨆ j, g j i ω ≤ ∑ i, ∑ j, g j i ω := Finset.sum_le_sum fun i _ ↦ iSup_le fun j ↦
        Finset.single_le_sum (f := fun j ↦ g j i ω) (fun _ _ ↦ zero_le) (Finset.mem_univ j)
    _ = ∑ j, ∑ i, g j i ω := Finset.sum_comm
    _ ≤ _ := (Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ le_iSup (fun j ↦ ∑ i, g j i ω) j).trans_eq
        (by rw [nsmul_eq_mul, Finset.card_univ])
  rcases min_choice (Fintype.card ι) (Fintype.card κ) with h | h <;> rwa [h]

end ProbabilityTheory
