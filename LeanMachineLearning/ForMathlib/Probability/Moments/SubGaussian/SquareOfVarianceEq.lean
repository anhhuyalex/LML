/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Moments.SubGamma
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.Square
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Squares of sub-Gaussian variables whose variance is the variance proxy

Let `X` be sub-Gaussian with the parameter `v`, and let `𝔼 X² = v`. Centered Gaussian variables and
random signs are examples, and also sums `∑ i, a i * ε i` of independent random signs. Then `X²` is
controlled as in the Gaussian case.

## Main results

* `ProbabilityTheory.HasSubgaussianMGF.integral_pow_four_le_of_integral_sq_eq`: `𝔼 X⁴ ≤ 3 v²`.
* `ProbabilityTheory.HasSubgaussianMGF.hasSubgammaMGF_sq_sub`: `X² - v` is sub-gamma with the
  variance factor `2 v²` and the scale `2 v`. This holds without the condition on the variance.
* `ProbabilityTheory.HasSubgaussianMGF.hasSubgammaMGF_sub_sq_of_integral_sq_eq`: the same for
  `v - X²`.

For other variances see `ProbabilityTheory.HasSubgaussianMGF.hasSubgammaMGF_sq_sub_integral`, with
the variance factor `16 v²`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Section 2.4 for the chi-squared distribution.
-/

open MeasureTheory Real
open scoped NNReal

public section

/-- The Taylor polynomial of order four is a lower bound for `cosh`. -/
private lemma one_add_sq_add_pow_four_le_cosh (y : ℝ) :
    1 + y ^ 2 / 2 + y ^ 4 / 24 ≤ cosh y := by
  have h := sum_le_hasSum (Finset.range 3) (fun i _ ↦ by rw [pow_mul]; positivity)
    (Real.hasSum_cosh y)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith only [h]

/-- The bound for the moment generating function of a centered squared Gaussian variable. -/
private lemma exp_neg_mul_rpow_le {u : ℝ} (hu : 0 ≤ u) (hu' : 2 * u < 1) :
    exp (-u) * (1 - 2 * u) ^ (-1 / 2 : ℝ) ≤ exp (u ^ 2 / (1 - 2 * u)) := by
  have hy : 0 < 1 - 2 * u := by linarith only [hu']
  have h : 0 ≤ log (1 - 2 * u)⁻¹ :=
    log_nonneg ((one_le_inv₀ hy).2 (by linarith only [hu]))
  have h1 := Real.self_le_sinh_iff.2 h
  rw [Real.sinh_log (inv_pos.2 hy), inv_inv, log_inv] at h1
  rw [rpow_def_of_pos hy, ← exp_add, exp_le_exp]
  have h2 : ((1 - 2 * u)⁻¹ - (1 - 2 * u)) / 2 = 2 * u + 2 * (u ^ 2 / (1 - 2 * u)) := by
    field
  linarith only [h1, h2]

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ} {v : ℝ≥0}

/-- **The fourth moment of a sub-Gaussian variable** with the variance `v` equal to its parameter is
at most `3 v²`, with equality for a centered Gaussian variable. -/
theorem HasSubgaussianMGF.integral_pow_four_le_of_integral_sq_eq (h : HasSubgaussianMGF X v μ)
    (hv : ∫ ω, X ω ^ 2 ∂μ = v) : ∫ ω, X ω ^ 4 ∂μ ≤ 3 * v ^ 2 := by
  have h2 : Integrable (fun ω ↦ X ω ^ 2) μ :=
    (h.integrable_and_integral_pow_two_mul_le (k := 1) le_rfl).1
  have h4 : Integrable (fun ω ↦ X ω ^ 4) μ :=
    (h.integrable_and_integral_pow_two_mul_le (k := 2) one_le_two).1
  have key (l : ℝ) (hl : 0 < l) (hl1 : l ^ 2 * v / 2 ≤ 1) :
      ∫ ω, X ω ^ 4 ∂μ ≤ 3 * v ^ 2 + 2 / 3 * v ^ 3 * l ^ 2 := by
    have hint : Integrable (fun ω ↦ cosh (l * X ω)) μ := by
      simp only [cosh_eq, ← neg_mul]
      exact ((h.integrable_exp_mul l).add (h.integrable_exp_mul (-l))).div_const 2
    have hcosh : ∫ ω, cosh (l * X ω) ∂μ ≤ exp (l ^ 2 * v / 2) := by
      simp only [cosh_eq, ← neg_mul]
      rw [integral_div, integral_add (h.integrable_exp_mul l) (h.integrable_exp_mul (-l))]
      have h1 := h.mgf_le l
      have h3 := h.mgf_le (-l)
      rw [neg_sq] at h3
      rw [mgf, mul_comm (v : ℝ)] at h1 h3
      linarith only [h1, h3]
    have hle : ∫ ω, (1 + l ^ 2 / 2 * X ω ^ 2 + l ^ 4 / 24 * X ω ^ 4) ∂μ ≤
        ∫ ω, cosh (l * X ω) ∂μ :=
      integral_mono (((integrable_const _).add (h2.const_mul _)).add (h4.const_mul _)) hint
        fun ω ↦ le_of_eq_of_le (by ring) (one_add_sq_add_pow_four_le_cosh (l * X ω))
    rw [integral_add (f := fun ω ↦ 1 + l ^ 2 / 2 * X ω ^ 2)
        ((integrable_const _).add (h2.const_mul _)) (h4.const_mul _),
      integral_add (integrable_const _) (h2.const_mul _)] at hle
    simp only [integral_const, probReal_univ, one_smul, integral_const_mul, hv] at hle
    have hexp := Real.exp_bound' (by positivity) hl1 (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
    refine le_of_mul_le_mul_left ?_ (show 0 < l ^ 4 / 24 by positivity)
    linarith only [hle, hcosh, hexp]
  have hlim : Filter.Tendsto (fun l : ℝ ↦ 3 * (v : ℝ) ^ 2 + 2 / 3 * v ^ 3 * l ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (3 * (v : ℝ) ^ 2)) := by
    have hc : Continuous fun l : ℝ ↦ 3 * (v : ℝ) ^ 2 + 2 / 3 * v ^ 3 * l ^ 2 := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ l : ℝ in nhdsWithin 0 (Set.Ioi 0), l ^ 2 * v / 2 < 1 := by
    have hc : Continuous fun l : ℝ ↦ l ^ 2 * v / 2 := by fun_prop
    exact ((hc.tendsto 0).eventually_lt_const (by simp)).filter_mono nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [hsmall, self_mem_nhdsWithin] with l hl hl0
  exact key l hl0 hl.le

omit [IsProbabilityMeasure μ] in
/-- **The upper tail of a squared sub-Gaussian variable**: `X² - v` is sub-gamma with the variance
factor `2 v²` and the scale `2 v`, as for a centered Gaussian variable with the variance `v`. -/
theorem HasSubgaussianMGF.hasSubgammaMGF_sq_sub (h : HasSubgaussianMGF X v μ) :
    TauCeti.HasSubgammaMGF (fun ω ↦ X ω ^ 2 - v) (2 * v ^ 2) (2 * v) μ := by
  have hX : AEMeasurable X μ := h.aemeasurable
  refine TauCeti.hasSubgammaMGF_iff.2 fun t ht ht1 ↦ ?_
  push_cast at ht1
  have hF := h.integrable_and_integral_le_of_le_mul_exp_sq (F := fun ω ↦ exp (t * (X ω ^ 2 - v)))
    (A := exp (-(v * t))) (s := t) (by fun_prop) ht1 (exp_pos _).le (fun ω ↦ (exp_pos _).le)
    fun ω ↦ by rw [← exp_add]; exact le_of_eq (by ring_nf)
  refine ⟨hF.1, hF.2.trans ?_⟩
  rw [max_eq_left ht, mul_assoc]
  refine (exp_neg_mul_rpow_le (by positivity) (by linarith only [ht1])).trans_eq ?_
  push_cast
  congr 1
  have : 1 - 2 * (v * t) ≠ 0 := by linarith only [ht1]
  field

/-- **The lower tail of a squared sub-Gaussian variable** with the variance `v` equal to its
parameter: `v - X²` is sub-gamma with the variance factor `2 v²` and the scale `2 v`. -/
theorem HasSubgaussianMGF.hasSubgammaMGF_sub_sq_of_integral_sq_eq (h : HasSubgaussianMGF X v μ)
    (hv : ∫ ω, X ω ^ 2 ∂μ = v) :
    TauCeti.HasSubgammaMGF (fun ω ↦ v - X ω ^ 2) (2 * v ^ 2) (2 * v) μ := by
  have h2 := (h.integrable_and_integral_pow_two_mul_le (k := 1) le_rfl).1
  have h4 := (h.integrable_and_integral_pow_two_mul_le (k := 2) one_le_two).1
  simp only [Nat.reduceMul] at h2 h4
  have hX : AEMeasurable X μ := h.aemeasurable
  have hsq (ω : Ω) : (v - X ω ^ 2) ^ 2 = (v : ℝ) ^ 2 - 2 * v * X ω ^ 2 + X ω ^ 4 := by ring
  have hi := (integrable_const ((v : ℝ) ^ 2)).sub (h2.const_mul (2 * v)) (μ := μ)
  have hL : MemLp (fun ω ↦ v - X ω ^ 2) 2 μ := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
    simp only [hsq]
    exact hi.add h4
  refine (hL.hasSubgammaMGF_of_ae_le (v := 2 * v ^ 2) (b := v) ?_ (.of_forall fun ω ↦ ?_) ?_).mono
    le_rfl ?_
  · rw [integral_sub (integrable_const _) h2, hv]
    simp
  · linarith only [sq_nonneg (X ω)]
  · simp only [hsq]
    rw [integral_add (f := fun ω ↦ (v : ℝ) ^ 2 - 2 * v * X ω ^ 2) hi h4,
      integral_sub (integrable_const _) (h2.const_mul _), integral_const_mul, hv]
    simp only [integral_const, probReal_univ, one_smul]
    push_cast
    linarith only [h.integral_pow_four_le_of_integral_sq_eq hv]
  · rw [div_le_iff₀ three_pos]
    rw [mul_assoc, mul_left_comm]
    exact le_mul_of_one_le_right zero_le (by norm_num)

end ProbabilityTheory
