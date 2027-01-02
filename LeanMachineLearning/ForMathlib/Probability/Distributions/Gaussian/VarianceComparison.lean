/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# Comparison of centred Gaussian laws with different variances

The density of `N(m, v)` is at most `√(w / v)` times the density of `N(m, w)` if `0 < v ≤ w`. So the
average of a nonnegative function under `N(m, v)` is at most `√(w / v)` times its average under
`N(m, w)`. For a standard Gaussian `Z` and `f ≥ 0` this says that `a ↦ a 𝔼 f(a Z)` is monotone on
`[0, ∞)`.

## Main results

* `ProbabilityTheory.gaussianReal_le_smul_gaussianReal`: the comparison of the two laws.
* `ProbabilityTheory.mul_integral_comp_mul_gaussianReal_le`: `a 𝔼 f(a Z) ≤ b 𝔼 f(b Z)` for
  `0 ≤ a ≤ b`.
-/

public section

open MeasureTheory Real
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-- The density of `N(m, v)` is at most `√(w / v)` times the density of `N(m, w)` for
`0 < v ≤ w`. -/
theorem gaussianPDFReal_le_sqrt_mul (m : ℝ) {v w : ℝ≥0} (hv : v ≠ 0) (hvw : v ≤ w) (x : ℝ) :
    gaussianPDFReal m v x ≤ √(w / v) * gaussianPDFReal m w x := by
  have hv0 : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have hvw' : (v : ℝ) ≤ w := by exact_mod_cast hvw
  have hw0 := hv0.trans_le hvw'
  rw [gaussianPDFReal, gaussianPDFReal, ← mul_assoc]
  have e : √(w / v) * (√(2 * π * w))⁻¹ = (√(2 * π * v))⁻¹ := by
    rw [sqrt_div hw0.le, sqrt_mul (by positivity), sqrt_mul (by positivity) (v : ℝ)]
    have := sqrt_pos.2 hw0
    field_simp
  rw [e]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
  rw [neg_div, neg_div, neg_le_neg_iff]
  gcongr

/-- **Comparison of Gaussian laws with the same mean:** `N(m, v) ≤ √(w / v) N(m, w)` for
`0 < v ≤ w`. -/
theorem gaussianReal_le_smul_gaussianReal (m : ℝ) {v w : ℝ≥0} (hv : v ≠ 0) (hvw : v ≤ w) :
    gaussianReal m v ≤ ENNReal.ofReal √(w / v) • gaussianReal m w := by
  rw [gaussianReal_of_var_ne_zero m hv,
    gaussianReal_of_var_ne_zero m (pos_iff_ne_zero.1 ((pos_iff_ne_zero.2 hv).trans_le hvw)),
    ← withDensity_smul _ (measurable_gaussianPDF m w)]
  refine withDensity_mono (.of_forall fun x => ?_)
  rw [Pi.smul_apply, smul_eq_mul]
  simp only [gaussianPDF]
  rw [← ENNReal.ofReal_mul (sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (gaussianPDFReal_le_sqrt_mul m hv hvw x)

/-- For a standard Gaussian `Z` and a nonnegative function `f`, the function `a ↦ a 𝔼 f(a Z)` is
monotone on `[0, ∞)`. Only the average at the larger number has to be finite. -/
theorem mul_integral_comp_mul_gaussianReal_le {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hi : Integrable (fun z => f (b * z)) (gaussianReal 0 1)) :
    a * ∫ z, f (a * z) ∂gaussianReal 0 1 ≤ b * ∫ z, f (b * z) ∂gaussianReal 0 1 := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [zero_mul]
    exact mul_nonneg hab (integral_nonneg fun _ => hf _)
  have hb := ha.trans_le hab
  have hl (c : ℝ) : (gaussianReal 0 1).map (c * ·) = gaussianReal 0 (c ^ 2).toNNReal := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    exact congrArg _ (NNReal.eq (coe_toNNReal _ (sq_nonneg c)).symm)
  have hle : gaussianReal 0 (a ^ 2).toNNReal ≤
      ENNReal.ofReal (b / a) • gaussianReal 0 (b ^ 2).toNNReal := by
    have h := gaussianReal_le_smul_gaussianReal 0 (toNNReal_pos.2 (pow_pos ha 2)).ne'
      (toNNReal_le_toNNReal (pow_le_pow_left₀ ha.le hab 2))
    rwa [coe_toNNReal _ (sq_nonneg a), coe_toNNReal _ (sq_nonneg b), ← div_pow,
      sqrt_sq (by positivity)] at h
  have he {c : ℝ} (hc : 0 < c) := measurableEmbedding_mulLeft₀ hc.ne'
  have hib : Integrable f (gaussianReal 0 (b ^ 2).toNNReal) := by
    rw [← hl, (he hb).integrable_map_iff]
    exact hi
  have e {c : ℝ} (hc : 0 < c) :
      ∫ z, f (c * z) ∂gaussianReal 0 1 = ∫ x, f x ∂gaussianReal 0 (c ^ 2).toNNReal := by
    rw [← hl, (he hc).integral_map]
  rw [e ha, e hb]
  have h := integral_mono_measure hle (.of_forall hf) (hib.smul_measure ENNReal.ofReal_ne_top)
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at h
  calc a * ∫ x, f x ∂gaussianReal 0 (a ^ 2).toNNReal
      ≤ a * (b / a * ∫ x, f x ∂gaussianReal 0 (b ^ 2).toNNReal) := by gcongr
    _ = b * ∫ x, f x ∂gaussianReal 0 (b ^ 2).toNNReal := by
        rw [← mul_assoc, mul_div_cancel₀ _ ha.ne']

end ProbabilityTheory
