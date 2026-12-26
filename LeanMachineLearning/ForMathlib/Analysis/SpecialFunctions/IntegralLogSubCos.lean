/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog

/-!
# The integral of `log (a - b cos θ)` over a period

For `|b| ≤ a`,
`∫ θ in 0..2π, log (a - b cos θ) = 2π log ((a + √(a² - b²)) / 2)`,
including the critical case `|b| = a`, where the integrand is singular.

## Main results

* `Real.integral_log_sub_mul_cos`: the formula.

## References

Poisson's integral; here it is deduced from Mathlib's circle average of `log ‖z - a‖`.
-/

public section

open MeasureTheory Real

namespace Real

/-- For `|b| ≤ a ≠ 0` the function `a - b cos θ` vanishes only on a null set. -/
theorem ae_sub_mul_cos_ne_zero {a b : ℝ} (ha : 0 < a) (h : |b| ≤ a) :
    ∀ᵐ θ : ℝ, a - b * cos θ ≠ 0 := by
  have hcount : {θ : ℝ | sin θ = 0}.Countable := by
    refine (Set.countable_range fun k : ℤ ↦ (k : ℝ) * π).mono fun θ hθ ↦ ?_
    exact sin_eq_zero_iff.1 hθ
  filter_upwards [hcount.ae_notMem volume] with θ hθ h0
  refine hθ (sin_eq_zero_iff_cos_eq.2 ?_)
  have hb : |b| * |cos θ| = a := by rw [← abs_mul, ← sub_eq_zero.1 h0, abs_of_pos ha]
  have hab : |b| = a :=
    le_antisymm h (hb ▸ mul_le_of_le_one_right (abs_nonneg b) (abs_cos_le_one θ))
  rw [hab] at hb
  exact (abs_eq zero_le_one).1 ((mul_eq_left₀ ha.ne').1 hb)

/-- **The integral of `log (a - b cos θ)` over a period**, for `|b| ≤ a`. -/
theorem integral_log_sub_mul_cos {a b : ℝ} (h : |b| ≤ a) :
    ∫ θ in (0 : ℝ)..2 * π, log (a - b * cos θ) = 2 * π * log ((a + √(a ^ 2 - b ^ 2)) / 2) := by
  rcases ((abs_nonneg b).trans h).eq_or_lt with rfl | ha
  · have hb : b = 0 := abs_nonpos_iff.1 h
    simp [hb]
  set s := √(a ^ 2 - b ^ 2) with hs
  have hs0 : 0 ≤ s := sqrt_nonneg _
  have hs2 : s ^ 2 = a ^ 2 - b ^ 2 := by
    refine sq_sqrt (sub_nonneg.2 ?_)
    exact sq_le_sq.2 (h.trans_eq (abs_of_pos ha).symm)
  have has : 0 < a + s := add_pos_of_pos_of_nonneg ha hs0
  set c := (a + s) / 2 with hc
  set r := b / (a + s) with hr
  have hc0 : 0 < c := half_pos has
  have hr1 : ‖(r : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, norm_eq_abs, hr, abs_div, abs_of_pos has, div_le_one has]
    exact h.trans (le_add_of_nonneg_right hs0)
  have hnorm (θ : ℝ) : c * ‖circleMap 0 1 θ - r‖ ^ 2 = a - b * cos θ := by
    have h1 : ‖circleMap 0 1 θ - r‖ ^ 2 = 1 - 2 * r * cos θ + r ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [circleMap_zero, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      linear_combination cos_sq_add_sin_sq θ
    have h2 : c * (1 + r ^ 2) = a := by
      rw [hc, hr]
      field_simp
      linear_combination hs2
    have h3 : c * (2 * r) = b := by
      rw [hc, hr]
      field_simp
    rw [h1]
    linear_combination h2 - cos θ * h3
  have hae := ae_sub_mul_cos_ne_zero ha h
  have hint : CircleIntegrable (fun z : ℂ ↦ log ‖z - r‖) 0 1 :=
    (analyticOnNhd_id.sub analyticOnNhd_const).meromorphicOn.circleIntegrable_log_norm
  have havg : ∫ θ in (0 : ℝ)..2 * π, log ‖circleMap 0 1 θ - r‖ = 0 := by
    have h1 := circleAverage_log_norm_sub_const_eq_posLog (a := (r : ℂ))
    rw [(posLog_eq_zero_iff _).2 (by rwa [abs_norm]), circleAverage_def, smul_eq_zero] at h1
    exact h1.resolve_left (inv_ne_zero two_pi_pos.ne')
  have heq : ∫ θ in (0 : ℝ)..2 * π, log (a - b * cos θ) =
      ∫ θ in (0 : ℝ)..2 * π, (log c + 2 * log ‖circleMap 0 1 θ - r‖) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae] with θ hθ _
    rw [← hnorm] at hθ ⊢
    rw [log_mul hc0.ne' (right_ne_zero_of_mul hθ), log_pow, Nat.cast_ofNat]
  rw [heq, intervalIntegral.integral_add intervalIntegrable_const (hint.const_mul 2),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, havg, sub_zero,
    smul_eq_mul, mul_zero, add_zero]

end Real
