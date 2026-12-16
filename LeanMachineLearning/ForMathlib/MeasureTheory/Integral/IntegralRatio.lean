/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Ratios of integrals

Two elementary bounds used for ratios of Gibbs integrals `⟨f'⟩ / ⟨f⟩`, stated for any measure.

## Main declarations

* `MeasureTheory.norm_inv_integral_smul_integral_le`: if `‖u‖ ≤ Q v` with `u` valued in any real
  normed space, `v` real, and `Q ≥ 0`, then `‖(∫ v)⁻¹ • ∫ u‖ ≤ Q` (no integrability needed).
  `MeasureTheory.abs_integral_div_integral_le` is its real form `|∫ u / ∫ v| ≤ Q`.
* `MeasureTheory.norm_inv_integral_smul_integral_smul_le`: the average of `f` with a weight `w ≥ 0`
  is bounded by any bound of `‖f‖`;
  `MeasureTheory.abs_integral_mul_div_integral_le` is its real form.
* `MeasureTheory.ofReal_integral_le_lintegral_ofReal`: `ofReal (∫ g) ≤ ∫⁻ ofReal g` for every
  real function `g`, with no sign, integrability or measurability hypothesis.
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- If `‖u‖ ≤ Q v` almost everywhere, with `u` valued in a real normed space and `Q ≥ 0`, then
`‖(∫ v)⁻¹ • ∫ u‖ ≤ Q`. No integrability is needed (a non-integrable `v` has integral `0`, and a
non-integrable `u` has integral `0`), nor completeness of `E`. -/
theorem norm_inv_integral_smul_integral_le {u : α → E} {v : α → ℝ} {Q : ℝ} (hQ : 0 ≤ Q)
    (huv : ∀ᵐ x ∂μ, ‖u x‖ ≤ Q * v x) :
    ‖(∫ x, v x ∂μ)⁻¹ • ∫ x, u x ∂μ‖ ≤ Q := by
  by_cases hv : ¬ Integrable v μ
  · rw [integral_undef hv, inv_zero, zero_smul, norm_zero]; exact hQ
  rw [not_not] at hv
  have h : ‖∫ x, u x ∂μ‖ ≤ Q * ∫ x, v x ∂μ := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (hv.const_mul Q) huv
  rw [norm_smul, norm_inv, Real.norm_eq_abs]
  rcases (abs_nonneg (∫ x, v x ∂μ)).eq_or_lt with h0 | h0
  · rw [← h0, inv_zero, zero_mul]; exact hQ
  · rw [inv_mul_le_iff₀ h0, mul_comm]
    exact h.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hQ)

/-- The real form of `norm_inv_integral_smul_integral_le`: if `|u| ≤ Q v` almost everywhere and
`Q ≥ 0`, then `|∫ u / ∫ v| ≤ Q`. -/
theorem abs_integral_div_integral_le {u v : α → ℝ} {Q : ℝ} (hQ : 0 ≤ Q)
    (huv : ∀ᵐ x ∂μ, |u x| ≤ Q * v x) : |(∫ x, u x ∂μ) / ∫ x, v x ∂μ| ≤ Q := by
  have h := norm_inv_integral_smul_integral_le (μ := μ) (u := u) hQ huv
  rwa [smul_eq_mul, Real.norm_eq_abs, inv_mul_eq_div] at h

/-- **A weighted average is bounded by any bound of the function.** For a weight `w ≥ 0` and a
function `f` with `‖f‖ ≤ C`, valued in a real normed space, `‖(∫ w)⁻¹ • ∫ w • f‖ ≤ C`. If `w` is not
integrable, the average is `0`. -/
theorem norm_inv_integral_smul_integral_smul_le {w : α → ℝ} (hw : 0 ≤ᵐ[μ] w) {f : α → E} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    ‖(∫ x, w x ∂μ)⁻¹ • ∫ x, w x • f x ∂μ‖ ≤ C := by
  refine norm_inv_integral_smul_integral_le hC ?_
  filter_upwards [hw, hf] with x h1 h2
  rw [norm_smul, Real.norm_of_nonneg h1, mul_comm]
  exact mul_le_mul_of_nonneg_right h2 h1

/-- The real form of `norm_inv_integral_smul_integral_smul_le`, as a quotient: if `w ≥ 0` and
`|f| ≤ C`, then `|∫ f w / ∫ w| ≤ C`. -/
theorem abs_integral_mul_div_integral_le {w f : α → ℝ} (hw : 0 ≤ᵐ[μ] w) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ᵐ x ∂μ, |f x| ≤ C) : |(∫ x, f x * w x ∂μ) / ∫ x, w x ∂μ| ≤ C := by
  simpa only [smul_eq_mul, Real.norm_eq_abs, mul_comm (w _), inv_mul_eq_div] using
    norm_inv_integral_smul_integral_smul_le (f := f) hw hC hf

/-- `ofReal (∫ g) ≤ ∫⁻ ofReal g` for every real function `g`, without any sign, integrability or
measurability hypothesis: for integrable `g`, compare with the positive part `max g 0`. -/
theorem ofReal_integral_le_lintegral_ofReal {g : α → ℝ} :
    ENNReal.ofReal (∫ x, g x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
  by_cases hi : Integrable g μ
  · calc ENNReal.ofReal (∫ x, g x ∂μ) ≤ ENNReal.ofReal (∫ x, max (g x) 0 ∂μ) :=
          ENNReal.ofReal_le_ofReal (integral_mono hi hi.pos_part fun x => le_max_left _ _)
      _ = ∫⁻ x, ENNReal.ofReal (max (g x) 0) ∂μ :=
          ofReal_integral_eq_lintegral_ofReal hi.pos_part (ae_of_all _ fun x => le_max_right _ _)
      _ = ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
          congr 1; funext x; rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
  · rw [integral_undef hi, ENNReal.ofReal_zero]; exact zero_le

end MeasureTheory
