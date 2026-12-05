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

* `MeasureTheory.abs_integral_div_integral_le`: if `|u| ≤ Q v` with `v` integrable and
  `Q ≥ 0`, then `|∫ u / ∫ v| ≤ Q`.
* `MeasureTheory.ofReal_integral_le_lintegral_ofReal`: `ofReal (∫ g) ≤ ∫⁻ ofReal g` for
  `g ≥ 0`, with no integrability or measurability hypothesis.
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- If `|u| ≤ Q v` pointwise with `v` integrable and `Q ≥ 0`, then `|∫ u / ∫ v| ≤ Q`. No
integrability of `u` is needed (a non-integrable `u` has integral `0`). -/
theorem abs_integral_div_integral_le {u v : α → ℝ} {Q : ℝ} (hQ : 0 ≤ Q) (hv : Integrable v μ)
    (huv : ∀ x, |u x| ≤ Q * v x) : |(∫ x, u x ∂μ) / ∫ x, v x ∂μ| ≤ Q := by
  have h : |∫ x, u x ∂μ| ≤ Q * ∫ x, v x ∂μ := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (f := u) (hv.const_mul Q) (ae_of_all _ fun x => by
      simpa [Real.norm_eq_abs] using huv x)
  rw [abs_div]
  rcases (abs_nonneg (∫ x, v x ∂μ)).eq_or_lt with h0 | h0
  · rw [← h0, div_zero]; exact hQ
  · rw [div_le_iff₀ h0]
    exact h.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hQ)

/-- For a nonnegative function, `ofReal (∫ g) ≤ ∫⁻ ofReal g`, without any integrability or
measurability hypothesis. -/
theorem ofReal_integral_le_lintegral_ofReal {g : α → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ENNReal.ofReal (∫ x, g x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
  by_cases hi : Integrable g μ
  · rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hg)]
  · rw [integral_undef hi, ENNReal.ofReal_zero]; exact zero_le

end MeasureTheory
