/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integrals of functions which agree off a set

If two integrable functions `f` and `g` agree outside a set `s`, their integrals differ by at most
the integral of `‖f - g‖` over `s`
(`MeasureTheory.norm_integral_sub_integral_le_setIntegral_norm_of_ae_eq_off`); no measurability or
finiteness of `s` is needed. In particular, if they differ by at most `C` on a set `s` of finite
measure, their integrals differ by at most `C μ(s)`
(`MeasureTheory.norm_integral_sub_integral_le_of_ae_eq_off`). This is how a coupling turns an
event of small probability into a small error.
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory

/-- **Functions which agree off a set have close integrals, `L¹` form.** If `f = g` outside `s`,
then `‖∫ f - ∫ g‖ ≤ ∫_s ‖f - g‖`. -/
theorem norm_integral_sub_integral_le_setIntegral_norm_of_ae_eq_off {α E : Type*}
    [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {f g : α → E}
    (hf : Integrable f μ) (hg : Integrable g μ) {s : Set α}
    (hfg : ∀ᵐ x ∂μ, x ∉ s → f x = g x) :
    ‖∫ x, f x ∂μ - ∫ x, g x ∂μ‖ ≤ ∫ x in s, ‖f x - g x‖ ∂μ := by
  rw [← integral_sub hf hg, ← setIntegral_eq_integral_of_ae_compl_eq_zero
    (hfg.mono fun x hx hxs => sub_eq_zero.2 (hx hxs))]
  exact norm_integral_le_integral_norm _

/-- **Functions which agree off a set have close integrals.** If `f = g` outside `s` and
`‖f - g‖ ≤ C` on `s`, then `‖∫ f - ∫ g‖ ≤ C μ(s)`. -/
theorem norm_integral_sub_integral_le_of_ae_eq_off {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {f g : α → E} (hf : Integrable f μ)
    (hg : Integrable g μ) {s : Set α} (hs : μ s < ∞) {C : ℝ}
    (hfg : ∀ᵐ x ∂μ, x ∉ s → f x = g x) (hC : ∀ᵐ x ∂μ, x ∈ s → ‖f x - g x‖ ≤ C) :
    ‖∫ x, f x ∂μ - ∫ x, g x ∂μ‖ ≤ C * μ.real s := by
  rw [← integral_sub hf hg, ← setIntegral_eq_integral_of_ae_compl_eq_zero
    (hfg.mono fun x hx hxs => sub_eq_zero.2 (hx hxs))]
  exact norm_setIntegral_le_of_norm_le_const_ae' hs hC

end MeasureTheory
