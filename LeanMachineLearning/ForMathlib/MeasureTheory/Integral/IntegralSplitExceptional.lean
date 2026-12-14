/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Iterated expectation with an exceptional event

If a nonnegative quantity `f ω₁ ω₀` is at most `c` always, and its average over `ω₀` is at most
`h ω₁` outside an exceptional set `B` of `ω₁`, then the iterated average is at most
`∫ h + c P(B)`.  This is the pattern of Talagrand's Lemma 6.4.3 and Proposition 6.4.4: a bound
valid off the rare event `Ω`, plus the trivial bound `2` on it.

* `MeasureTheory.integral_integral_le_integral_add_mul_measure_of_ae`: almost-everywhere
  hypotheses, `B` of finite measure;
* `MeasureTheory.integral_integral_le_integral_add_mul_measure`: the pointwise form for a finite
  measure.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {Ω₀ Ω₁ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]

/-- **Iterated expectation with an exceptional event, almost-everywhere form.** Let `f ω₁ ≥ 0`
`P₀`-almost everywhere for `P₁`-almost every `ω₁`, `∫ f ω₁ dP₀ ≤ c` for almost every `ω₁` and
`∫ f ω₁ dP₀ ≤ h ω₁` for almost every `ω₁ ∉ B`, where `B` is measurable of finite measure and
`h ≥ 0` is integrable. Then `∫ ∫ f dP₀ dP₁ ≤ ∫ h dP₁ + c P₁(B)`. No measurability of `f` and no
finiteness of `P₁` is needed. -/
theorem integral_integral_le_integral_add_mul_measure_of_ae (P₀ : Measure Ω₀) (P₁ : Measure Ω₁)
    (f : Ω₁ → Ω₀ → ℝ) (hf : ∀ᵐ ω₁ ∂P₁, 0 ≤ᵐ[P₀] f ω₁) {c : ℝ}
    (hc : ∀ᵐ ω₁ ∂P₁, ∫ ω₀, f ω₁ ω₀ ∂P₀ ≤ c) {B : Set Ω₁} (hB : MeasurableSet B)
    (hBfin : P₁ B ≠ ∞) {h : Ω₁ → ℝ} (hh0 : 0 ≤ᵐ[P₁] h) (hh : Integrable h P₁)
    (hfh : ∀ᵐ ω₁ ∂P₁, ω₁ ∉ B → ∫ ω₀, f ω₁ ω₀ ∂P₀ ≤ h ω₁) :
    ∫ ω₁, ∫ ω₀, f ω₁ ω₀ ∂P₀ ∂P₁ ≤ ∫ ω₁, h ω₁ ∂P₁ + c * P₁.real B := by
  have hcB : Integrable (B.indicator fun _ => c) P₁ :=
    (integrable_indicator_iff hB).2 (integrableOn_const hBfin)
  calc ∫ ω₁, ∫ ω₀, f ω₁ ω₀ ∂P₀ ∂P₁
      ≤ ∫ ω₁, (h ω₁ + B.indicator (fun _ => c) ω₁) ∂P₁ := by
        refine integral_mono_of_nonneg (hf.mono fun ω₁ h₁ => integral_nonneg_of_ae h₁)
          (hh.add hcB) ?_
        filter_upwards [hc, hfh, hh0] with ω₁ hc₁ hfh₁ hh₁
        by_cases hb : ω₁ ∈ B
        · simp only [hb, Set.indicator_of_mem]
          exact hc₁.trans (le_add_of_nonneg_left hh₁)
        · simpa only [hb, Set.indicator_of_notMem, not_false_eq_true, add_zero] using hfh₁ hb
    _ = ∫ ω₁, h ω₁ ∂P₁ + c * P₁.real B := by
        rw [integral_add hh hcB, integral_indicator_const _ hB, smul_eq_mul, mul_comm]

/-- **Iterated expectation with an exceptional event.** Let `P₁` be a finite measure and
`f ω₁ ω₀ ≥ 0` with `∫ f ω₁ dP₀ ≤ c` for all `ω₁` and `∫ f ω₁ dP₀ ≤ h ω₁` for `ω₁ ∉ B`, where
`B` is measurable and `h ≥ 0` integrable. Then
`∫ ∫ f dP₀ dP₁ ≤ ∫ h dP₁ + c P₁(B)`. No measurability of `f` is needed. The pointwise case of
`integral_integral_le_integral_add_mul_measure_of_ae`. -/
theorem integral_integral_le_integral_add_mul_measure (P₀ : Measure Ω₀) (P₁ : Measure Ω₁)
    (f : Ω₁ → Ω₀ → ℝ) (hf : ∀ ω₁ ω₀, 0 ≤ f ω₁ ω₀) {c : ℝ}
    (hc : ∀ ω₁, ∫ ω₀, f ω₁ ω₀ ∂P₀ ≤ c) {B : Set Ω₁} (hB : MeasurableSet B) {h : Ω₁ → ℝ}
    (hh0 : ∀ ω₁, 0 ≤ h ω₁) (hh : Integrable h P₁) [IsFiniteMeasure P₁]
    (hfh : ∀ ω₁ ∉ B, ∫ ω₀, f ω₁ ω₀ ∂P₀ ≤ h ω₁) :
    ∫ ω₁, ∫ ω₀, f ω₁ ω₀ ∂P₀ ∂P₁ ≤ ∫ ω₁, h ω₁ ∂P₁ + c * (P₁ B).toReal :=
  integral_integral_le_integral_add_mul_measure_of_ae P₀ P₁ f
    (ae_of_all _ fun ω₁ => ae_of_all _ (hf ω₁)) (ae_of_all _ hc) hB (measure_ne_top _ _)
    (ae_of_all _ hh0) hh (ae_of_all _ hfh)

end MeasureTheory
