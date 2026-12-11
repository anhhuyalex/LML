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

* `MeasureTheory.integral_integral_le_integral_add_mul_measure`.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

variable {Ω₀ Ω₁ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]

/-- **Iterated expectation with an exceptional event.** Let `P₀`, `P₁` be probability measures and
`f ω₁ ω₀ ≥ 0` with `∫ f ω₁ dP₀ ≤ c` for all `ω₁` and `∫ f ω₁ dP₀ ≤ h ω₁` for `ω₁ ∉ B`, where
`B` is measurable and `h ≥ 0` integrable. Then
`∫ ∫ f dP₀ dP₁ ≤ ∫ h dP₁ + c P₁(B)`. No measurability of `f` is needed. -/
theorem integral_integral_le_integral_add_mul_measure (P₀ : Measure Ω₀) (P₁ : Measure Ω₁)
    (f : Ω₁ → Ω₀ → ℝ) (hf : ∀ ω₁ ω₀, 0 ≤ f ω₁ ω₀) {c : ℝ}
    (hc : ∀ ω₁, ∫ ω₀, f ω₁ ω₀ ∂P₀ ≤ c) {B : Set Ω₁} (hB : MeasurableSet B) {h : Ω₁ → ℝ}
    (hh0 : ∀ ω₁, 0 ≤ h ω₁) (hh : Integrable h P₁) [IsFiniteMeasure P₁]
    (hfh : ∀ ω₁ ∉ B, ∫ ω₀, f ω₁ ω₀ ∂P₀ ≤ h ω₁) :
    ∫ ω₁, ∫ ω₀, f ω₁ ω₀ ∂P₀ ∂P₁ ≤ ∫ ω₁, h ω₁ ∂P₁ + c * (P₁ B).toReal := by
  have hint : Integrable (fun ω₁ => h ω₁ + B.indicator (fun _ => c) ω₁) P₁ :=
    hh.add ((integrable_const c).indicator hB)
  have hle : ∀ ω₁, ∫ ω₀, f ω₁ ω₀ ∂P₀ ≤ h ω₁ + B.indicator (fun _ => c) ω₁ := fun ω₁ => by
    by_cases hb : ω₁ ∈ B
    · simp only [hb, Set.indicator_of_mem]; linarith [hc ω₁, hh0 ω₁]
    · simp only [hb, Set.indicator_of_notMem, not_false_eq_true, add_zero]; exact hfh ω₁ hb
  calc ∫ ω₁, ∫ ω₀, f ω₁ ω₀ ∂P₀ ∂P₁
      ≤ ∫ ω₁, (h ω₁ + B.indicator (fun _ => c) ω₁) ∂P₁ :=
        integral_mono_of_nonneg (ae_of_all _ fun ω₁ => integral_nonneg (hf ω₁)) hint
          (ae_of_all _ hle)
    _ = ∫ ω₁, h ω₁ ∂P₁ + c * (P₁ B).toReal := by
        rw [integral_add hh ((integrable_const c).indicator hB), integral_indicator_const _ hB,
          smul_eq_mul, Measure.real, mul_comm]

end MeasureTheory
