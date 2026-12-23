/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# A lower bound on the mean from concentration and one event of small probability

Let `f ≥ 0` be concentrated about some center `m`: `ℙ (δ ≤ |f - m|) ≤ p`. If the event `T ≤ f` has
probability larger than `p`, then the two events intersect, so `m ≥ T - δ`, and the mean of `f` is
almost `T`. The probability of `T ≤ f` can be exponentially small, as long as `p` is smaller. This
is the usual way to remove subexponential losses from a second moment bound.

## Main results

* `ProbabilityTheory.le_integral_of_measureReal_abs_sub_center_ge_lt`.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

/-- **The mean from concentration and one event.** Let `f ≥ 0` be integrable, with
`ℙ (δ ≤ |f - m|) ≤ p` for some center `m`, and let `p < ℙ (T ≤ f)`. Then
`T - 2 δ - |T - 2 δ| p ≤ E f`. -/
theorem le_integral_of_measureReal_abs_sub_center_ge_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (h0 : ∀ ω, 0 ≤ f ω)
    (hf : Integrable f P) {m δ p T : ℝ} (hp : P.real {ω | δ ≤ |f ω - m|} ≤ p)
    (hT : p < P.real {ω | T ≤ f ω}) :
    T - 2 * δ - |T - 2 * δ| * p ≤ ∫ ω, f ω ∂P := by
  set A : Set Ω := {ω | δ ≤ |f ω - m|} with hA
  have hAm : NullMeasurableSet A P := nullMeasurableSet_le aemeasurable_const
    (continuous_abs.measurable.comp_aemeasurable (hf.aemeasurable.sub_const m))
  have hnot {ω : Ω} (hω : ω ∉ A) : |f ω - m| < δ := by simpa [hA] using hω
  obtain ⟨ω₀, h1, h2⟩ : ∃ ω, T ≤ f ω ∧ ω ∉ A := by
    by_contra! h
    exact (hp.trans_lt hT).not_ge (measureReal_mono fun ω hω => h ω hω)
  have hm : T - δ ≤ m := by
    have := (abs_lt.1 (hnot h2)).2
    linarith
  have hpt (ω : Ω) : T - 2 * δ - A.indicator (fun _ => |T - 2 * δ|) ω ≤ f ω := by
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      linarith [le_abs_self (T - 2 * δ), h0 ω]
    · rw [Set.indicator_of_notMem hω]
      have := (abs_lt.1 (hnot hω)).1
      linarith
  have hint : Integrable (A.indicator fun _ => |T - 2 * δ|) P :=
    (integrable_const _).indicator₀ hAm
  calc T - 2 * δ - |T - 2 * δ| * p ≤ T - 2 * δ - |T - 2 * δ| * P.real A := by gcongr
    _ = ∫ ω, (T - 2 * δ - A.indicator (fun _ => |T - 2 * δ|) ω) ∂P := by
        rw [integral_sub (integrable_const _) hint, integral_indicator₀ hAm]
        simp [mul_comm]
    _ ≤ _ := integral_mono ((integrable_const _).sub hint) hf hpt

end ProbabilityTheory
