/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogApproximation
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# The mean of a variable in `[0, 1]` is at most `δ` plus its tail

Talagrand, Section 4.3, before Proposition 4.3.6: `E G ≤ P (G ≥ ε) + ε` since `G ≤ 1`.
-/

@[expose] public section

open Set

namespace MeasureTheory

/-- **Mean from tail.** For a probability measure `P` and a measurable `g` with `0 ≤ g ≤ 1`,
`∫ g ≤ P {δ < g} + δ` for every `δ ≥ 0`. -/
theorem integral_le_measureReal_lt_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → ℝ} (hg : Measurable g) (hg01 : ∀ ω, 0 ≤ g ω ∧ g ω ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) : ∫ ω, g ω ∂P ≤ P.real {ω | δ < g ω} + δ := by
  have hgi : Integrable g P :=
    (integrable_const (1 : ℝ)).mono' hg.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg01 ω).1]; exact (hg01 ω).2)
  have := (measureReal_le_integral_le_measureReal_add hgi (ae_of_all _ fun ω => (hg01 ω).1)
    (ae_of_all _ fun ω => (hg01 ω).2) (s := ∅) (t := {ω | δ < g ω})
    (measurableSet_lt measurable_const hg) (fun x hx => absurd hx (notMem_empty x)) hδ
    (fun x hx => not_lt.1 hx)).2.2
  rwa [probReal_univ, mul_one] at this

/-- **Mean from tail for a function of a finite-valued random element.** If `ζ : Ω → γ` is
measurable with `γ` finite and `G : γ → ℝ` takes values in `[0, 1]`, then `G ∘ ζ` is automatically
measurable, so `∫ G (ζ ω) ≤ P {δ < G (ζ ω)} + δ` for every `δ ≥ 0`. -/
theorem integral_comp_le_measureReal_lt_add {Ω γ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace γ] [Finite γ] [MeasurableSingletonClass γ]
    {ζ : Ω → γ} (hζ : Measurable ζ) {G : γ → ℝ} (hG : ∀ a, 0 ≤ G a ∧ G a ≤ 1) {δ : ℝ}
    (hδ : 0 ≤ δ) : ∫ ω, G (ζ ω) ∂P ≤ P.real {ω | δ < G (ζ ω)} + δ :=
  integral_le_measureReal_lt_add ((measurable_of_finite G).comp hζ) (fun ω => hG (ζ ω)) hδ

end MeasureTheory
