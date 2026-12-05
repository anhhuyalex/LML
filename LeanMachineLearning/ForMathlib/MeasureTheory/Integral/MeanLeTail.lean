/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogApproximation
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The mean of a variable in `[0, 1]` is at most `δ` plus its tail

Talagrand, Section 4.3, before Proposition 4.3.6: `E G ≤ P (G ≥ ε) + ε` since `G ≤ 1`.

* `integral_le_integral_add_mul_measureReal`: the good-event/bad-event split
  `E X ≤ E Y + c + M P(B)` when `X ≤ Y + c` off `B` and `X ≤ M` on `B`, for `X ≥ 0`
  (`integral_le_integral_add_mul_measureReal_of_integrable`: for integrable `X` of any sign).
-/

@[expose] public section

open Set

namespace MeasureTheory

/-- **Mean from tail.** For a probability measure `P` and an a.e.-measurable `g` with
`0 ≤ g ≤ 1`, `∫ g ≤ P {δ < g} + δ` for every `δ ≥ 0`. -/
theorem integral_le_measureReal_lt_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → ℝ} (hg : AEMeasurable g P)
    (hg01 : ∀ ω, 0 ≤ g ω ∧ g ω ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∫ ω, g ω ∂P ≤ P.real {ω | δ < g ω} + δ := by
  have hgg : g =ᵐ[P] hg.mk g := hg.ae_eq_mk
  have hgi : Integrable (hg.mk g) P :=
    (integrable_const (1 : ℝ)).mono' hg.measurable_mk.aestronglyMeasurable (hgg.mono fun ω h => by
      rw [← h, Real.norm_eq_abs, abs_of_nonneg (hg01 ω).1]; exact (hg01 ω).2)
  have := (measureReal_le_integral_le_measureReal_add hgi (hgg.mono fun ω h => h ▸ (hg01 ω).1)
    (hgg.mono fun ω h => h ▸ (hg01 ω).2) (s := ∅) (t := {ω | δ < hg.mk g ω})
    (measurableSet_lt measurable_const hg.measurable_mk) (fun x hx => absurd hx (notMem_empty x))
    hδ (fun x hx => not_lt.1 hx)).2.2
  rw [probReal_univ, mul_one] at this
  have hset : {ω | δ < g ω} =ᵐ[P] {ω | δ < hg.mk g ω} := hgg.mono fun ω h => by
    change (δ < g ω) = (δ < hg.mk g ω)
    rw [h]
  rwa [integral_congr_ae hgg, measureReal_congr hset]

/-- **Mean from tail for a function of a finite-valued random element.** If `ζ : Ω → γ` is
a.e.-measurable with `γ` finite and `G : γ → ℝ` takes values in `[0, 1]`, then `G ∘ ζ` is
automatically a.e.-measurable, so `∫ G (ζ ω) ≤ P {δ < G (ζ ω)} + δ` for every `δ ≥ 0`. -/
theorem integral_comp_le_measureReal_lt_add {Ω γ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace γ] [Finite γ] [MeasurableSingletonClass γ]
    {ζ : Ω → γ} (hζ : AEMeasurable ζ P) {G : γ → ℝ} (hG : ∀ a, 0 ≤ G a ∧ G a ≤ 1) {δ : ℝ}
    (hδ : 0 ≤ δ) : ∫ ω, G (ζ ω) ∂P ≤ P.real {ω | δ < G (ζ ω)} + δ :=
  integral_le_measureReal_lt_add ((measurable_of_finite G).comp_aemeasurable hζ)
    (fun ω => hG (ζ ω)) hδ

/-- **Good event and bad event.** If `0 ≤ X`, `X ≤ Y + c` off a null-measurable set `B`,
`X ≤ M` on `B` and `0 ≤ Y + c` on `B`, then `∫ X ≤ ∫ Y + c + M P(B)` for a probability
measure `P`. -/
theorem integral_le_integral_add_mul_measureReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {B : Set Ω} (hB : NullMeasurableSet B P) {c M : ℝ}
    (hY : Integrable Y P) (hX0 : ∀ ω, 0 ≤ X ω) (hgood : ∀ ω ∉ B, X ω ≤ Y ω + c)
    (hbad : ∀ ω ∈ B, X ω ≤ M) (hYc : ∀ ω ∈ B, 0 ≤ Y ω + c) :
    ∫ ω, X ω ∂P ≤ ∫ ω, Y ω ∂P + c + M * P.real B := by
  have i1 : Integrable (fun ω => Y ω + c) P := hY.add (integrable_const c)
  have i2 : Integrable (fun ω => M * B.indicator (fun _ => (1 : ℝ)) ω) P :=
    ((integrable_const (1 : ℝ) : Integrable (fun _ : Ω => (1 : ℝ)) P).indicator₀ hB).const_mul M
  have hpt : ∀ ω, X ω ≤ Y ω + c + M * B.indicator (fun _ => (1 : ℝ)) ω := fun ω => by
    by_cases hω : ω ∈ B
    · rw [indicator_of_mem hω, mul_one]; linarith [hbad ω hω, hYc ω hω]
    · rw [indicator_of_notMem hω, mul_zero, add_zero]; exact hgood ω hω
  refine (integral_mono_of_nonneg (ae_of_all _ hX0) (i1.add i2) (ae_of_all _ hpt)).trans_eq ?_
  rw [integral_add' i1 i2]
  rw [integral_add hY (integrable_const c), integral_const_mul,
    integral_indicator₀ hB, setIntegral_const]
  simp [Measure.real]

/-- **Good-event/bad-event split for an integrable variable.** The form of
`integral_le_integral_add_mul_measureReal` for a variable of any sign: if `X` is integrable,
`X ≤ Y + c` off `B`, `X ≤ M` on `B` and `Y + c ≥ 0` on `B`, then `E X ≤ E Y + c + M P(B)`. -/
theorem integral_le_integral_add_mul_measureReal_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {B : Set Ω} (hB : NullMeasurableSet B P)
    {c M : ℝ} (hX : Integrable X P) (hY : Integrable Y P) (hgood : ∀ ω ∉ B, X ω ≤ Y ω + c)
    (hbad : ∀ ω ∈ B, X ω ≤ M) (hYc : ∀ ω ∈ B, 0 ≤ Y ω + c) :
    ∫ ω, X ω ∂P ≤ ∫ ω, Y ω ∂P + c + M * P.real B := by
  have i1 : Integrable (fun ω => Y ω + c) P := hY.add (integrable_const c)
  have i2 : Integrable (fun ω => M * B.indicator (fun _ => (1 : ℝ)) ω) P :=
    ((integrable_const (1 : ℝ) : Integrable (fun _ : Ω => (1 : ℝ)) P).indicator₀ hB).const_mul M
  have hpt : ∀ ω, X ω ≤ Y ω + c + M * B.indicator (fun _ => (1 : ℝ)) ω := fun ω => by
    by_cases hω : ω ∈ B
    · rw [indicator_of_mem hω, mul_one]; linarith [hbad ω hω, hYc ω hω]
    · rw [indicator_of_notMem hω, mul_zero, add_zero]; exact hgood ω hω
  refine (integral_mono hX (i1.add i2) hpt).trans_eq ?_
  rw [integral_add' i1 i2, integral_add hY (integrable_const c), integral_const_mul,
    integral_indicator₀ hB, setIntegral_const]
  simp [Measure.real]

end MeasureTheory
