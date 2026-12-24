/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogApproximation
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# The mean of a variable in `[0, 1]` is at most `δ` plus its tail

Talagrand, Section 4.3, before Proposition 4.3.6: `E G ≤ P (G ≥ ε) + ε` since `G ≤ 1`.

* `integral_le_integral_add_mul_measureReal`: the good-event/bad-event split
  `E X ≤ E Y + c + M P(B)` when `X ≤ Y + c` off `B` and `X ≤ M` on `B`, for `X ≥ 0`
  (`integral_le_integral_add_mul_measureReal_of_integrable`: for integrable `X` of any sign).
* `integral_le_mul_measureReal_add_of_le_indicator_add`: `E X ≤ M P(B) + y` when
  `X ≤ M 1_B + Y` and `∫⁻ Y₊ ≤ y`, without measurability of `X`, `Y` or `B`.
* `measureReal_ge_half_of_le_integral`: a variable in `[0, 1]` with mean at least `e` is at least
  `e / 2` with probability at least `e / 2`.
* `lt_integral_sub_of_tail`: a samplewise lower bound `m ≤ A - B` on the event `{X ≥ e / 2}`
  passes to the means `𝔼 A - 𝔼 B`, up to the concentration widths of `A` and `B` (Talagrand,
  proof of Proposition 1.9.7).
-/

@[expose] public section

open Set

namespace MeasureTheory

/-- **Mean from tail.** For a probability measure `P` and an a.e.-measurable `g` with
`0 ≤ g ≤ 1` almost everywhere, `∫ g ≤ P {δ < g} + δ` for every `δ ≥ 0`. -/
theorem integral_le_measureReal_lt_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → ℝ} (hg : AEMeasurable g P)
    (hg01 : ∀ᵐ ω ∂P, 0 ≤ g ω ∧ g ω ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∫ ω, g ω ∂P ≤ P.real {ω | δ < g ω} + δ := by
  have hgg : g =ᵐ[P] hg.mk g := hg.ae_eq_mk
  have hgi : Integrable (hg.mk g) P :=
    (integrable_const (1 : ℝ)).mono' hg.measurable_mk.aestronglyMeasurable (by
      filter_upwards [hgg, hg01] with ω h h01
      rw [← h, Real.norm_eq_abs, abs_of_nonneg h01.1]; exact h01.2)
  have := (measureReal_le_integral_le_measureReal_add hgi
    (by filter_upwards [hgg, hg01] with ω h h01 using h ▸ h01.1)
    (by filter_upwards [hgg, hg01] with ω h h01 using h ▸ h01.2) (s := ∅) (t := {ω | δ < hg.mk g ω})
    (measurableSet_lt measurable_const hg.measurable_mk) (fun x hx => absurd hx (notMem_empty x))
    hδ (fun x hx => not_lt.1 hx)).2.2
  rw [probReal_univ, mul_one] at this
  have hset : {ω | δ < g ω} =ᵐ[P] {ω | δ < hg.mk g ω} :=
    hgg.mono fun ω h => Iff.of_eq (congrArg (δ < ·) h)
  rwa [integral_congr_ae hgg, measureReal_congr hset]

/-- **Mean from tail for a function of a finite-valued random element.** If `ζ : Ω → γ` is
a.e.-measurable with `γ` finite and `G : γ → ℝ` takes values in `[0, 1]`, then `G ∘ ζ` is
automatically a.e.-measurable, so `∫ G (ζ ω) ≤ P {δ < G (ζ ω)} + δ` for every `δ ≥ 0`. -/
theorem integral_comp_le_measureReal_lt_add {Ω γ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace γ] [Finite γ] [MeasurableSingletonClass γ]
    {ζ : Ω → γ} (hζ : AEMeasurable ζ P) {G : γ → ℝ} (hG : ∀ a, 0 ≤ G a ∧ G a ≤ 1) {δ : ℝ}
    (hδ : 0 ≤ δ) : ∫ ω, G (ζ ω) ∂P ≤ P.real {ω | δ < G (ζ ω)} + δ :=
  integral_le_measureReal_lt_add ((measurable_of_finite G).comp_aemeasurable hζ)
    (ae_of_all _ fun ω => hG (ζ ω)) hδ

/-- **Good event and bad event, for an integrable variable.** If `X`, `Y` are integrable,
`X ≤ Y + c` off a set `B`, `X ≤ M` on `B` and `Y + c ≥ 0` on `B`, then
`∫ X ≤ ∫ Y + c + M P(B)` for a probability measure `P`. The set `B` need not be measurable: the
two bounds on `B` hold almost everywhere on its measurable hull. -/
theorem integral_le_integral_add_mul_measureReal_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {B : Set Ω} {c M : ℝ}
    (hX : Integrable X P) (hY : Integrable Y P) (hgood : ∀ ω ∉ B, X ω ≤ Y ω + c)
    (hbad : ∀ ω ∈ B, X ω ≤ M) (hYc : ∀ ω ∈ B, 0 ≤ Y ω + c) :
    ∫ ω, X ω ∂P ≤ ∫ ω, Y ω ∂P + c + M * P.real B := by
  have i1 : Integrable (fun ω => Y ω + c) P := hY.add (integrable_const c)
  have hT := measurableSet_toMeasurable P B
  have i2 : Integrable (fun ω => (toMeasurable P B).indicator (fun _ => M) ω) P :=
    (integrable_const M).indicator hT
  have hTB : ∀ᵐ ω ∂P, ω ∈ toMeasurable P B → X ω ≤ M ∧ 0 ≤ Y ω + c := by
    rw [← ae_restrict_iff' hT, Measure.restrict_toMeasurable (measure_ne_top P B)]
    exact (ae_restrict_iff₀ ((nullMeasurableSet_le hX.aemeasurable aemeasurable_const).inter
      (nullMeasurableSet_le aemeasurable_const i1.aemeasurable) |>.mono Measure.restrict_le_self)).2
        (ae_of_all _ fun ω hω => ⟨hbad ω hω, hYc ω hω⟩)
  refine (integral_mono_ae hX (i1.add i2) ?_).trans_eq ?_
  · filter_upwards [hTB] with ω hω
    by_cases h : ω ∈ toMeasurable P B
    · simpa [h] using (hω h).1.trans (le_add_of_nonneg_left (hω h).2)
    · simpa [h] using hgood ω fun hB => h (subset_toMeasurable P B hB)
  · rw [integral_add' i1 i2, integral_add hY (integrable_const c), integral_indicator_const _ hT,
      measureReal_def P (toMeasurable P B), measure_toMeasurable, ← measureReal_def]
    simp [mul_comm]

/-- **Good event and bad event, for a nonnegative variable.** The form of
`integral_le_integral_add_mul_measureReal_of_integrable` for `X ≥ 0` without integrability or
measurability of `X`. -/
theorem integral_le_integral_add_mul_measureReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {B : Set Ω} {c M : ℝ}
    (hY : Integrable Y P) (hX0 : ∀ ω, 0 ≤ X ω) (hgood : ∀ ω ∉ B, X ω ≤ Y ω + c)
    (hbad : ∀ ω ∈ B, X ω ≤ M) (hYc : ∀ ω ∈ B, 0 ≤ Y ω + c) :
    ∫ ω, X ω ∂P ≤ ∫ ω, Y ω ∂P + c + M * P.real B := by
  by_cases hX : Integrable X P
  · exact integral_le_integral_add_mul_measureReal_of_integrable hX hY hgood hbad hYc
  rw [integral_undef hX]
  have h1 : 0 ≤ ∫ ω, Y ω + c ∂P := integral_nonneg fun ω => by
    by_cases hω : ω ∈ B
    exacts [hYc ω hω, (hX0 ω).trans (hgood ω hω)]
  rw [integral_add hY (integrable_const c), integral_const, probReal_univ, one_smul] at h1
  refine add_nonneg h1 ?_
  rcases B.eq_empty_or_nonempty with rfl | ⟨ω, hω⟩
  · simp
  · exact mul_nonneg ((hX0 ω).trans (hbad ω hω)) measureReal_nonneg

/-- **Bad event plus a remainder controlled by its lower integral.** If `X ≤ M 1_B + Y` almost
everywhere and the lower integral of the positive part of `Y` is at most `y`, then
`∫ X ≤ M P(B) + y`. Neither `X`, `Y` nor `B` has to be measurable. -/
theorem integral_le_mul_measureReal_add_of_le_indicator_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ℝ} {B : Set Ω} {M y : ℝ} (hM : 0 ≤ M)
    (hy : 0 ≤ y) (hX : ∀ᵐ ω ∂P, X ω ≤ B.indicator (fun _ => M) ω + Y ω)
    (hY : ∫⁻ ω, ENNReal.ofReal (Y ω) ∂P ≤ ENNReal.ofReal y) :
    ∫ ω, X ω ∂P ≤ M * P.real B + y := by
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg hM measureReal_nonneg) hy)]
  calc ENNReal.ofReal (∫ ω, X ω ∂P) ≤ ∫⁻ ω, ENNReal.ofReal (X ω) ∂P :=
        TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal
    _ ≤ ∫⁻ ω, ((toMeasurable P B).indicator (fun _ => ENNReal.ofReal M) ω +
          ENNReal.ofReal (Y ω)) ∂P := by
        refine lintegral_mono_ae (hX.mono fun ω h => (ENNReal.ofReal_le_ofReal h).trans
          (ENNReal.ofReal_add_le.trans (add_le_add_left ?_ _)))
        by_cases hω : ω ∈ B
        · simp [hω, subset_toMeasurable P B hω]
        · simp [hω]
    _ ≤ ENNReal.ofReal M * P B + ENNReal.ofReal y := by
        have hT := measurableSet_toMeasurable P B
        rw [lintegral_add_left (measurable_const.indicator hT), lintegral_indicator_const hT,
          measure_toMeasurable]
        exact add_le_add_right hY _
    _ = _ := by
        rw [ENNReal.ofReal_add (mul_nonneg hM measureReal_nonneg) hy, ENNReal.ofReal_mul hM,
          measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- **A bounded variable with mean at least `e` is at least `e / 2` with probability at least
`e / 2`:** `𝔼 X ≤ e / 2 + ℙ(X ≥ e / 2)` for `0 ≤ X ≤ 1`. No measurability is needed. -/
theorem measureReal_ge_half_of_le_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX01 : ∀ ω, 0 ≤ X ω ∧ X ω ≤ 1) {e : ℝ}
    (hXe : e ≤ ∫ ω, X ω ∂P) :
    e / 2 ≤ P.real {ω | e / 2 ≤ X ω} := by
  rcases lt_or_ge e 0 with he | he
  · linarith [measureReal_nonneg (μ := P) (s := {ω | e / 2 ≤ X ω})]
  have h := integral_le_integral_add_mul_measureReal (P := P) (B := {ω | e / 2 ≤ X ω})
    (Y := fun _ => (0 : ℝ)) (c := e / 2) (M := 1) (integrable_const _) (fun ω => (hX01 ω).1)
    (fun ω hω => by simp only [Set.mem_ofPred_eq, not_le] at hω; linarith)
    (fun ω _ => (hX01 ω).2) (fun _ _ => by linarith)
  simp only [integral_zero, zero_add, one_mul] at h
  linarith

/-- **Concentration transfers a samplewise bound on the event of a non-negligible Gibbs mass to the
mean.**  Let `A`, `B` have tails `ℙ(sA ≤ |A - 𝔼 A|) ≤ cA`, `ℙ(sB ≤ |B - 𝔼 B|) ≤ cB`, let
`X ∈ [0, 1]` have mean at least `e`, and suppose `m ≤ A - B` almost surely on `{X ≥ e / 2}`.  If
`cA + cB < e / 2` then `m - (sA + sB) < 𝔼 A - 𝔼 B`.  No measurability of `X` and no
integrability of `A`, `B` is used: the argument is a union bound on the event `{X ≥ e / 2}`. -/
theorem lt_integral_sub_of_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B X : Ω → ℝ}
    (hX01 : ∀ ω, 0 ≤ X ω ∧ X ω ≤ 1) {e m sA sB cA cB : ℝ} (hXe : e ≤ ∫ ω, X ω ∂P)
    (hAB : ∀ᵐ ω ∂P, e / 2 ≤ X ω → m ≤ A ω - B ω)
    (hcA : P.real {ω | sA ≤ |A ω - ∫ ω', A ω' ∂P|} ≤ cA)
    (hcB : P.real {ω | sB ≤ |B ω - ∫ ω', B ω' ∂P|} ≤ cB) (hc : cA + cB < e / 2) :
    m - (sA + sB) < ∫ ω, A ω ∂P - ∫ ω, B ω ∂P := by
  have hE := measureReal_ge_half_of_le_integral hX01 hXe
  by_contra hcon
  have hsub : {ω | e / 2 ≤ X ω} ≤ᵐ[P] ({ω | sA ≤ |A ω - ∫ ω', A ω' ∂P|} ∪
      {ω | sB ≤ |B ω - ∫ ω', B ω' ∂P|} : Set Ω) := by
    filter_upwards [hAB] with ω h1 hω
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hn
    obtain ⟨ha, hb⟩ := hn
    rw [abs_lt] at ha hb
    exact hcon (by linarith [h1 hω, ha.1, ha.2, hb.1, hb.2])
  have h1 : P.real {ω | e / 2 ≤ X ω} ≤ P.real ({ω | sA ≤ |A ω - ∫ ω', A ω' ∂P|} ∪
      {ω | sB ≤ |B ω - ∫ ω', B ω' ∂P|}) :=
    ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub)
  have := h1.trans (measureReal_union_le _ _)
  linarith

end MeasureTheory
