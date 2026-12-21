/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesMagnetization

/-!
# Splitting the disorder along a removed set as a measure-preserving map

The disorder of all clauses is the disorder `ω₀` of the clauses avoiding `A` (relabelled as the
clauses of the sites outside `A`) glued with the disorder `ω₁` of the clauses meeting `A`. The map
`(ω₁, ω₀) ↦ glueDisorder ω₀ ω₁` is measure preserving from the product of the two i.i.d.
disorders to the i.i.d. disorder of all clauses. This is the form of
`integral_pi_clause_eq_integral_integral` that also gives integrability.

## Main declaration

* `SpinGlasses.measurePreserving_glueDisorder`.
-/

@[expose] public section

open Finset MeasureTheory

namespace SpinGlasses

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The gluing of the disorders is measure preserving.** -/
theorem measurePreserving_glueDisorder (p : ℕ) (A : Finset ι) {B : Type*} [MeasurableSpace B]
    (μ : Measure B) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun z : ({I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} → B) ×
        ({J : Finset {j // j ∉ A} // J.card = p} → B) => glueDisorder p A z.2 z.1)
      ((Measure.pi fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} => μ).prod
        (Measure.pi fun _ : {J : Finset {j // j ∉ A} // J.card = p} => μ))
      (Measure.pi fun _ : {I : Finset ι // I.card = p} => μ) := by
  set e₁ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : {I : Finset ι // I.card = p} => B)
    (fun I => Disjoint I.val A)
  have h₁ := measurePreserving_piEquivPiSubtypeProd (fun _ : {I : Finset ι // I.card = p} => μ)
    (fun I => Disjoint I.val A)
  set e₂ := MeasurableEquiv.piCongrLeft (fun _ : {I : {I : Finset ι // I.card = p} //
    Disjoint I.val A} => B) (restrictClauseEquiv p A)
  have h₂ := measurePreserving_piCongrLeft (fun _ : {I : {I : Finset ι // I.card = p} //
    Disjoint I.val A} => μ) (restrictClauseEquiv p A)
  have h3 : MeasurePreserving (fun z : ({I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} →
      B) × ({J : Finset {j // j ∉ A} // J.card = p} → B) => (e₂ z.2, z.1))
      ((Measure.pi fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} => μ).prod
        (Measure.pi fun _ : {J : Finset {j // j ∉ A} // J.card = p} => μ))
      ((Measure.pi fun _ : {I : {I : Finset ι // I.card = p} // Disjoint I.val A} => μ).prod
        (Measure.pi fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} => μ)) :=
    (h₂.prod (MeasurePreserving.id _)).comp (Measure.measurePreserving_swap)
  have h4 := h₁.symm.comp h3
  convert h4 using 1
  funext z
  simp only [Function.comp_apply]
  change glueDisorder p A z.2 z.1 = e₁.symm (e₂ z.2, z.1)
  funext I
  by_cases h : Disjoint I.val A
  · simp [e₁, e₂, glueDisorder, h, MeasurableEquiv.piEquivPiSubtypeProd,
      Equiv.piEquivPiSubtypeProd, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  · simp [e₁, glueDisorder, h, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]

/-- **A fibrewise bound integrates.** If `Φ` is measure preserving from the product `P₁ ⊗ P₀` to
`P`, `h` is integrable for `P`, and for `P₁`-almost every `x` the integral of `h ∘ Φ (x, ·)`
against `P₀` is at most `b x` in absolute value, with `b` integrable, then
`|∫ h dP| ≤ ∫ b dP₁`. -/
theorem abs_integral_le_integral_of_abs_integral_fibre_le {X Y Z : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] {P₁ : Measure X} {P₀ : Measure Y} {P : Measure Z}
    [SFinite P₁] [SFinite P₀] {Φ : X × Y → Z} (hΦ : MeasurePreserving Φ (P₁.prod P₀) P)
    {h : Z → ℝ} (hh : Integrable h P) {b : X → ℝ} (hb : Integrable b P₁)
    (hfib : ∀ᵐ x ∂P₁, |∫ y, h (Φ (x, y)) ∂P₀| ≤ b x) : |∫ z, h z ∂P| ≤ ∫ x, b x ∂P₁ := by
  have hint : Integrable (fun w : X × Y => h (Φ w)) (P₁.prod P₀) :=
    hΦ.integrable_comp_of_integrable hh
  have hmap : ∫ z, h z ∂P = ∫ w, h (Φ w) ∂(P₁.prod P₀) := by
    have := integral_map (μ := P₁.prod P₀) hΦ.measurable.aemeasurable
      (hΦ.map_eq ▸ hh.aestronglyMeasurable : AEStronglyMeasurable h (Measure.map Φ (P₁.prod P₀)))
    rw [hΦ.map_eq] at this
    exact this
  rw [hmap, integral_prod _ hint]
  refine (abs_integral_le_integral_abs).trans ?_
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hb hfib

/-- **A function of the clauses meeting `A` only.** If `G` on the disorder of all clauses depends
on the glued disorder `glueDisorder p A ω₀ ω₁` through `ω₁` only, then its integral is the integral
of the corresponding function `G₁` against the law of the clauses meeting `A`. -/
theorem integral_eq_integral_of_glueDisorder (p : ℕ) (A : Finset ι) {B : Type*}
    [MeasurableSpace B] (μ : Measure B) [IsProbabilityMeasure μ]
    (G : ({I : Finset ι // I.card = p} → B) → ℝ)
    (G₁ : ({I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} → B) → ℝ)
    (hG : ∀ ω₀ ω₁, G (glueDisorder p A ω₀ ω₁) = G₁ ω₁) (hGm : Measurable G) :
    ∫ ω, G ω ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} => μ) =
      ∫ ω₁, G₁ ω₁ ∂Measure.pi (fun _ : {I : {I : Finset ι // I.card = p} //
        ¬ Disjoint I.val A} => μ) := by
  have hΦ := measurePreserving_glueDisorder p A μ
  have h1 := integral_map (μ := (Measure.pi fun _ : {I : {I : Finset ι // I.card = p} //
    ¬ Disjoint I.val A} => μ).prod
      (Measure.pi fun _ : {J : Finset {j // j ∉ A} // J.card = p} => μ))
    hΦ.measurable.aemeasurable hGm.aestronglyMeasurable
  rw [hΦ.map_eq] at h1
  rw [h1]
  simp only [hG]
  rw [integral_fun_fst]
  simp

end SpinGlasses
