/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiUnique
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEquivariance
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Splitting the energy of a Gibbs law into two blocks of independent coordinates

Let the state be `(a, ξ)` with `ξ ∈ ι → Ξ` a product vector, let the quenched variable be
`(ω, z)` with `z ∈ ι → Ξ` also a product vector, and let `J` be a set of coordinates.  Suppose the
energy is a sum of a part that reads `(a, ξ, z)` only off `J` and a part that reads `(ξ, z)` only
on `J`.  Replacing `(z, ξ)` by two independent copies glued along `J`
(`TauCeti.measurePreserving_piecewise`) turns the Gibbs law into the Gibbs law of an additively
split energy on a product space, to which the factorization lemmas of
`ReplicaProdFactorization` apply.

* `MeasureTheory.integral_integral_pi_tilted_comp_glue_of_energy`: the quenched replica average of
  an observable `H` of the glued variables equals the quenched replica average on the doubled
  space, for a general doubled energy `Ed`;
* `MeasureTheory.integral_integral_tilted_comp_glue_of_energy`: the same for one replica;
* `MeasureTheory.integral_integral_pi_tilted_comp_glue`: its case of an additively split doubled
  energy `E₁ + E₂`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function

namespace MeasureTheory

variable {Ω₀ α Ξ ι R : Type*} [MeasurableSpace Ω₀] [MeasurableSpace α] [MeasurableSpace Ξ]
  [Fintype ι] [Fintype R] (J : Finset ι) [DecidablePred (· ∈ J)]

/-- **Doubling the quenched variable and the Gaussian layer, general doubled energy.** Let
`(ω, z) ∼ P₀ ⊗ ν^ι`, base law `μα ⊗ ν^ι` of the state `(a, ξ)`, and an energy `E` with
`E (ω, glue z z'') (a, glue ξ ξ'') = Ed ((ω, z), z'') ((a, ξ), ξ'')`, where `glue x y` takes the
coordinates of `y` on `J` and those of `x` elsewhere and `Ed` is any energy on the doubled space.
Then the quenched replica average of an observable `H` equals the quenched replica average on the
doubled space for the energy `Ed`. -/
theorem integral_integral_pi_tilted_comp_glue_of_energy {P₀ : Measure Ω₀} [SFinite P₀]
    {μα : Measure α} [SigmaFinite μα] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {E : Ω₀ × (ι → Ξ) → α × (ι → Ξ) → ℝ}
    {Ed : (Ω₀ × (ι → Ξ)) × (ι → Ξ) → (α × (ι → Ξ)) × (ι → Ξ) → ℝ}
    (hE : ∀ ω z z'' a ξ ξ'',
      E (ω, fun i => if i ∈ J then z'' i else z i) (a, fun i => if i ∈ J then ξ'' i else ξ i) =
        Ed ((ω, z), z'') ((a, ξ), ξ''))
    (hEm : Measurable fun r : (Ω₀ × (ι → Ξ)) × (α × (ι → Ξ)) => E r.1 r.2)
    {H : Ω₀ × (ι → Ξ) → (R → α × (ι → Ξ)) → ℝ}
    (hH : Measurable fun r : (Ω₀ × (ι → Ξ)) × (R → α × (ι → Ξ)) => H r.1 r.2) :
    (∫ p, ∫ σ, H p σ ∂(Measure.pi fun _ : R => ((μα.prod (Measure.pi fun _ : ι => ν)).tilted
        (E p))) ∂(P₀.prod (Measure.pi fun _ : ι => ν))) =
      ∫ p, ∫ σ : R → (α × (ι → Ξ)) × (ι → Ξ),
        H (p.1.1, fun i => if i ∈ J then p.2 i else p.1.2 i)
          (fun r => ((σ r).1.1, fun i => if i ∈ J then (σ r).2 i else (σ r).1.2 i))
        ∂(Measure.pi fun _ : R => (((μα.prod (Measure.pi fun _ : ι => ν)).prod
          (Measure.pi fun _ : ι => ν)).tilted (Ed p)))
        ∂((P₀.prod (Measure.pi fun _ : ι => ν)).prod (Measure.pi fun _ : ι => ν)) := by
  set glue : (ι → Ξ) × (ι → Ξ) → ι → Ξ := fun x i => if i ∈ J then x.2 i else x.1 i with hglue
  have hg : MeasurePreserving glue
      ((Measure.pi fun _ : ι => ν).prod (Measure.pi fun _ : ι => ν)) (Measure.pi fun _ : ι => ν) :=
    TauCeti.measurePreserving_piecewise (fun _ : ι => ν) (J : Set ι)
  -- the doubled quenched variable
  have hΨ : MeasurePreserving
      (fun p : (Ω₀ × (ι → Ξ)) × (ι → Ξ) => (p.1.1, glue (p.1.2, p.2)))
      ((P₀.prod (Measure.pi fun _ : ι => ν)).prod (Measure.pi fun _ : ι => ν))
      (P₀.prod (Measure.pi fun _ : ι => ν)) :=
    (MeasurePreserving.prod (MeasurePreserving.id P₀) hg).comp
      (measurePreserving_prodAssoc P₀ (Measure.pi fun _ : ι => ν) (Measure.pi fun _ : ι => ν))
  -- the doubled state
  have hT : MeasurePreserving
      (fun x : (α × (ι → Ξ)) × (ι → Ξ) => (x.1.1, glue (x.1.2, x.2)))
      ((μα.prod (Measure.pi fun _ : ι => ν)).prod (Measure.pi fun _ : ι => ν))
      (μα.prod (Measure.pi fun _ : ι => ν)) :=
    (MeasurePreserving.prod (MeasurePreserving.id μα) hg).comp
      (measurePreserving_prodAssoc μα (Measure.pi fun _ : ι => ν) (Measure.pi fun _ : ι => ν))
  have hGibbs : ∀ p : (Ω₀ × (ι → Ξ)) × (ι → Ξ),
      (∫ σ, H (p.1.1, glue (p.1.2, p.2)) σ ∂(Measure.pi fun _ : R =>
        ((μα.prod (Measure.pi fun _ : ι => ν)).tilted
          (E (p.1.1, glue (p.1.2, p.2)))))) =
      ∫ σ : R → (α × (ι → Ξ)) × (ι → Ξ),
        H (p.1.1, glue (p.1.2, p.2)) (fun r => ((σ r).1.1, glue ((σ r).1.2, (σ r).2)))
        ∂(Measure.pi fun _ : R => (((μα.prod (Measure.pi fun _ : ι => ν)).prod
          (Measure.pi fun _ : ι => ν)).tilted (Ed p))) := fun p => by
    have hem : Measurable (E (p.1.1, glue (p.1.2, p.2))) :=
      hEm.comp (measurable_const.prodMk measurable_id)
    have hfm : Measurable (H (p.1.1, glue (p.1.2, p.2))) :=
      hH.comp (measurable_const.prodMk measurable_id)
    have h := integral_pi_tilted_comp_of_aemeasurable (R := R)
      (μ := (μα.prod (Measure.pi fun _ : ι => ν)).prod (Measure.pi fun _ : ι => ν))
      hT.measurable.aemeasurable (e := E (p.1.1, glue (p.1.2, p.2)))
      (by rw [hT.map_eq]; exact hem.aemeasurable) (f := H (p.1.1, glue (p.1.2, p.2)))
      (by rw [hT.map_eq]; exact hfm.aestronglyMeasurable)
    rw [hT.map_eq] at h
    rw [← h]
    have hcomp : E (p.1.1, glue (p.1.2, p.2)) ∘
        (fun x : (α × (ι → Ξ)) × (ι → Ξ) => (x.1.1, glue (x.1.2, x.2))) =
        Ed p := funext fun x => hE _ _ _ _ _ _
    rw [hcomp]
  have hF : Measurable fun p : Ω₀ × (ι → Ξ) => ∫ σ, H p σ ∂(Measure.pi fun _ : R =>
      ((μα.prod (Measure.pi fun _ : ι => ν)).tilted (E p))) :=
    measurable_integral_pi_tilted hEm hH
  rw [← hΨ.integral_comp_of_aestronglyMeasurable hF.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ hGibbs)

/-- **One replica: doubling the quenched variable and the Gaussian layer.** The case of
`integral_integral_pi_tilted_comp_glue_of_energy` in which the observable `H` is a function of the
quenched variable and of one state: its quenched average equals the quenched average of the glued
observable on the doubled space, for any energy `Ed` there that is the glued energy. -/
theorem integral_integral_tilted_comp_glue_of_energy {P₀ : Measure Ω₀} [SFinite P₀]
    {μα : Measure α} [SigmaFinite μα] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {E : Ω₀ × (ι → Ξ) → α × (ι → Ξ) → ℝ}
    {Ed : (Ω₀ × (ι → Ξ)) × (ι → Ξ) → (α × (ι → Ξ)) × (ι → Ξ) → ℝ}
    (hE : ∀ ω z z'' a ξ ξ'',
      E (ω, fun i => if i ∈ J then z'' i else z i) (a, fun i => if i ∈ J then ξ'' i else ξ i) =
        Ed ((ω, z), z'') ((a, ξ), ξ''))
    (hEm : Measurable fun r : (Ω₀ × (ι → Ξ)) × (α × (ι → Ξ)) => E r.1 r.2)
    {H : Ω₀ × (ι → Ξ) → α × (ι → Ξ) → ℝ}
    (hH : Measurable fun r : (Ω₀ × (ι → Ξ)) × (α × (ι → Ξ)) => H r.1 r.2) :
    (∫ p, ∫ a, H p a ∂(μα.prod (Measure.pi fun _ : ι => ν)).tilted (E p)
        ∂(P₀.prod (Measure.pi fun _ : ι => ν))) =
      ∫ p, ∫ a : (α × (ι → Ξ)) × (ι → Ξ),
        H (p.1.1, fun i => if i ∈ J then p.2 i else p.1.2 i)
          (a.1.1, fun i => if i ∈ J then a.2 i else a.1.2 i)
        ∂((μα.prod (Measure.pi fun _ : ι => ν)).prod (Measure.pi fun _ : ι => ν)).tilted (Ed p)
        ∂((P₀.prod (Measure.pi fun _ : ι => ν)).prod (Measure.pi fun _ : ι => ν)) := by
  have h := integral_integral_pi_tilted_comp_glue_of_energy (R := Unit) J (P₀ := P₀)
    (μα := μα) (ν := ν) hE hEm (H := fun p σ => H p (σ ())) (hH.comp (measurable_fst.prodMk
      ((measurable_pi_apply ()).comp measurable_snd)))
  have h1 (p : Ω₀ × (ι → Ξ)) := integral_pi_unique (ι := Unit)
    ((μα.prod (Measure.pi fun _ : ι => ν)).tilted (E p)) (H p)
  have h2 (p : (Ω₀ × (ι → Ξ)) × (ι → Ξ)) := integral_pi_unique (ι := Unit)
    (((μα.prod (Measure.pi fun _ : ι => ν)).prod (Measure.pi fun _ : ι => ν)).tilted (Ed p))
    (fun a => H (p.1.1, fun i => if i ∈ J then p.2 i else p.1.2 i)
      (a.1.1, fun i => if i ∈ J then a.2 i else a.1.2 i))
  exact (integral_congr_ae (ae_of_all _ fun p => (h1 p).symm)).trans
    (h.trans (integral_congr_ae (ae_of_all _ h2)))

/-- **Doubling the quenched variable and the Gaussian layer.** Let `(ω, z) ∼ P₀ ⊗ ν^ι`, base law
`μα ⊗ ν^ι` of the state `(a, ξ)`, and an energy `E` with
`E (ω, glue z z'') (a, glue ξ ξ'') = E₁ (ω, z) (a, ξ) + E₂ z'' ξ''`, where `glue x y` takes the
coordinates of `y` on `J` and those of `x` elsewhere.  Then the quenched replica average of an
observable `H` equals the quenched replica average on the doubled space, in which the energy is
the additively split `E₁ + E₂`. -/
theorem integral_integral_pi_tilted_comp_glue {P₀ : Measure Ω₀} [SFinite P₀]
    {μα : Measure α} [SigmaFinite μα] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {E E₁ : Ω₀ × (ι → Ξ) → α × (ι → Ξ) → ℝ} {E₂ : (ι → Ξ) → (ι → Ξ) → ℝ}
    (hE : ∀ ω z z'' a ξ ξ'',
      E (ω, fun i => if i ∈ J then z'' i else z i) (a, fun i => if i ∈ J then ξ'' i else ξ i) =
        E₁ (ω, z) (a, ξ) + E₂ z'' ξ'')
    (hEm : Measurable fun r : (Ω₀ × (ι → Ξ)) × (α × (ι → Ξ)) => E r.1 r.2)
    {H : Ω₀ × (ι → Ξ) → (R → α × (ι → Ξ)) → ℝ}
    (hH : Measurable fun r : (Ω₀ × (ι → Ξ)) × (R → α × (ι → Ξ)) => H r.1 r.2) :
    (∫ p, ∫ σ, H p σ ∂(Measure.pi fun _ : R => ((μα.prod (Measure.pi fun _ : ι => ν)).tilted
        (E p))) ∂(P₀.prod (Measure.pi fun _ : ι => ν))) =
      ∫ p, ∫ σ : R → (α × (ι → Ξ)) × (ι → Ξ),
        H (p.1.1, fun i => if i ∈ J then p.2 i else p.1.2 i)
          (fun r => ((σ r).1.1, fun i => if i ∈ J then (σ r).2 i else (σ r).1.2 i))
        ∂(Measure.pi fun _ : R => (((μα.prod (Measure.pi fun _ : ι => ν)).prod
          (Measure.pi fun _ : ι => ν)).tilted (fun x => E₁ p.1 x.1 + E₂ p.2 x.2)))
        ∂((P₀.prod (Measure.pi fun _ : ι => ν)).prod (Measure.pi fun _ : ι => ν)) :=
  integral_integral_pi_tilted_comp_glue_of_energy J
    (Ed := fun p x => E₁ p.1 x.1 + E₂ p.2 x.2) hE hEm hH

end MeasureTheory
