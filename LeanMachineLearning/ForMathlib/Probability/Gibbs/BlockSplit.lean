/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEquivariance
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedProd
import TauCeti.MeasureTheory.Measure.Tilted
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# A Gibbs measure whose energy splits over two blocks of sites is a product

Let the sites form a finite type `ι` and let `p` be a predicate on sites. An energy of the form
`E₁(sites satisfying p) + E₂(sites not satisfying p)` has a product Gibbs measure for the product
base law. The sites are arbitrary: no ordering, no `Fin`, no block sizes, and each site may carry
its own space and law. The first `m` and last `n` sites of `Fin (m + n)`, or the last site of
`Fin (N + 1)`, are special cases
(`map_tilted_pi_succ_last` in `ProductSplit` is the one-site case).

* `MeasureTheory.map_tilted_pi_subtype`: the image of the tilted law under the restriction to the
  two blocks is the product of the two tilted laws.
* `MeasureTheory.integral_tilted_pi_subtype`: the iterated-integral form.

The measure-preserving splitting equivalence is Mathlib's
`MeasureTheory.measurePreserving_piEquivPiSubtypeProd`.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]

/-- **The Gibbs measure of an energy that splits over two blocks of sites is a product**: the image
of the tilted law of the sites `ι` under the restriction to the sites satisfying `p` and to those
not satisfying `p` is the product of the two tilted laws. -/
theorem map_tilted_pi_subtype (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] (p : ι → Prop)
    [DecidablePred p] (E₁ : (∀ i : {i // p i}, α i) → ℝ) (E₂ : (∀ i : {i // ¬p i}, α i) → ℝ) :
    ((Measure.pi μ).tilted
        (fun σ => E₁ (fun i => σ i) + E₂ (fun i => σ i))).map
      (MeasurableEquiv.piEquivPiSubtypeProd α p) =
    ((Measure.pi fun i : {i // p i} => μ i).tilted E₁).prod
      ((Measure.pi fun i : {i // ¬p i} => μ i).tilted E₂) := by
  rw [map_tilted_measurableEquiv (MeasurableEquiv.piEquivPiSubtypeProd α p)
    (measurePreserving_piEquivPiSubtypeProd (μ) p)]
  have hE : (fun σ : ∀ i, α i => E₁ (fun i : {i // p i} => σ i) + E₂ (fun i : {i // ¬p i} => σ i)) ∘
      (MeasurableEquiv.piEquivPiSubtypeProd α p).symm =
      fun q => E₁ q.1 + E₂ q.2 := by
    funext q
    have h := (MeasurableEquiv.piEquivPiSubtypeProd α p).apply_symm_apply q
    rw [MeasurableEquiv.piEquivPiSubtypeProd_apply] at h
    have h1 : (fun i : {i // p i} =>
        (MeasurableEquiv.piEquivPiSubtypeProd α p).symm q i) = q.1 :=
      congrArg Prod.fst h
    have h2 : (fun i : {i // ¬p i} =>
        (MeasurableEquiv.piEquivPiSubtypeProd α p).symm q i) = q.2 :=
      congrArg Prod.snd h
    simp only [Function.comp_apply]
    rw [h1, h2]
  rw [hE, Measure.prod_tilted]

/-- **The Gibbs measure of a block-split energy, as an iterated integral.** -/
theorem integral_tilted_pi_subtype (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] (p : ι → Prop)
    [DecidablePred p] (E₁ : (∀ i : {i // p i}, α i) → ℝ)
    (E₂ : (∀ i : {i // ¬p i}, α i) → ℝ) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Φ : (∀ i : {i // p i}, α i) → (∀ i : {i // ¬p i}, α i) → V)
    (hΦ : Integrable (fun q : (∀ i : {i // p i}, α i) × (∀ i : {i // ¬p i}, α i) => Φ q.1 q.2)
      (((Measure.pi fun i : {i // p i} => μ i).tilted E₁).prod
        ((Measure.pi fun i : {i // ¬p i} => μ i).tilted E₂))) :
    ∫ σ : ∀ i, α i, Φ (fun i => σ i) (fun i => σ i)
        ∂((Measure.pi μ).tilted
          (fun σ => E₁ (fun i => σ i) + E₂ (fun i => σ i))) =
      ∫ a, ∫ b, Φ a b ∂((Measure.pi fun i : {i // ¬p i} => μ i).tilted E₂)
        ∂((Measure.pi fun i : {i // p i} => μ i).tilted E₁) := by
  have h := integral_map_equiv (μ := (Measure.pi μ).tilted
    (fun σ => E₁ (fun i => σ i) + E₂ (fun i => σ i)))
    (MeasurableEquiv.piEquivPiSubtypeProd α p)
    (fun q : (∀ i : {i // p i}, α i) × (∀ i : {i // ¬p i}, α i) => Φ q.1 q.2)
  rw [map_tilted_pi_subtype μ p E₁ E₂, integral_prod _ hΦ] at h
  rw [h]
  simp only [MeasurableEquiv.piEquivPiSubtypeProd_apply]

end MeasureTheory
