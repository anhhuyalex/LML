/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrating over a product measure in two groups of coordinates

For a finite product measure and a predicate `p` on the coordinates, Fubini's theorem integrates
first over the coordinates where `p` fails and then over those where it holds, via
`MeasurableEquiv.piEquivPiSubtypeProd`. This is the cavity step of spin-glass computations
(integrate out a set of sites first).

## Main declarations

* `MeasureTheory.integral_pi_eq_integral_integral_piEquivPiSubtypeProd_symm`
* `MeasureTheory.piEquivPiSubtypeProd_symm_comp_val`: the glued configuration restricted to the
  coordinates where `p` holds.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]

/-- Fubini over two groups of coordinates: integrate first over the coordinates where `p` fails,
then over those where it holds. -/
theorem integral_pi_eq_integral_integral_piEquivPiSubtypeProd_symm (μ : ∀ i, Measure (α i))
    [∀ i, SigmaFinite (μ i)] (p : ι → Prop) [DecidablePred p] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : (∀ i, α i) → E} (hg : Integrable g (Measure.pi μ)) :
    ∫ x, g x ∂Measure.pi μ =
      ∫ y, ∫ z, g ((MeasurableEquiv.piEquivPiSubtypeProd α p).symm (y, z))
        ∂(Measure.pi fun i : {i // ¬ p i} => μ i) ∂(Measure.pi fun i : Subtype p => μ i) := by
  have hmp := (measurePreserving_piEquivPiSubtypeProd μ p).symm
  rw [← hmp.integral_comp' (g := g)]
  exact integral_prod _ ((hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hg)

omit [Fintype ι] in
/-- Gluing `y` and `z` and restricting to the coordinates where `p` holds gives back `y`. -/
theorem piEquivPiSubtypeProd_symm_comp_val (p : ι → Prop) [DecidablePred p]
    (y : ∀ i : Subtype p, α i) (z : ∀ i : {i // ¬ p i}, α i) (i : Subtype p) :
    (MeasurableEquiv.piEquivPiSubtypeProd α p).symm (y, z) i = y i := by
  simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, i.2]

end MeasureTheory
