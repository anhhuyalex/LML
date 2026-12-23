/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Equality of joint laws from equality of the laws on every fibre

## Main results

* `MeasureTheory.Measure.map_prodMk_prod_congr`: if for every `x` the maps `F (x, ·)` and
  `G (x, ·)` have the same law, then `(x, F (x, y))` and `(x, G (x, z))` have the same law.
-/

public section

namespace MeasureTheory.Measure

variable {X Y Z W : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [MeasurableSpace W]

/-- If for every `x` the random variables `F (x, ·)` under `μ` and `G (x, ·)` under `ρ` have the
same law, then the pairs `(x, F (x, y))` and `(x, G (x, z))` have the same law. -/
theorem map_prodMk_prod_congr (ν : Measure X) {μ : Measure Y} {ρ : Measure Z} [SFinite μ]
    [SFinite ρ] {F : X × Y → W} {G : X × Z → W} (hF : Measurable F) (hG : Measurable G)
    (h : ∀ x, μ.map (fun y => F (x, y)) = ρ.map fun z => G (x, z)) :
    (ν.prod μ).map (fun p => (p.1, F p)) = (ν.prod ρ).map fun p => (p.1, G p) := by
  ext S hS
  have hF' : Measurable fun p : X × Y => (p.1, F p) := measurable_fst.prodMk hF
  have hG' : Measurable fun p : X × Z => (p.1, G p) := measurable_fst.prodMk hG
  rw [map_apply hF' hS, map_apply hG' hS, prod_apply (hF' hS), prod_apply (hG' hS)]
  refine lintegral_congr fun x => ?_
  have hT : MeasurableSet (Prod.mk x ⁻¹' S) := measurable_prodMk_left hS
  have hx := congrArg (fun m : Measure W => m (Prod.mk x ⁻¹' S)) (h x)
  have hFx : Measurable fun y => F (x, y) := hF.comp measurable_prodMk_left
  have hGx : Measurable fun z => G (x, z) := hG.comp measurable_prodMk_left
  rw [map_apply hFx hT, map_apply hGx hT] at hx
  exact hx

end MeasureTheory.Measure
