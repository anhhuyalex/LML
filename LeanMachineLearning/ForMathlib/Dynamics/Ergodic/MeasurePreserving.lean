/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# Measure preserving maps through a composition

Two consequences of Mathlib's `MeasureTheory.MeasurePreserving.map_of_comp`. If `f` maps `μa` to
`μb`, then a measurable map `g` maps `μb` to `μc` as soon as `g ∘ f` maps `μa` to `μc`. In
particular, a measurable left inverse of a measure preserving map is measure preserving. Both are
the usual way to move a product or infinite-product measure through a reshuffling of coordinates
whose inverse is known to be measure preserving.

## Main results

* `MeasureTheory.MeasurePreserving.of_comp`: `g` preserves the measures if `g ∘ f` does.
* `MeasureTheory.MeasurePreserving.of_leftInverse`: a measurable left inverse of a measure
  preserving map is measure preserving.
-/

@[expose] public section

namespace MeasureTheory.MeasurePreserving

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  {μa : Measure α} {μb : Measure β} {μc : Measure γ} {f : α → β}

/-- If `f` maps `μa` to `μb` and `g ∘ f` maps `μa` to `μc`, then the measurable map `g` maps
`μb` to `μc`. -/
theorem of_comp {g : β → γ} (hf : MeasurePreserving f μa μb)
    (hgf : MeasurePreserving (g ∘ f) μa μc) (hg : Measurable g) : MeasurePreserving g μb μc :=
  hf.map_eq ▸ hgf.map_of_comp hg hf.measurable

/-- A measurable left inverse of a measure preserving map is measure preserving. -/
theorem of_leftInverse {g : β → α} (hf : MeasurePreserving f μa μb) (hg : Measurable g)
    (hgf : Function.LeftInverse g f) : MeasurePreserving g μb μa :=
  hf.of_comp (by rw [hgf.comp_eq_id]; exact .id μa) hg

end MeasureTheory.MeasurePreserving
