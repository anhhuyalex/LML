/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Group.Defs
public import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Group.Measure

/-!
# The uniform measure on a finite group is invariant

* `ProbabilityTheory.isMulLeftInvariant_uniformOn_univ`: the uniform probability measure on a group
  is left-invariant. For an infinite group the measure is zero.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

/-- The uniform measure on a group is invariant under left multiplication. -/
theorem isMulLeftInvariant_uniformOn_univ {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] : (uniformOn (Set.univ : Set G)).IsMulLeftInvariant := by
  rw [uniformOn, cond, Measure.restrict_univ]
  infer_instance

end ProbabilityTheory
