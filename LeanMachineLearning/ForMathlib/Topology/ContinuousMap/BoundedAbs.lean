/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Absolute value bound for real bounded continuous functions

* `BoundedContinuousFunction.abs_coe_le_norm`: `|f x| ≤ ‖f‖`, the `Real.norm_eq_abs` form of
  `BoundedContinuousFunction.norm_coe_le_norm`.
-/

@[expose] public section

open scoped BoundedContinuousFunction

namespace BoundedContinuousFunction

/-- A real bounded continuous function is bounded in absolute value by its sup norm. -/
theorem abs_coe_le_norm {T : Type*} [TopologicalSpace T] (f : T →ᵇ ℝ) (t : T) : |f t| ≤ ‖f‖ := by
  simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm t

end BoundedContinuousFunction
