/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Constructions

/-!
# The supremum norm and the sum of the norms

## Main results

* `Pi.norm_le_sum_norm`: the norm of an element of a finite product is at most the sum of the norms
  of its coordinates.

## References

A standard fact. `PiLp.norm_le_sum_norm` in Tau Ceti is the version for the `ℓᵖ` norms.
-/

public section

/-- The norm of an element of a finite product is at most the sum of the norms of its
coordinates. -/
theorem Pi.norm_le_sum_norm {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, SeminormedAddCommGroup (E i)] (x : ∀ i, E i) : ‖x‖ ≤ ∑ i, ‖x i‖ :=
  (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).2 fun i =>
    Finset.single_le_sum (f := fun i => ‖x i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
