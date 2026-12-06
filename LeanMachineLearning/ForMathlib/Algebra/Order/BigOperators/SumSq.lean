/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Coordinates bounded by a sum of squares

Over a linearly ordered ring, a bound `∑ᵢ xᵢ² ≤ c²` with `0 ≤ c` bounds every coordinate:
`|xᵢ| ≤ c`. The double-sum form bounds every entry of a matrix by its Frobenius norm.

* `Finset.abs_apply_le_of_sum_sq_le`
* `Finset.abs_apply_apply_le_of_sum_sum_sq_le`
-/

@[expose] public section

namespace Finset

variable {ι κ R : Type*} [Fintype ι] [Fintype κ] [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A coordinate of a vector is bounded by any nonnegative bound on the root of its sum of
squares. -/
theorem abs_apply_le_of_sum_sq_le {x : ι → R} {c : R} (hc : 0 ≤ c)
    (h : ∑ i, x i ^ 2 ≤ c ^ 2) (i : ι) : |x i| ≤ c :=
  abs_le.2 (abs_le_of_sq_le_sq'
    ((single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg (x j)) (mem_univ i)).trans h)
    hc)

/-- An entry of a matrix is bounded by any nonnegative bound on its Frobenius norm. -/
theorem abs_apply_apply_le_of_sum_sum_sq_le {T : ι → κ → R} {c : R} (hc : 0 ≤ c)
    (h : ∑ i, ∑ j, T i j ^ 2 ≤ c ^ 2) (i : ι) (j : κ) : |T i j| ≤ c :=
  abs_apply_le_of_sum_sq_le hc ((single_le_sum (f := fun i' => ∑ j, T i' j ^ 2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)).trans h) j

end Finset
