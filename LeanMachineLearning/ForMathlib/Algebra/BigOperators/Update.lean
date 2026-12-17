/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Sums and products after a change of one coordinate

Let `x : ∀ j, F j` be a family, and replace its member `x i` by `y`. Then a product
`∏ j ∈ s, g j (x j)` changes only in the factor of the index `i`.

## Main results

* `Finset.prod_apply_update`, `Finset.sum_apply_update`: the factor of the index `i ∈ s` is
  `g i y`, and the other factors do not change.
* `Finset.prod_erase_apply_update`, `Finset.sum_erase_apply_update`: the product over the other
  indices does not change.
-/

public section

namespace Finset

variable {ι M : Type*} {F : ι → Type*} [CommMonoid M] [DecidableEq ι] {s : Finset ι} {i : ι}

/-- A product over the indices different from `i` does not change if the coordinate `i` is
replaced. -/
@[to_additive /-- A sum over the indices different from `i` does not change if the coordinate `i` is
replaced. -/]
theorem prod_erase_apply_update (s : Finset ι) (g : ∀ j, F j → M) (x : ∀ j, F j) (y : F i) :
    ∏ j ∈ s.erase i, g j (Function.update x i y j) = ∏ j ∈ s.erase i, g j (x j) :=
  prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]

/-- If the coordinate `i ∈ s` is replaced by `y`, then a product over `s` is the product of `g i y`
and of the unchanged factors. -/
@[to_additive /-- If the coordinate `i ∈ s` is replaced by `y`, then a sum over `s` is the sum of
`g i y` and of the unchanged terms. -/]
theorem prod_apply_update (hi : i ∈ s) (g : ∀ j, F j → M) (x : ∀ j, F j) (y : F i) :
    ∏ j ∈ s, g j (Function.update x i y j) = g i y * ∏ j ∈ s.erase i, g j (x j) := by
  rw [← mul_prod_erase s _ hi, Function.update_self, prod_erase_apply_update]

end Finset
