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
* `Finset.sum_sub_sum_apply_update`: the change of a sum.
* `Finset.prod_erase_apply_update`, `Finset.sum_erase_apply_update`: the product over the other
  indices does not change.
* `Finset.sum_apply_update_update_sub`: a sum over the columns of an array after a change of one
  entry.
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

/-- If one coordinate is replaced, then a sum over `s` changes by the difference of one term. -/
theorem sum_sub_sum_apply_update {M : Type*} [AddCommGroup M] (hi : i ∈ s) (g : ∀ j, F j → M)
    (x : ∀ j, F j) (y : F i) :
    ∑ j ∈ s, g j (x j) - ∑ j ∈ s, g j (Function.update x i y j) = g i (x i) - g i y := by
  rw [sum_apply_update hi, ← add_sum_erase s (fun j => g j (x j)) hi, add_sub_add_right_eq_sub]

/-- **Changing one entry of an array.** Let `σ i l` be an array and `E` a function of its columns.
If the entry `σ i l` is `x` in one array and `y` in the other, the sums of `E` over the columns
differ only in the column `l`. -/
theorem sum_apply_update_update_sub {ι κ X M : Type*} [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [AddCommGroup M] (E : (ι → X) → M) (σ : ι → κ → X) (i : ι) (l : κ) (x y : X) :
    ∑ m, E (fun j => Function.update σ i (Function.update (σ i) l x) j m) -
      ∑ m, E (fun j => Function.update σ i (Function.update (σ i) l y) j m) =
      E (Function.update (fun j => σ j l) i x) - E (Function.update (fun j => σ j l) i y) := by
  have h (v : X) (m : κ) : (fun j => Function.update σ i (Function.update (σ i) l v) j m) =
      if m = l then Function.update (fun j => σ j l) i v else fun j => σ j m := by
    ext j
    by_cases hj : j = i <;> by_cases hm : m = l <;> simp_all
  rw [← sum_sub_distrib, sum_eq_single l (fun m _ hm => by simp [h, hm]) (by simp), h, h]
  simp

end Finset
