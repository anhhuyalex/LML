/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

/-!
# The square of a finite sum over pairs

`Finset.sq_sum_eq_sum_sq_add_two_mul_sum_powersetCard_two`:
`(∑ xₖ)² = ∑ xₖ² + 2 ∑_{|S| = 2} ∏_{k ∈ S} xₖ` in any commutative semiring.
-/

@[expose] public section

namespace Finset

/-- **Square of a sum.** `(∑ xₖ)² = ∑ xₖ² + 2 ∑_{|S| = 2} ∏_{k ∈ S} xₖ`, in any commutative
semiring. -/
theorem sq_sum_eq_sum_sq_add_two_mul_sum_powersetCard_two {ι R : Type*} [CommSemiring R]
    (s : Finset ι) (x : ι → R) :
    (∑ k ∈ s, x k) ^ 2 = ∑ k ∈ s, x k ^ 2 + 2 * ∑ S ∈ powersetCard 2 s, ∏ k ∈ S, x k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [powersetCard_eq_empty.2 (by simp : (∅ : Finset ι).card < 2)]
  | insert a s ha ih =>
    have hdisj : Disjoint (powersetCard 2 s) ((powersetCard 1 s).image (insert a)) := by
      rw [Finset.disjoint_left]
      intro S hS hS'
      obtain ⟨T, hT, rfl⟩ := mem_image.1 hS'
      exact ha ((mem_powersetCard.1 hS).1 (mem_insert_self a T))
    have himg : ∑ S ∈ (powersetCard 1 s).image (insert a), ∏ k ∈ S, x k =
        x a * ∑ k ∈ s, x k := by
      rw [sum_image, powersetCard_one, sum_map, Finset.mul_sum]
      · refine sum_congr rfl fun k hk => ?_
        have hak : a ≠ k := fun h => ha (h ▸ hk)
        simp [prod_insert, hak]
      · intro S hS T hT hST
        have haS : a ∉ S := fun h => ha ((mem_powersetCard.1 hS).1 h)
        have haT : a ∉ T := fun h => ha ((mem_powersetCard.1 hT).1 h)
        simpa [erase_insert haS, erase_insert haT] using congrArg (fun U => U.erase a) hST
    rw [show (2 : ℕ) = 1 + 1 from rfl, powersetCard_succ_insert ha, sum_union hdisj, himg,
      sum_insert ha, sum_insert ha]
    rw [show (1 + 1 : ℕ) = 2 from rfl] at *
    rw [add_sq, ih]
    ring

end Finset
