/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Field.Basic

/-!
# Perturbation of a finite product of bounded elements of a normed ring

* `Finset.norm_prod_sub_prod_le_sum_prod_erase_mul`: in a normed commutative ring, if
  `‖a i‖, ‖b i‖ ≤ B i` on `s`, then `‖∏ a - ∏ b‖ ≤ ∑ l ∈ s, (∏ m ∈ s.erase l, B m) * ‖a l - b l‖`
  (telescoping, by induction on `s`); the bounds `B i` may differ from index to index.
* `Finset.abs_prod_sub_prod_le_pow_mul_sum`: the real case with one common bound `D`,
  `|∏ a - ∏ b| ≤ D ^ (|s| - 1) ∑ |a i - b i|`.
-/

@[expose] public section

open Finset

namespace Finset

variable {ι : Type*}

/-- **Perturbation of a finite product of bounded elements of a normed commutative ring.** If
`‖a i‖ ≤ B i` and `‖b i‖ ≤ B i` for `i ∈ s`, then changing one factor `a l` to `b l` costs at most
the product of the other bounds:
`‖∏ a - ∏ b‖ ≤ ∑ l ∈ s, (∏ m ∈ s.erase l, B m) * ‖a l - b l‖`. -/
theorem norm_prod_sub_prod_le_sum_prod_erase_mul {R : Type*} [NormedCommRing R] [DecidableEq ι]
    {s : Finset ι} {a b : ι → R} {B : ι → ℝ}
    (ha : ∀ i ∈ s, ‖a i‖ ≤ B i) (hb : ∀ i ∈ s, ‖b i‖ ≤ B i) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ l ∈ s, (∏ m ∈ s.erase l, B m) * ‖a l - b l‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    have ih := ih (fun i hi => ha i (mem_insert_of_mem hi))
      (fun i hi => hb i (mem_insert_of_mem hi))
    have hs : ∀ l ∈ s, ∏ m ∈ (insert j s).erase l, B m = B j * ∏ m ∈ s.erase l, B m :=
      fun l hl => by
        rw [erase_insert_of_ne (ne_of_mem_of_not_mem hl hj).symm,
          prod_insert (fun h => hj (mem_of_mem_erase h))]
    rw [prod_insert hj, prod_insert hj, sum_insert hj, erase_insert hj,
      sum_congr rfl fun l hl => by rw [hs l hl]]
    simp only [mul_assoc, ← mul_sum]
    have e : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        (∏ i ∈ s, a i) * (a j - b j) + b j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    have hPa : ‖∏ i ∈ s, a i‖ ≤ ∏ i ∈ s, B i :=
      (norm_prod_le' s hne a).trans
        (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i hi => ha i (mem_insert_of_mem hi))
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hPa (norm_nonneg _))
    · exact (norm_mul_le _ _).trans (mul_le_mul (hb j (mem_insert_self _ _)) ih (norm_nonneg _)
        ((norm_nonneg _).trans (hb j (mem_insert_self _ _))))

/-- **Perturbation of a finite product of bounded reals.** If `|a i|, |b i| ≤ D` then
`|∏ a - ∏ b| ≤ D ^ (|s| - 1) ∑ |a i - b i|`. -/
theorem abs_prod_sub_prod_le_pow_mul_sum {s : Finset ι} {a b : ι → ℝ} {D : ℝ}
    (ha : ∀ i ∈ s, |a i| ≤ D) (hb : ∀ i ∈ s, |b i| ≤ D) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ D ^ (s.card - 1) * ∑ i ∈ s, |a i - b i| := by
  classical
  refine (norm_prod_sub_prod_le_sum_prod_erase_mul (B := fun _ => D)
    (fun i hi => (Real.norm_eq_abs _).le.trans (ha i hi))
    (fun i hi => (Real.norm_eq_abs _).le.trans (hb i hi))).trans (le_of_eq ?_)
  simp only [Real.norm_eq_abs]
  rw [mul_sum]
  exact sum_congr rfl fun l hl => by rw [prod_const, card_erase_of_mem hl]

end Finset
