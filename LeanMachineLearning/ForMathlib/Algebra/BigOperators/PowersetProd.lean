/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Elementary symmetric sums: sampling without replacement

For a finite set `E` and weights `a`, the elementary symmetric sum
`e_m = ∑_{S ⊆ E, |S| = m} ∏_{x ∈ S} a x` compares with the `m`-th power of `∑_{x ∈ E} a x`: if
`0 ≤ a ≤ b` on `E` then `(∑ a - m b)^m ≤ m! e_m ≤ (∑ a)^m`. Hence the average of `∏_{x ∈ S} a x`
over the `m`-subsets `S` (sampling without replacement) is close to the `m`-th power of the average
of `a` (sampling with replacement) when `m` is small compared with `∑ a / b`.

## Main results

* `Finset.sum_powersetCard_succ_sum_erase_eq_sum_sdiff`: double counting of the pairs made of an
  `(m + 1)`-subset and one of its elements.
* `Finset.factorial_mul_sum_powersetCard_prod_le_pow`,
  `Finset.pow_sub_le_factorial_mul_sum_powersetCard_prod`: the two bounds on `m! e_m`.
* `Finset.expect_powersetCard_prod_mem_Icc`: the average over the `m`-subsets.

## References

* Hardy, Littlewood and Pólya, *Inequalities*, Section 2.22 (Maclaurin's inequalities).
-/

@[expose] public section

open scoped BigOperators Nat

namespace Finset

variable {α : Type*} [DecidableEq α]

/-- **Double counting** of the pairs made of an `(m + 1)`-subset of `E` and one of its elements:
they are the pairs made of an `m`-subset and an element outside it. -/
theorem sum_powersetCard_succ_sum_erase_eq_sum_sdiff {A : Type*} [AddCommMonoid A]
    (E : Finset α) (F : Finset α → α → A) (m : ℕ) :
    ∑ T ∈ E.powersetCard (m + 1), ∑ x ∈ T, F (T.erase x) x =
      ∑ S ∈ E.powersetCard m, ∑ x ∈ E \ S, F S x := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun a _ => ⟨a.1.erase a.2, a.2⟩) (fun b _ => ⟨insert b.2 b.1, b.2⟩)
    ?_ ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨T, x⟩ ha
    rw [mem_sigma, mem_powersetCard] at ha
    obtain ⟨⟨hTE, hTc⟩, hx⟩ := ha
    rw [mem_sigma, mem_powersetCard, mem_sdiff]
    exact ⟨⟨(erase_subset _ _).trans hTE, by rw [card_erase_of_mem hx, hTc, Nat.add_sub_cancel]⟩,
      hTE hx, notMem_erase _ _⟩
  · rintro ⟨S, x⟩ hb
    rw [mem_sigma, mem_powersetCard, mem_sdiff] at hb
    obtain ⟨⟨hSE, hSc⟩, hxE, hxS⟩ := hb
    rw [mem_sigma, mem_powersetCard]
    exact ⟨⟨insert_subset hxE hSE, by rw [card_insert_of_notMem hxS, hSc]⟩,
      mem_insert_self _ _⟩
  · rintro ⟨T, x⟩ ha
    rw [mem_sigma] at ha
    simp [insert_erase ha.2]
  · rintro ⟨S, x⟩ hb
    rw [mem_sigma, mem_sdiff] at hb
    simp [erase_insert hb.2.2]

/-- The recursion `(m + 1) e_{m+1} = ∑_{|S| = m} (∏_S a) (∑_{E \ S} a)` for the elementary
symmetric sums. -/
theorem succ_mul_sum_powersetCard_succ_prod {R : Type*} [CommSemiring R] (E : Finset α)
    (a : α → R) (m : ℕ) :
    (m + 1 : ℕ) * ∑ T ∈ E.powersetCard (m + 1), ∏ x ∈ T, a x =
      ∑ S ∈ E.powersetCard m, (∏ x ∈ S, a x) * ∑ x ∈ E \ S, a x := by
  simp only [mul_sum]
  rw [← sum_powersetCard_succ_sum_erase_eq_sum_sdiff E fun S x => (∏ y ∈ S, a y) * a x]
  refine sum_congr rfl fun T hT => ?_
  rw [sum_congr rfl fun x hx => prod_erase_mul T a hx, sum_const, (mem_powersetCard.1 hT).2,
    nsmul_eq_mul]

end Finset

namespace Finset

variable {α R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {E : Finset α}
  {a : α → R}

/-- `m! e_m ≤ (∑ a)^m` for nonnegative weights. -/
theorem factorial_mul_sum_powersetCard_prod_le_pow (ha : ∀ x ∈ E, 0 ≤ a x) (m : ℕ) :
    (m ! : R) * ∑ S ∈ E.powersetCard m, ∏ x ∈ S, a x ≤ (∑ x ∈ E, a x) ^ m := by
  classical
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : ∑ S ∈ E.powersetCard m, (∏ x ∈ S, a x) * ∑ x ∈ E \ S, a x ≤
        (∑ S ∈ E.powersetCard m, ∏ x ∈ S, a x) * ∑ x ∈ E, a x := by
      rw [sum_mul]
      refine sum_le_sum fun S hS => mul_le_mul_of_nonneg_left ?_
        (prod_nonneg fun x hx => ha x ((mem_powersetCard.1 hS).1 hx))
      exact sum_le_sum_of_subset_of_nonneg sdiff_subset fun x hx _ => ha x hx
    rw [Nat.factorial_succ, mul_comm (m + 1), Nat.cast_mul, mul_assoc,
      succ_mul_sum_powersetCard_succ_prod, pow_succ]
    refine (mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ih (sum_nonneg ha)

/-- `(∑ a - m b)^m ≤ m! e_m` for weights with `0 ≤ a ≤ b` and `m b ≤ ∑ a`. -/
theorem pow_sub_le_factorial_mul_sum_powersetCard_prod (ha : ∀ x ∈ E, 0 ≤ a x) {b : R}
    (hb : ∀ x ∈ E, a x ≤ b) (hb0 : 0 ≤ b) {m : ℕ} (hm : m * b ≤ ∑ x ∈ E, a x) :
    (∑ x ∈ E, a x - m * b) ^ m ≤ (m ! : R) * ∑ S ∈ E.powersetCard m, ∏ x ∈ S, a x := by
  classical
  set c := ∑ x ∈ E, a x - m * b with hc
  have hc0 : 0 ≤ c := sub_nonneg.2 hm
  suffices h : ∀ k ≤ m, c ^ k ≤ (k ! : R) * ∑ S ∈ E.powersetCard k, ∏ x ∈ S, a x from h m le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (∑ S ∈ E.powersetCard k, ∏ x ∈ S, a x) * c ≤
        ∑ S ∈ E.powersetCard k, (∏ x ∈ S, a x) * ∑ x ∈ E \ S, a x := by
      rw [sum_mul]
      refine sum_le_sum fun S hS => mul_le_mul_of_nonneg_left ?_
        (prod_nonneg fun x hx => ha x ((mem_powersetCard.1 hS).1 hx))
      obtain ⟨hSE, hSc⟩ := mem_powersetCard.1 hS
      have hSb : ∑ x ∈ S, a x ≤ m * b := by
        refine (sum_le_card_nsmul S a b fun x hx => hb x (hSE hx)).trans ?_
        rw [nsmul_eq_mul, hSc]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_of_succ_le hk)) hb0
      rw [hc, sum_sdiff_eq_sub hSE]
      exact sub_le_sub_left hSb _
    rw [Nat.factorial_succ, mul_comm (k + 1), Nat.cast_mul, mul_assoc,
      succ_mul_sum_powersetCard_succ_prod, pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hk)) hc0

/-- **Sampling without replacement against sampling with replacement:** the average of
`∏_{x ∈ S} a x` over the `m`-subsets `S` of `E`, `n = |E|`, lies between `((∑ a - m b) / n)^m` and
`(∑ a / (n - m))^m`. -/
theorem expect_powersetCard_prod_mem_Icc {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {a : α → K} (ha : ∀ x ∈ E, 0 ≤ a x) {b : K} (hb : ∀ x ∈ E, a x ≤ b)
    (hb0 : 0 ≤ b) {m : ℕ} (hm : m < #E) (hmb : m * b ≤ ∑ x ∈ E, a x) :
    (𝔼 S ∈ E.powersetCard m, ∏ x ∈ S, a x) ∈
      Set.Icc (((∑ x ∈ E, a x - m * b) / #E) ^ m) (((∑ x ∈ E, a x) / (#E - m)) ^ m) := by
  set P := ∑ S ∈ E.powersetCard m, ∏ x ∈ S, a x with hP
  have hP0 : 0 ≤ P := sum_nonneg fun S hS =>
    prod_nonneg fun x hx => ha x ((mem_powersetCard.1 hS).1 hx)
  have hD : ((#E).descFactorial m : K) = (m ! : K) * (#E).choose m := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have hC : (0 : K) < (#E).choose m := by exact_mod_cast Nat.choose_pos hm.le
  have hD0 : (0 : K) < (#E).descFactorial m := by
    rw [hD]
    exact mul_pos (by exact_mod_cast m.factorial_pos) hC
  have hexp : (𝔼 S ∈ E.powersetCard m, ∏ x ∈ S, a x) = (m ! : K) * P / (#E).descFactorial m := by
    have hfac : (m ! : K) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    rw [expect_eq_sum_div_card, card_powersetCard, ← hP, hD, mul_div_mul_left _ _ hfac]
  have hn : (0 : K) < #E := by exact_mod_cast (Nat.zero_le m).trans_lt hm
  have hnm : (0 : K) < #E - m := sub_pos.2 (by exact_mod_cast hm)
  have hsub : ((#E : K) - m) ^ m ≤ (#E).descFactorial m := by
    rw [← Nat.cast_sub hm.le]
    exact_mod_cast (Nat.pow_le_pow_left (by omega) m).trans (Nat.pow_sub_le_descFactorial _ _)
  have hle : ((#E).descFactorial m : K) ≤ (#E : K) ^ m := by
    exact_mod_cast Nat.descFactorial_le_pow _ _
  rw [hexp, Set.mem_Icc, div_pow, div_pow]
  constructor
  · exact div_le_div₀ (mul_nonneg (Nat.cast_nonneg _) hP0)
      (pow_sub_le_factorial_mul_sum_powersetCard_prod ha hb hb0 hmb) hD0 hle
  · exact div_le_div₀ (pow_nonneg (sum_nonneg ha) _)
      (factorial_mul_sum_powersetCard_prod_le_pow ha m) (pow_pos hnm _) hsub

end Finset
