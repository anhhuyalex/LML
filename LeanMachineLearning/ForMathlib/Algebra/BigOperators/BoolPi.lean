/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset

/-!
# Sums over `α → Bool` are sums over `Finset α`

A configuration `x : α → Bool` is the indicator of the finset `{i | x i = true}`.

* `Fintype.sum_pi_bool`: `∑ x : α → Bool, F {i | x i} = ∑ S : Finset α, F S`.
* `Finset.prod_ite_bool_eq_pow_card`: `∏ i, (if x i then lam else 1) = lam ^ #{i | x i}`.
-/

@[expose] public section

open Finset

namespace Fintype

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Sum over Boolean configurations is the sum over finsets.** -/
theorem sum_pi_bool {M : Type*} [AddCommMonoid M] (F : Finset α → M) :
    ∑ x : α → Bool, F (univ.filter fun i => x i = true) = ∑ S : Finset α, F S :=
  (show (α → Bool) ≃ Finset α from
    { toFun := fun x => univ.filter fun i => x i = true
      invFun := fun S i => decide (i ∈ S)
      left_inv := fun x => by ext i; simp
      right_inv := fun S => by ext i; simp }).sum_comp F

end Fintype

namespace Finset

variable {α : Type*} [Fintype α] {R : Type*} [CommMonoid R]

/-- A product of per-site weights `lam` (selected) or `1` is `lam` to the number of selected
sites. -/
theorem prod_ite_bool_eq_pow_card (x : α → Bool) (lam : R) :
    ∏ i, (if x i then lam else 1) = lam ^ (univ.filter fun i => x i = true).card := by
  rw [prod_ite, prod_const_one, mul_one, prod_const]

end Finset

namespace Finset

variable {α : Type*} [Fintype α] [DecidableEq α] {R : Type*} [CommSemiring R]

/-- **A product of site weights summed over the configurations with at most one selected site**:
`∑_{#{x = true} ≤ 1} ∏_j w_j (x_j) = ∏_j w_j false + ∑_k w_k true ∏_{j ≠ k} w_j false`. -/
theorem sum_pi_bool_card_le_one (w : α → Bool → R) :
    ∑ x : α → Bool, (if (univ.filter fun i => x i = true).card ≤ 1 then 1 else 0) *
        ∏ j, w j (x j) =
      ∏ j, w j false + ∑ k, w k true * ∏ j ∈ univ.erase k, w j false := by
  have hx : ∀ x : α → Bool, ∏ j, w j (x j) =
      (∏ j ∈ univ.filter fun i => x i = true, w j true) *
        ∏ j ∈ univ.filter (· ∉ univ.filter fun i => x i = true), w j false := fun x => by
    have h : ∀ j, w j (x j) = if x j = true then w j true else w j false := fun j => by
      cases x j <;> simp
    simp only [h]
    rw [prod_ite]
    congr 2
    ext j
    simp
  simp only [hx]
  rw [Fintype.sum_pi_bool (fun S : Finset α => (if S.card ≤ 1 then (1 : R) else 0) *
    ((∏ j ∈ S, w j true) * ∏ j ∈ univ.filter (· ∉ S), w j false))]
  have hfilt : (univ.filter fun S : Finset α => S.card ≤ 1) =
      insert ∅ (univ.image fun k : α => ({k} : Finset α)) := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_image,
      Nat.le_one_iff_eq_zero_or_eq_one, card_eq_zero, card_eq_one]
    constructor
    · rintro (h | ⟨a, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a, h.symm⟩
    · rintro (h | ⟨a, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a, h.symm⟩
  simp only [ite_mul, one_mul, zero_mul]
  rw [← sum_filter, hfilt, sum_insert (by simp), sum_image (fun a _ b _ h => singleton_injective h)]
  congr 1
  · simp
  · refine sum_congr rfl fun k _ => ?_
    rw [prod_singleton]
    congr 1
    refine prod_congr (by ext; simp) fun _ _ => rfl


/-- **The same with one site `a₀` pinned to `s`**: the other sites carry the weights `w_j`. -/
theorem sum_pi_bool_card_le_one_pin (w : α → Bool → R) (a₀ : α) (s : Bool) :
    ∑ x : α → Bool, (if x a₀ = s then
        (if (univ.filter fun i => x i = true).card ≤ 1 then 1 else 0) *
          ∏ j ∈ univ.erase a₀, w j (x j) else 0) =
      if s then ∏ j ∈ univ.erase a₀, w j false else
        ∏ j ∈ univ.erase a₀, w j false +
          ∑ k ∈ univ.erase a₀, w k true * ∏ j ∈ (univ.erase a₀).erase k, w j false := by
  set w' : α → Bool → R := fun j b => if j = a₀ then (if b = s then 1 else 0) else w j b with hw'
  have h1 : ∀ x : α → Bool, ∏ j, w' j (x j) =
      (if x a₀ = s then 1 else 0) * ∏ j ∈ univ.erase a₀, w j (x j) := fun x => by
    rw [← mul_prod_erase univ _ (mem_univ a₀)]
    congr 1
    · simp [hw']
    · exact prod_congr rfl fun j hj => by simp [hw', ne_of_mem_erase hj]
  have h2 : ∀ x : α → Bool, (if x a₀ = s then
        (if (univ.filter fun i => x i = true).card ≤ 1 then (1 : R) else 0) *
          ∏ j ∈ univ.erase a₀, w j (x j) else 0) =
      (if (univ.filter fun i => x i = true).card ≤ 1 then 1 else 0) * ∏ j, w' j (x j) := fun x => by
    rw [h1]
    by_cases hx : x a₀ = s <;> simp [hx]
  simp only [h2]
  rw [sum_pi_bool_card_le_one w']
  have h3 : ∀ j ∈ univ.erase a₀, w' j = w j := fun j hj => by
    funext b; simp [hw', ne_of_mem_erase hj]
  have h4 : ∏ j, w' j false = if s then 0 else ∏ j ∈ univ.erase a₀, w j false := by
    rw [← mul_prod_erase univ _ (mem_univ a₀)]
    rw [prod_congr rfl fun j hj => by rw [h3 j hj]]
    cases s <;> simp [hw']
  have h5 : ∑ k, w' k true * ∏ j ∈ univ.erase k, w' j false =
      (if s then ∏ j ∈ univ.erase a₀, w j false else 0) +
        (if s then 0 else ∑ k ∈ univ.erase a₀, w k true *
          ∏ j ∈ (univ.erase a₀).erase k, w j false) := by
    rw [← add_sum_erase univ _ (mem_univ a₀)]
    congr 1
    · rw [prod_congr rfl fun j hj => by rw [h3 j hj]]
      cases s <;> simp [hw']
    · have h6 : ∀ k ∈ univ.erase a₀, w' k true * ∏ j ∈ univ.erase k, w' j false =
          (if s then 0 else 1) * (w k true * ∏ j ∈ (univ.erase a₀).erase k, w j false) :=
        fun k hk => by
          have hk' := ne_of_mem_erase hk
          rw [← mul_prod_erase (univ.erase k) _ (mem_erase.2 ⟨hk'.symm, mem_univ a₀⟩),
            erase_right_comm]
          rw [prod_congr rfl fun j hj => by
            rw [h3 j (mem_erase.2 ⟨(ne_of_mem_erase (mem_of_mem_erase hj)), mem_univ j⟩)]]
          cases s <;> simp [hw', hk']
      rw [sum_congr rfl h6, ← mul_sum]
      cases s <;> simp
  rw [h4, h5]
  cases s <;> simp

end Finset
