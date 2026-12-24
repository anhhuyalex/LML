/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

/-!
# Products and sums over subtypes and classes

* `Fintype.prod_dite_eq_prod_subtype`, `Fintype.sum_dite_eq_sum_subtype`: a product (sum) over a
  finite type of `if h : P a then g ⟨a, h⟩ else 1` (`else 0`) is the product (sum) of `g` over the
  subtype `{a // P a}`. This is how a function on a subtype is extended by zero.
* `Finset.card_univ_filter_coe`, `Finset.prod_univ_erase_coe`, `Finset.prod_univ_erase_erase_coe`:
  counting and multiplying over a finset viewed as a type.
* `Finset.prod_erase_eq_prod_erase`: removing either of two members with the same value of `f`.
* `Finset.sum_ite_mul_eq_card_mul`: the sum over a class on which the summand is constant.
-/

@[expose] public section

namespace Fintype

/-- A product over a finite type of a `dite` equal to `1` outside a subtype is the product over
the subtype. -/
@[to_additive /-- A sum over a finite type of a `dite` that vanishes outside a subtype is the sum
over the subtype. -/]
theorem prod_dite_eq_prod_subtype {α M : Type*} [Fintype α] [CommMonoid M] (P : α → Prop)
    [DecidablePred P] (g : {a // P a} → M) :
    ∏ a : α, (if h : P a then g ⟨a, h⟩ else 1) = ∏ q : {a // P a}, g q := by
  rw [← Fintype.prod_subtype_mul_prod_subtype P]
  have h2 : ∏ x : {x // ¬P x}, (if h : P x.val then g ⟨x.val, h⟩ else 1) = 1 :=
    Finset.prod_eq_one fun x _ => by simp [x.property]
  rw [h2, mul_one]
  exact Finset.prod_congr rfl fun x _ => by simp [x.property]

end Fintype

namespace Finset

/-- Counting the elements of `s` that satisfy `P`, with `s` viewed as a type or as a finset. -/
theorem card_univ_filter_coe {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    (univ.filter fun a : s => P a).card = (s.filter P).card := by
  simp only [card_filter]
  exact sum_coe_sort s fun a => if P a then 1 else 0

/-- A product over `s` without one of its elements, with `s` viewed as a type or as a finset. -/
@[to_additive /-- A sum over `s` without one of its elements, with `s` viewed as a type or as a
finset. -/]
theorem prod_univ_erase_coe {α M : Type*} [DecidableEq α] [CommMonoid M] (s : Finset α)
    (a : s) (f : α → M) : ∏ x ∈ univ.erase a, f x = ∏ x ∈ s.erase a, f x :=
  (prod_map (univ.erase a) (Function.Embedding.subtype _) f).symm.trans <| by
    rw [map_erase, univ_eq_attach, attach_map_val, Function.Embedding.subtype_apply]

/-- A product over `s` without two of its elements, with `s` viewed as a type or as a finset. -/
@[to_additive /-- A sum over `s` without two of its elements, with `s` viewed as a type or as a
finset. -/]
theorem prod_univ_erase_erase_coe {α M : Type*} [DecidableEq α] [CommMonoid M] (s : Finset α)
    (a b : s) (f : α → M) :
    ∏ x ∈ (univ.erase a).erase b, f x = ∏ x ∈ (s.erase (a : α)).erase b, f x := by
  refine prod_nbij Subtype.val (fun x hx => ?_) Subtype.val_injective.injOn (fun x hx => ?_)
    fun _ _ => rfl
  · simp only [mem_erase, mem_univ, and_true, ne_eq, Subtype.ext_iff] at hx ⊢
    exact ⟨hx.1, hx.2, x.property⟩
  · simp only [coe_erase, Set.mem_sdiff, mem_coe, Set.mem_singleton_iff] at hx
    exact ⟨⟨x, hx.1.1⟩, by
      simpa only [mem_coe, mem_erase, mem_univ, and_true, ne_eq, Subtype.ext_iff]
        using ⟨hx.2, hx.1.2⟩, rfl⟩

/-- A sum of `Y` against the indicator of a class on which `Y` is constant is the size of the class
times the common value. -/
theorem sum_ite_mul_eq_card_mul {α R : Type*} [NonAssocSemiring R] (s : Finset α) (P : α → Prop)
    [DecidablePred P] {Y : α → R} {y : R} (hY : ∀ a ∈ s, P a → Y a = y) :
    ∑ a ∈ s, (if P a then 1 else 0) * Y a = ((s.filter P).card : R) * y := by
  rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  exact sum_congr rfl fun a ha => by split_ifs with h <;> simp [*]

/-- If `f` takes the same value at two members of `s`, removing either of them leaves the same
product. No cancellation is needed. -/
theorem prod_erase_eq_prod_erase {J A : Type*} [DecidableEq J] [CommMonoid A] {s : Finset J}
    {i j : J} (hi : i ∈ s) (hj : j ∈ s) {f : J → A} (hf : f i = f j) :
    ∏ x ∈ s.erase i, f x = ∏ x ∈ s.erase j, f x := by
  obtain rfl | hij := eq_or_ne i j
  · rfl
  rw [← mul_prod_erase _ f (mem_erase.2 ⟨hij.symm, hj⟩), ← mul_prod_erase _ f
    (mem_erase.2 ⟨hij, hi⟩), hf, erase_right_comm]

end Finset
