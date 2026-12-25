/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Sym
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Symmetric off-diagonal finite sums

This elementary reindexing is useful whenever a symmetric covariance kernel is
first summed over ordered pairs and then over unordered pairs.
-/

@[expose] public section

open Finset
open scoped BigOperators

/-- A symmetric off-diagonal double sum is twice its strictly ordered half.
The result is stated for every finite linear order, rather than a particular
replica type, and for values in any (not necessarily associative) semiring. -/
theorem sum_sum_offDiag_eq_two_sum_lt {ι R : Type*} [Fintype ι] [LinearOrder ι]
    [NonAssocSemiring R] (U : ι → ι → R) (hU : ∀ a b, U a b = U b a) :
    (∑ a, ∑ b, if a = b then 0 else U a b) = 2 * ∑ p : ι × ι with p.1 < p.2, U p.1 p.2 := by
  rw [← Finset.sum_product' (f := fun a b => if a = b then 0 else U a b), Finset.univ_product_univ]
  have hpt (p : ι × ι) : (if p.1 = p.2 then 0 else U p.1 p.2) =
      (if p.1 < p.2 then U p.1 p.2 else 0) + (if p.2 < p.1 then U p.1 p.2 else 0) := by
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_filter]
  rw [two_mul]
  congr 1
  exact Finset.sum_equiv (Equiv.prodComm ι ι) (by simp) fun p _ => hU _ _

/-- Summing a function of the ordered pairs `a ≠ b` of a finite set in either order. -/
theorem sum_sum_erase_comm {ι M : Type*} [DecidableEq ι] [AddCommMonoid M] {s : Finset ι}
    (g : ι → ι → M) : ∑ a ∈ s, ∑ b ∈ s.erase a, g a b = ∑ b ∈ s, ∑ a ∈ s.erase b, g a b :=
  Finset.sum_comm' fun _ _ => by simp only [mem_erase, ne_comm]; tauto

/-- The iterated sum over the ordered pairs `a ≠ b` of a finite set is the sum over
`Finset.offDiag`. -/
theorem Finset.sum_sum_erase_eq_sum_offDiag {ι M : Type*} [DecidableEq ι] [AddCommMonoid M]
    (s : Finset ι) (g : ι → ι → M) :
    ∑ a ∈ s, ∑ b ∈ s.erase a, g a b = ∑ p ∈ s.offDiag, g p.1 p.2 :=
  (Finset.sum_finset_product' s.offDiag s (fun a => s.erase a) fun p => by
    simp only [mem_offDiag, mem_erase, ne_comm]; tauto).symm

/-- Separate the row and column through `a` from an ordered off-diagonal sum. -/
theorem Finset.sum_sum_erase_eq_sum_erase_add {ι A : Type*} [DecidableEq ι] [AddCommMonoid A]
    {s : Finset ι} {a : ι} (ha : a ∈ s) (f : ι → ι → A) :
    ∑ i ∈ s, ∑ j ∈ s.erase i, f i j =
      (∑ i ∈ s.erase a, ∑ j ∈ (s.erase a).erase i, f i j) +
        ∑ j ∈ s.erase a, (f a j + f j a) := by
  rw [← s.sum_erase_add _ ha]
  have hrow (i : ι) (hi : i ∈ s.erase a) :
      ∑ j ∈ s.erase i, f i j = (∑ j ∈ (s.erase a).erase i, f i j) + f i a := by
    rw [← (s.erase i).sum_erase_add _ (mem_erase.2 ⟨(mem_erase.1 hi).1.symm, ha⟩),
      erase_right_comm]
  rw [sum_congr rfl hrow, sum_add_distrib, sum_add_distrib]
  ac_rfl

/-- **Splitting off the terms with `b = c`.** In a triple sum with `b, c ≠ a`, the terms with
`b = c` are separated from those with `a, b, c` pairwise distinct. -/
theorem Finset.sum_sum_erase_sum_erase_eq_add {ι A : Type*} [DecidableEq ι] [AddCommMonoid A]
    (s : Finset ι) (f : ι → ι → ι → A) :
    ∑ a ∈ s, ∑ b ∈ s.erase a, ∑ c ∈ s.erase a, f a b c =
      (∑ a ∈ s, ∑ b ∈ s.erase a, f a b b) +
        ∑ a ∈ s, ∑ b ∈ s.erase a, ∑ c ∈ (s.erase a).erase b, f a b c := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun b hb => (add_sum_erase _ _ hb).symm

/-- A constant summed over the triples of pairwise distinct indices is counted
`#s (#s - 1) (#s - 2)` times. -/
theorem Finset.sum_sum_erase_sum_erase_erase_const {ι A : Type*} [DecidableEq ι]
    [AddCommMonoid A] (s : Finset ι) (x : A) :
    ∑ a ∈ s, ∑ b ∈ s.erase a, ∑ _c ∈ (s.erase a).erase b, x =
      (s.card * (s.card - 1) * (s.card - 2)) • x := by
  have hb (a : ι) (ha : a ∈ s) (b : ι) (hb : b ∈ s.erase a) :
      ∑ c ∈ (s.erase a).erase b, x = (s.card - 2) • x := by
    rw [sum_const, card_erase_of_mem hb, card_erase_of_mem ha, Nat.sub_sub]
  have ha (a : ι) (ha : a ∈ s) :
      ∑ b ∈ s.erase a, ∑ c ∈ (s.erase a).erase b, x = (s.card - 1) • ((s.card - 2) • x) := by
    rw [sum_congr rfl (hb a ha), sum_const, card_erase_of_mem ha]
  rw [sum_congr rfl ha, sum_const, mul_nsmul', mul_nsmul']

/-- In a triple sum with `b, c ≠ a`, separate the terms with `b = c`. If the terms with
three distinct indices all equal `x`, each pair `(a,b)` contributes `#s - 2` copies of `x`. -/
theorem Finset.sum_sum_erase_sum_erase_eq_of_eq_of_distinct {ι A : Type*} [DecidableEq ι]
    [AddCommMonoid A] (s : Finset ι) (f : ι → ι → ι → A) (x : A)
    (h : ∀ a ∈ s, ∀ b ∈ s.erase a, ∀ c ∈ (s.erase a).erase b, f a b c = x) :
    ∑ a ∈ s, ∑ b ∈ s.erase a, ∑ c ∈ s.erase a, f a b c =
      (∑ a ∈ s, ∑ b ∈ s.erase a, f a b b) +
        (s.card * (s.card - 1) * (s.card - 2)) • x := by
  rw [sum_sum_erase_sum_erase_eq_add, ← sum_sum_erase_sum_erase_erase_const]
  congr 1
  exact sum_congr rfl fun a ha => sum_congr rfl fun b hb => sum_congr rfl (h a ha b hb)

/-- A sum over all indices but one is bounded by the number of indices times a uniform bound. -/
theorem abs_sum_erase_le {ι : Type*} [Fintype ι] [DecidableEq ι] {g : ι → ℝ} {D : ℝ}
    (hg : ∀ a, |g a| ≤ D) (a : ι) :
    |∑ b ∈ Finset.univ.erase a, g b| ≤ Fintype.card ι * D := by
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.erase_subset a _) fun _ _ _ => abs_nonneg _)).trans ?_
  simpa using Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hg b

/-- A sum over all indices but one, as a sum with the excluded index set to zero. -/
theorem sum_erase_eq_sum_ite {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (g : ι → M) (a : ι) :
    ∑ b ∈ Finset.univ.erase a, g b = ∑ b, if a = b then 0 else g b := by
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
  exact Finset.sum_congr (by ext; simp [eq_comm]) fun _ _ => rfl

/-- Reindexing a sum over all indices but one by a permutation. -/
theorem sum_erase_comp_equiv {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (e : ι ≃ ι) (g : ι → M) (a : ι) :
    ∑ b ∈ Finset.univ.erase a, g (e b) = ∑ b ∈ Finset.univ.erase (e a), g b := by
  simp only [sum_erase_eq_sum_ite]
  rw [← Equiv.sum_comp e fun b => if e a = b then 0 else g b]
  simp only [e.apply_eq_iff_eq]

/-- Strictly ordered pairs, as a filtered finite sum or a sum over the subtype. -/
theorem sum_filter_lt_eq_sum_subtype {ι M : Type*} [Fintype ι] [LinearOrder ι] [AddCommMonoid M]
    (f : ι × ι → M) :
    ∑ p : ι × ι with p.1 < p.2, f p = ∑ p : {p : ι × ι // p.1 < p.2}, f p.val :=
  Finset.sum_subtype _ (by simp) f

/-- Strictly ordered pairs are automatically off-diagonal. -/
theorem filter_offDiag_lt {ι : Type*} [Fintype ι] [LinearOrder ι] :
    (Finset.univ : Finset ι).offDiag.filter (fun p : ι × ι => p.1 < p.2) =
      (Finset.univ : Finset (ι × ι)).filter fun p => p.1 < p.2 := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
    and_iff_right_iff_imp]
  exact fun h => h.ne

/-- **Ordered half of a symmetrized double sum.**  The sum over strictly ordered pairs of
`X a b + X b a` is the full double sum of `X` minus its diagonal.  It holds for values in every
additive commutative group, with no division by `2`. -/
theorem sum_filter_lt_add_swap {ι M : Type*} [Fintype ι] [LinearOrder ι] [AddCommGroup M]
    (X : ι → ι → M) :
    ∑ p : ι × ι with p.1 < p.2, (X p.1 p.2 + X p.2 p.1) =
      (∑ a, ∑ b, X a b) - ∑ a, X a a := by
  have hpt (p : ι × ι) : X p.1 p.2 = (if p.1 < p.2 then X p.1 p.2 else 0) +
      (if p.2 < p.1 then X p.1 p.2 else 0) + (if p.1 = p.2 then X p.1 p.2 else 0) := by
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  have hgt : ∑ p : ι × ι with p.2 < p.1, X p.1 p.2 = ∑ p : ι × ι with p.1 < p.2, X p.2 p.1 :=
    Finset.sum_equiv (Equiv.prodComm ι ι) (by simp) fun p _ => rfl
  have hdiag : ∑ p : ι × ι with p.1 = p.2, X p.1 p.2 = ∑ a, X a a := by
    rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
    simp
  rw [← Finset.sum_product' (f := X), Finset.univ_product_univ]
  have h1 : (∑ p : ι × ι, X p.1 p.2) = ∑ p : ι × ι with p.1 < p.2, X p.1 p.2 +
      ∑ p : ι × ι with p.2 < p.1, X p.1 p.2 + ∑ p : ι × ι with p.1 = p.2, X p.1 p.2 := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← sum_add_distrib,
      ← sum_add_distrib]
    exact sum_congr rfl fun p _ => hpt p
  rw [h1, hgt, hdiag, sum_add_distrib]
  rw [add_sub_cancel_right]
