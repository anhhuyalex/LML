/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Polarization: a symmetric multilinear form vanishing on the diagonal is zero

* `MultilinearMap.apply_eq_zero_of_diagonal_eq_zero`: over a characteristic-zero commutative
  ring `R` without zero divisors, a multilinear form `M : MultilinearMap R (fun _ : ι ↦ E) R` with
  finitely many arguments that is invariant under permuting its arguments and vanishes on every
  diagonal tuple `(a, …, a)` is zero.

This is the vanishing form of the polarization identity (E. G. F. Thomas, *A polarization identity
for multilinear maps*, Theorem 1, <https://arxiv.org/abs/1309.1275>).  It is used to show that a
joint cumulant vanishing on diagonal linear combinations vanishes identically
(`Renormalization.jointCumulant_eq_zero_of_diagonal_linearCombination`).
-/

@[expose] public section

open scoped BigOperators

namespace MultilinearMap

variable {R ι : Type*} [CommRing R]

private def finsetComplEquiv [Fintype ι] [DecidableEq ι] : Finset ι ≃ Finset ι where
  toFun s := sᶜ
  invFun s := sᶜ
  left_inv s := by simp
  right_inv s := by simp

private lemma polarizationCoefficient [Fintype ι] [DecidableEq ι] (r : Finset ι) :
    (∑ s : Finset ι, if r ⊆ s then
      (-1 : R) ^ (Fintype.card ι - s.card) else 0) =
      if r = Finset.univ then 1 else 0 := by
  rw [← Finset.sum_filter]
  calc
    (∑ s ∈ (Finset.univ.filter (r ⊆ ·)),
        (-1 : R) ^ (Fintype.card ι - s.card)) =
        ∑ t ∈ rᶜ.powerset, (-1 : R) ^ t.card := by
          apply Finset.sum_equiv (@finsetComplEquiv ι _ _)
          · intro s
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_powerset]
            exact (Finset.compl_subset_compl (s := s) (t := r)).symm
          · intro s hs
            change (-1 : R) ^ (Fintype.card ι - s.card) = (-1 : R) ^ sᶜ.card
            rw [Finset.card_compl]
    _ = if rᶜ = ∅ then 1 else 0 := by
      have h := congrArg (Int.cast : ℤ → R) (Finset.sum_powerset_neg_one_pow_card (x := rᶜ))
      push_cast [apply_ite (Int.cast : ℤ → R)] at h
      exact h
    _ = if r = Finset.univ then 1 else 0 := by simp

/-- A symmetric finite multilinear form, over a characteristic-zero ring without zero divisors,
that vanishes on the diagonal vanishes on every tuple.

This is the vanishing form of the polarization identity.  Expanding the alternating sum of
diagonal values leaves only surjective self-maps of the argument index type.  Since the type is
finite, these are permutations; symmetry identifies all surviving summands, so the sum is
`(Fintype.card ι)! * M v`.  The factorial is nonzero because `R` has characteristic zero.

Reference: Erik G. F. Thomas, *A polarization identity for multilinear maps*, Theorem 1,
<https://arxiv.org/abs/1309.1275>. -/
theorem apply_eq_zero_of_diagonal_eq_zero [NoZeroDivisors R] [CharZero R]
    {E : Type*} [Finite ι] [AddCommMonoid E] [Module R E]
    (M : MultilinearMap R (fun _ : ι ↦ E) R)
    (hsymm : ∀ (e : Equiv.Perm ι) (A : ι → E),
      M (fun i ↦ A (e.symm i)) = M A)
    (hdiag : ∀ a : E, M (fun _ : ι ↦ a) = 0) (v : ι → E) : M v = 0 := by
  classical
  let _ := Fintype.ofFinite ι
  let T : (ι → ι) → R := fun f ↦ M (fun i ↦ v (f i))
  have hexpand (s : Finset ι) :
      M (fun _ : ι ↦ ∑ j ∈ s, v j) =
        ∑ f : ι → ι, if Finset.univ.image f ⊆ s then T f else 0 := by
    rw [M.map_sum_finset (fun _ j ↦ v j) (fun _ ↦ s)]
    have hpi : Fintype.piFinset (fun _ : ι ↦ s) =
        (Finset.univ : Finset (ι → ι)).filter
          (fun f ↦ Finset.univ.image f ⊆ s) := by
      ext f
      simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.image_subset_iff, true_implies]
    rw [hpi, Finset.sum_filter]
  have himage (f : ι → ι) :
      Finset.univ.image f = Finset.univ ↔ Function.Surjective f := by
    constructor
    · intro hf y
      have hy : y ∈ Finset.univ.image f := by simp [hf]
      simpa using hy
    · exact Finset.image_univ_of_surjective
  have hzero :
      (∑ s : Finset ι, (-1 : R) ^ (Fintype.card ι - s.card) *
        M (fun _ : ι ↦ ∑ j ∈ s, v j)) = 0 := by
    simp only [hdiag, mul_zero, Finset.sum_const_zero]
  have hsurj : (∑ f : ι → ι, if Function.Surjective f then T f else 0) = 0 := by
    calc
      (∑ f : ι → ι, if Function.Surjective f then T f else 0) =
          ∑ f : ι → ι,
            (∑ s : Finset ι, if Finset.univ.image f ⊆ s then
              (-1 : R) ^ (Fintype.card ι - s.card) else 0) * T f := by
            apply Finset.sum_congr rfl
            intro f hf
            simp only [polarizationCoefficient, himage, ite_mul, one_mul, zero_mul]
      _ = ∑ s : Finset ι, (-1 : R) ^ (Fintype.card ι - s.card) *
          (∑ f : ι → ι, if Finset.univ.image f ⊆ s then T f else 0) := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro s hs
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro f hf
            by_cases hfs : Finset.univ.image f ⊆ s <;> simp [hfs]
      _ = ∑ s : Finset ι, (-1 : R) ^ (Fintype.card ι - s.card) *
          M (fun _ : ι ↦ ∑ j ∈ s, v j) := by simp_rw [hexpand]
      _ = 0 := hzero
  let surjEquivPerm : {f : ι → ι // Function.Surjective f} ≃ Equiv.Perm ι := {
    toFun f := Equiv.ofBijective f.1 f.2.bijective_of_finite
    invFun e := ⟨e, e.surjective⟩
    left_inv f := by ext i; rfl
    right_inv e := by ext i; rfl }
  have hfactorial : ((Fintype.card ι).factorial : R) * M v = 0 := by
    calc
      ((Fintype.card ι).factorial : R) * M v =
          (∑ f : ι → ι, if Function.Surjective f then T f else 0) := by
        symm
        calc
          (∑ f : ι → ι, if Function.Surjective f then T f else 0) =
              ∑ f : {f : ι → ι // Function.Surjective f}, T f.1 := by
            rw [← Finset.sum_filter]
            apply Finset.sum_subtype
            intro f
            simp
          _ = ∑ e : Equiv.Perm ι, T e := by
            apply Fintype.sum_equiv surjEquivPerm
            intro f
            rfl
          _ = ∑ _e : Equiv.Perm ι, M v := by
            apply Finset.sum_congr rfl
            intro e he
            exact hsymm e.symm v
          _ = ((Fintype.card ι).factorial : R) * M v := by
            simp [Fintype.card_perm]
      _ = 0 := hsurj
  have hfac : ((Fintype.card ι).factorial : R) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact (mul_eq_zero.mp hfactorial).resolve_left hfac

end MultilinearMap
