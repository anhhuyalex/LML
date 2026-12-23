/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Sum

/-!
# Numbering a finite type block by block

A map `b : ι → J` cuts a finite type `ι` into blocks. Numbering the elements of each block gives an
injection `ι → J × ℕ` along which sums over `ι` become sums over initial segments of the blocks
(`Fintype.exists_blockIndex`). For a sum type the two blocks are the fibres of `Sum.isRight`
(`Fintype.card_subtype_isRight`).
-/

@[expose] public section

open Finset

/-- The coordinates of a finite type split into blocks can be given distinct positions in an array
indexed by the block and the rank within it, and sums over the coordinates are sums over the array.
-/
theorem Fintype.exists_blockIndex {J ι : Type*} [Fintype J] [DecidableEq J] [Fintype ι]
    (b : ι → J) :
    ∃ e : ι → J × ℕ, Function.Injective e ∧ (∀ i, (e i).1 = b i) ∧ ∀ {M : Type*}
      [AddCommMonoid M] (h : J × ℕ → M),
        ∑ i, h (e i) = ∑ j, ∑ a ∈ range (Fintype.card {i // b i = j}), h (j, a) := by
  set E : ι ≃ Σ j, Fin (Fintype.card {i // b i = j}) :=
    (Equiv.sigmaFiberEquiv b).symm.trans (Equiv.sigmaCongrRight fun _ => Fintype.equivFin _)
  refine ⟨fun i => ((E i).1, (E i).2), ?_, fun i => rfl, fun {M} _ h => ?_⟩
  · refine Function.Injective.comp (g := fun p : Σ j, Fin (Fintype.card {i // b i = j}) =>
      (p.1, (p.2 : ℕ))) ?_ E.injective
    rintro ⟨j, a⟩ ⟨j', a'⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    dsimp only at h1 h2
    subst h1
    rw [Fin.ext h2]
  · rw [E.sum_comp fun p => h (p.1, (p.2 : ℕ)), Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun j _ => Fin.sum_univ_eq_sum_range (fun a => h (j, a)) _

/-- The number of elements of each of the two blocks of a sum type. -/
theorem Fintype.card_subtype_isRight {α β : Type*} [Fintype α] [Fintype β] (b : Bool) :
    Fintype.card {i : α ⊕ β // i.isRight = b} =
      bif b then Fintype.card β else Fintype.card α := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_sum_type]
  cases b <;> simp
