/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fin.SuccPred

/-!
# Moving a slot to the last place

A tuple `c : Fin (q + 1) → α` is the tuple `Fin.snoc (c ∘ u.succAbove) (c u)` of the other entries
followed by the entry at `u`, read through a permutation of the slots that sends `u` to the last
slot and `u.succAbove k` to `k.castSucc`.
-/

@[expose] public section

namespace Fin

/-- **Moving the slot `u` to the last place** is a permutation of `Fin (q + 1)`. -/
theorem exists_perm_succAbove_eq_castSucc {q : ℕ} (u : Fin (q + 1)) :
    ∃ σ : Equiv.Perm (Fin (q + 1)), σ u = Fin.last q ∧ ∀ k, σ (u.succAbove k) = k.castSucc := by
  refine ⟨(finSuccEquiv' u).trans (finSuccEquiv' (Fin.last q)).symm, ?_, fun k => ?_⟩
  · simp
  · simp

/-- **A tuple is the tuple of its other entries followed by the entry at `u`, read through the
permutation `σ` of the slots** that moves `u` to the last place. -/
theorem eq_snoc_comp_perm {q : ℕ} {α : Type*} (u : Fin (q + 1)) (σ : Equiv.Perm (Fin (q + 1)))
    (hu : σ u = Fin.last q) (hk : ∀ k, σ (u.succAbove k) = k.castSucc) (c : Fin (q + 1) → α) :
    c = Fin.snoc (α := fun _ => α) (fun k => c (u.succAbove k)) (c u) ∘ σ := by
  funext i
  refine Fin.succAboveCases u ?_ (fun k => ?_) i
  · simp [hu]
  · simp [hk]

end Fin
