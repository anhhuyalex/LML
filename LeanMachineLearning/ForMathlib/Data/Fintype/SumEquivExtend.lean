/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Set

/-!
# Extending an injection to an equivalence with a sum

An injection `f : κ ↪ γ` of finite types extends to an equivalence `α ⊕ κ ≃ γ`, for every type `α`
with the right number of elements. The result says nothing about the images of the points of `α`.
-/

@[expose] public section

/-- **An enumeration of a finite type with given points in the second part.** -/
theorem Function.Embedding.exists_sum_equiv_inr_eq {α κ γ : Type*} [Fintype α] [Fintype κ]
    [Fintype γ] (h : Fintype.card α + Fintype.card κ = Fintype.card γ) (f : κ ↪ γ) :
    ∃ e : α ⊕ κ ≃ γ, ∀ k, e (.inr k) = f k := by
  classical
  let e₁ : α ≃ ↥(Set.range f)ᶜ := Fintype.equivOfCardEq (by
    rw [Fintype.card_compl_set, Fintype.card_range]
    omega)
  exact ⟨(Equiv.sumComm α κ).trans (((Equiv.ofInjective f f.injective).sumCongr e₁).trans
    (Equiv.Set.sumCompl (Set.range f))), fun k => rfl⟩

/-- The two halves of an injection on `V ⊕ V`, both restricted to the points with a property `P`,
have disjoint ranges and are injective. -/
theorem Function.Injective.sumElim_subtype_val {V R : Type*} {g : V ⊕ V → R}
    (hg : Function.Injective g) (P : V → Prop) :
    Function.Injective (Sum.elim (fun u : {u // P u} => g (.inl u.val))
      fun u : {u // P u} => g (.inr u.val)) :=
  Sum.elim_injective.2 ⟨hg.comp (Sum.inl_injective.comp Subtype.val_injective),
    hg.comp (Sum.inr_injective.comp Subtype.val_injective), fun _ _ => hg.ne Sum.inl_ne_inr⟩
