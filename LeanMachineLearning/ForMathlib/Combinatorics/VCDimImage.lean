/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Combinatorics.SetFamily.VCDimSet

/-!
# Operations on a class of sets that do not increase the VC dimension

If membership of `y` in a new set depends only on `y` and on whether `π y` is in the old set, then
the new class has at most the VC dimension of the old one. This covers preimages, complements,
and the intersections and symmetric differences with a fixed set.

## Main results

* `Set.vcDimSet_image_setOf_le`: the general statement.
* `Set.vcDimSet_image_compl`: the complements have the same VC dimension.
-/

public section

namespace Set

variable {X Y : Type*}

/-- **Pointwise operations do not increase the VC dimension**: if membership of `y` in the new set
is a function `φ y` of the truth of `π y ∈ A`, then the new class has at most the VC dimension of
the class of the sets `A`. -/
theorem vcDimSet_image_setOf_le (π : Y → X) (φ : Y → Prop → Prop) (C : Set (Set X)) :
    ((fun A ↦ {y | φ y (π y ∈ A)}) '' C).vcDimSet ≤ C.vcDimSet := by
  classical
  refine vcDimSet_le_iff.2 fun s hs ↦ ?_
  have hs' (u : Finset Y) (hu : u ⊆ s) : ∃ A ∈ C, ∀ y ∈ s, φ y (π y ∈ A) ↔ y ∈ u := by
    obtain ⟨-, ⟨A, hA, rfl⟩, h⟩ := hs u hu
    exact ⟨A, hA, h⟩
  obtain ⟨A₀, -, h₀⟩ := hs' ∅ (Finset.empty_subset s)
  obtain ⟨A₁, -, h₁⟩ := hs' s subset_rfl
  have hinj : InjOn π s := fun y hy y' hy' h ↦ by
    by_contra hne
    obtain ⟨A, -, hA⟩ := hs' {y} (Finset.singleton_subset_iff.2 hy)
    have e : φ y (π y ∈ A) := (hA y hy).2 (Finset.mem_singleton_self y)
    have e' : ¬ φ y' (π y ∈ A) := fun hφ ↦
      hne (Finset.mem_singleton.1 ((hA y' hy').1 (h ▸ hφ))).symm
    have e₀ : ¬ φ y (π y ∈ A₀) := fun hφ ↦ Finset.notMem_empty y ((h₀ y hy).1 hφ)
    have e₁' : φ y' (π y ∈ A₁) := by simpa only [h] using (h₁ y' hy').2 hy'
    have e₁ : φ y (π y ∈ A₁) := (h₁ y hy).2 hy
    clear hA h₀ h₁ hs hs'
    by_cases a₀ : π y ∈ A₀ <;> by_cases a₁ : π y ∈ A₁ <;> by_cases a : π y ∈ A <;>
      simp_all only [not_true_eq_false]
  rw [← Finset.card_image_of_injOn hinj]
  refine card_le_vcDimSet fun u _ ↦ ?_
  obtain ⟨A, hA, h⟩ := hs' {y ∈ s | φ y (π y ∈ u)} (Finset.filter_subset _ _)
  refine ⟨A, hA, Finset.forall_mem_image.2 fun y hy ↦ ?_⟩
  have e := h y hy
  have e₀ := h₀ y hy
  have e₁ := h₁ y hy
  by_cases a₀ : π y ∈ A₀ <;> by_cases a₁ : π y ∈ A₁ <;> by_cases a : π y ∈ A <;>
    by_cases b : π y ∈ u <;> simp_all

/-- The complements of the sets of a class shatter the same finite sets as the class, so they have
the same VC dimension. -/
theorem vcDimSet_image_compl (C : Set (Set X)) : (compl '' C).vcDimSet = C.vcDimSet := by
  have key (D : Set (Set X)) : (compl '' D).vcDimSet ≤ D.vcDimSet :=
    vcDimSet_image_setOf_le id (fun _ ↦ Not) D
  exact (key C).antisymm (by simpa only [compl_compl_image] using key (compl '' C))

end Set
