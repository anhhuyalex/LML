/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Contracting connected fibres preserves the number of connected components

## Main results

* `SimpleGraph.natCard_connectedComponent_eq_of_surjective`: a surjection of vertex sets that sends
  edges to connections, lifts edges to connections and has connected fibres preserves the number of
  connected components.
-/

public section

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {f : V → W}

/-- **Contracting connected fibres** preserves the number of connected components. -/
theorem natCard_connectedComponent_eq_of_surjective (hf : Function.Surjective f)
    (hmap : ∀ a b, G.Adj a b → H.Reachable (f a) (f b))
    (hlift : ∀ x y, H.Adj x y → ∃ a b, f a = x ∧ f b = y ∧ G.Reachable a b)
    (hfib : ∀ a b, f a = f b → G.Reachable a b) :
    Nat.card G.ConnectedComponent = Nat.card H.ConnectedComponent := by
  have hto : ∀ a b, G.Reachable a b → H.Reachable (f a) (f b) := fun a b h ↦ by
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact .refl _
    | tail _ hadj ih => exact ih.trans (hmap _ _ hadj)
  have hof : ∀ x y, H.Reachable x y → ∀ a b, f a = x → f b = y → G.Reachable a b := by
    intro x y h
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact fun a b ha hb ↦ hfib a b (ha.trans hb.symm)
    | tail _ hadj ih =>
      intro a b ha hb
      obtain ⟨u, v, hu, hv, huv⟩ := hlift _ _ hadj
      exact ((ih a u ha hu).trans huv).trans (hfib v b (hv.trans hb.symm))
  refine Nat.card_congr (Equiv.ofBijective (Quot.map f hto) ⟨?_, ?_⟩)
  · rintro ⟨a⟩ ⟨b⟩ h
    exact ConnectedComponent.sound (hof _ _ (ConnectedComponent.exact h) a b rfl rfl)
  · rintro ⟨x⟩
    obtain ⟨a, rfl⟩ := hf x
    exact ⟨Quot.mk _ a, rfl⟩

end SimpleGraph
