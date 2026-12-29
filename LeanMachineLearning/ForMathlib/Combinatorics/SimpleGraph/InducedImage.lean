/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Image

/-!
# The graph induced on the image of a finite set

Mathlib's `SimpleGraph.Iso.induce` transports induced graphs along an isomorphism of the whole
graphs. Here the map only needs to be injective on the set and to preserve and reflect adjacency
there.
-/

public section

open Finset

namespace SimpleGraph

variable {V W : Type*} [DecidableEq W]

/-- A map which is injective on `S` and preserves and reflects adjacency there identifies the graph
induced on `S` with the one induced on its image. -/
theorem exists_induce_image_iso (G : SimpleGraph V) (H : SimpleGraph W) (e : V → W)
    (S : Finset V) (hinj : Set.InjOn e S)
    (hadj : ∀ v ∈ S, ∀ w ∈ S, (H.Adj (e v) (e w) ↔ G.Adj v w)) :
    ∃ φ : G.induce (SetLike.coe S : Set V) ≃g H.induce (SetLike.coe (S.image e) : Set W),
      ∀ v, (φ v).val = e v.val := by
  have hmem (v : (SetLike.coe S : Set V)) : e v ∈ S.image e := mem_image_of_mem e v.property
  let τ : (SetLike.coe S : Set V) ≃ (SetLike.coe (S.image e) : Set W) :=
    Equiv.ofBijective (fun v ↦ ⟨e v, hmem v⟩)
      ⟨fun v w h ↦ Subtype.ext (hinj v.property w.property (congrArg Subtype.val h)),
        fun ⟨y, hy⟩ ↦ by
          obtain ⟨v, hv, rfl⟩ := mem_image.1 hy
          exact ⟨⟨v, hv⟩, rfl⟩⟩
  exact ⟨⟨τ, fun {v w} ↦ hadj v v.property w w.property⟩, fun _ ↦ rfl⟩

end SimpleGraph

