/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Image

/-!
# The graph induced on the image of a finite set

Mathlib's `SimpleGraph.Iso.induce` transports induced graphs along an isomorphism of the whole
graphs. Here the map only needs to be injective on the set and to preserve and reflect adjacency
there.

`SimpleGraph.reachable_map_iff` describes reachability in the image of a graph under an embedding.
-/

public section

open Finset

namespace SimpleGraph

/-- A vertex reachable from a vertex of `H` in the graph mapped along an embedding is the image of
a vertex reachable in `H`. -/
theorem reachable_map_iff {V W : Type*} (H : SimpleGraph V) (f : V ↪ W) (u : V) (w : W) :
    (H.map f).Reachable (f u) w ↔ ∃ v, f v = w ∧ H.Reachable u v := by
  refine ⟨fun h ↦ ?_, fun ⟨v, hv, hr⟩ ↦ hv ▸ hr.map (Embedding.map f H).toHom⟩
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨u, rfl, .rfl⟩
  | tail _ hadj ih =>
    obtain ⟨v, rfl, hr⟩ := ih
    rw [map_adj] at hadj
    obtain ⟨a, b, hab, ha, rfl⟩ := hadj
    exact ⟨b, rfl, hr.trans (f.injective ha ▸ hab.reachable)⟩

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

