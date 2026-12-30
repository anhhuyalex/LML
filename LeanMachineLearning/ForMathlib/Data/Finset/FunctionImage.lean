/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.Fintype.EquivFin

/-!
# Finite sets inside the image of a function

The finite sets with at most `k` elements in a nonempty type with `n` elements are all contained in
the image of one of the `n ^ k` functions from a type with `k` elements. This is a convenient
index set for a union bound over small sets.

## Main results

* `Finset.exists_subset_image_univ`
-/

public section

namespace Finset

/-- A finite set with at most as many elements as the finite type `κ` is contained in the image of
a function on `κ`. -/
theorem exists_subset_image_univ {ι κ : Type*} [DecidableEq ι] [Nonempty ι] [Fintype κ]
    (s : Finset ι) (hs : s.card ≤ Fintype.card κ) : ∃ j : κ → ι, s ⊆ univ.image j := by
  obtain ⟨e⟩ : Nonempty (s ↪ κ) := Function.Embedding.nonempty_of_card_le (by simpa using hs)
  refine ⟨Function.extend e Subtype.val fun _ => Classical.arbitrary ι, fun a ha => ?_⟩
  exact mem_image.2 ⟨e ⟨a, ha⟩, mem_univ _, e.injective.extend_apply _ _ ⟨a, ha⟩⟩

end Finset
