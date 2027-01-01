/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# One bound on a compact set from bounds near each point

`IsCompact.exists_forall_mem_of_eventually_of_monotone`: if a property with a parameter becomes
weaker when the parameter increases, and it holds near each point of a compact set for some
parameter, then it holds on the whole set for one parameter. For `p a x = (‖f x‖ ≤ a)` this is the
statement that a locally bounded function is bounded on compact sets
(`Bornology.isBounded_image_of_isLocallyBounded_of_isCompact`). The parameter can also be a constant
in a bound for a whole family of functions.

`IsCompact.exists_pos_forall_lt_imp_norm_lt`: a continuous function that vanishes on the zeros of
another one is uniformly small near these zeros.
-/

@[expose] public section

open Filter Set Topology

/-- **Local bounds with a constant are uniform on compact sets.** Let `p a x` be a property that
becomes weaker when the parameter `a` of a directed order increases, for example `f x ≤ a`. If every
point of a compact set `K` has a neighbourhood in `K` on which `p a` holds for some `a`, then one
parameter `a` works for all points of `K`. -/
theorem IsCompact.exists_forall_mem_of_eventually_of_monotone {X α : Type*} [TopologicalSpace X]
    [Preorder α] [IsDirectedOrder α] [Nonempty α] {K : Set X} (hK : IsCompact K) {p : α → X → Prop}
    (hp : ∀ x ∈ K, Monotone fun a => p a x) (h : ∀ x ∈ K, ∃ a, ∀ᶠ y in 𝓝[K] x, p a y) :
    ∃ a, ∀ x ∈ K, p a x := by
  suffices H : ∃ a, ∀ x ∈ K, x ∈ K → p a x from H.imp fun a ha x hx => ha x hx hx
  refine hK.induction_on (p := fun S => ∃ a, ∀ x ∈ S, x ∈ K → p a x)
    ⟨Classical.arbitrary α, by simp⟩ (fun S T hST ⟨a, ha⟩ => ⟨a, fun x hx => ha x (hST hx)⟩)
    (fun S T ⟨a, ha⟩ ⟨b, hb⟩ => ?_) fun x hx => ?_
  · obtain ⟨c, hac, hbc⟩ := exists_ge_ge a b
    exact ⟨c, fun x hx hxK => hx.elim (fun hx => hp x hxK hac (ha x hx hxK))
      fun hx => hp x hxK hbc (hb x hx hxK)⟩
  · obtain ⟨a, ha⟩ := h x hx
    exact ⟨_, ha, a, fun y hy _ => hy⟩

/-- **A function is uniformly small near the zeros of another one.** Let `f` and `g` be continuous
on a compact set `K`, and let `f` vanish where `g ≤ 0`. Then for every `ε > 0` there is a `δ > 0`
with `‖f x‖ < ε` for all `x ∈ K` with `g x < δ`. -/
theorem IsCompact.exists_pos_forall_lt_imp_norm_lt {X E : Type*} [TopologicalSpace X]
    [SeminormedAddCommGroup E] {K : Set X} (hK : IsCompact K) {g : X → ℝ} {f : X → E}
    (hg : ContinuousOn g K) (hf : ContinuousOn f K) (h0 : ∀ x ∈ K, g x ≤ 0 → ‖f x‖ = 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ x ∈ K, g x < δ → ‖f x‖ < ε := by
  obtain ⟨C, hC, hKC⟩ := continuousOn_iff_isClosed.1 hf.norm (Ici ε) isClosed_Ici
  have hc : IsCompact (K ∩ C) := hK.inter_right hC
  have hmem {x : X} (hx : x ∈ K) : x ∈ C ↔ ε ≤ ‖f x‖ := by
    have := Set.ext_iff.1 hKC x
    simpa [hx] using this.symm
  obtain ⟨δ, hδ, h⟩ := hc.exists_forall_le' (hg.mono inter_subset_left) (a := 0)
    fun x hx => lt_of_not_ge fun h => (h0 x hx.1 h).not_gt (hε.trans_le ((hmem hx.1).1 hx.2))
  exact ⟨δ, hδ, fun x hx hxδ => lt_of_not_ge fun h' =>
    (h x ⟨hx, (hmem hx).2 h'⟩).not_gt hxδ⟩
