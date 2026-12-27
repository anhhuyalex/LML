/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Sequences

/-!
# From convergent selections to all points of a sequence of sets

Let every point of a compact set `K` be the limit of a sequence `x n ∈ W n`. If a property
`P n (x n)` holds eventually for every such sequence, then eventually it holds for all points of
`W n` that are close to `K`. This gives uniform statements from statements about single sequences.

## Main results

* `Filter.Tendsto.exists_tendsto_extend_of_strictMono`: a sequence that converges along a
  subsequence of indices can be extended by a given convergent sequence.
* `IsCompact.eventually_forall_mem_of_forall_tendsto`: the uniform statement.
-/

public section

open Filter Topology Set

variable {X : Type*} [TopologicalSpace X]

/-- If `y k` converges to `a` and `s n` converges to `a`, then the sequence with the value `y k` at
the place `φ k`, and the value `s n` at all other places `n`, converges to `a`. -/
theorem Filter.Tendsto.exists_tendsto_extend_of_strictMono {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {y s : ℕ → X} {a : X} (hy : Tendsto y atTop (𝓝 a)) (hs : Tendsto s atTop (𝓝 a)) :
    ∃ x : ℕ → X, (∀ k, x (φ k) = y k) ∧ (∀ n, n ∉ range φ → x n = s n) ∧
      Tendsto x atTop (𝓝 a) := by
  refine ⟨Function.extend φ y s, fun k => hφ.injective.extend_apply _ _ k,
    fun n hn => Function.extend_apply' _ _ _ hn, fun U hU => mem_map.2 ?_⟩
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hy.eventually_mem hU)
  filter_upwards [hs.eventually_mem hU, eventually_ge_atTop (φ k₀)] with n hn hkn
  by_cases h : n ∈ range φ
  · obtain ⟨k, rfl⟩ := h
    rw [mem_preimage, hφ.injective.extend_apply]
    exact hk₀ k (hφ.le_iff_le.1 hkn)
  · rw [mem_preimage, Function.extend_apply' _ _ _ h]
    exact hn

/-- **Uniform statements from convergent selections.** Let `K` be a compact set such that every
point of `K` is the limit of a sequence `x n` with `x n ∈ W n` eventually. Suppose that `P n (x n)`
holds eventually for every such sequence with a limit in `K`. If the sets `V n` are eventually in
every neighbourhood of `K`, then eventually `P n x` holds for all `x ∈ V n ∩ W n`. -/
theorem IsCompact.eventually_forall_mem_of_forall_tendsto [FirstCountableTopology X] {K : Set X}
    (hK : IsCompact K) {V W : ℕ → Set X} (hV : Tendsto V atTop (𝓝ˢ K).smallSets)
    {P : ℕ → X → Prop}
    (hdense : ∀ a ∈ K, ∃ s : ℕ → X, (∀ᶠ n in atTop, s n ∈ W n) ∧ Tendsto s atTop (𝓝 a))
    (h : ∀ a ∈ K, ∀ s : ℕ → X, (∀ᶠ n in atTop, s n ∈ W n) → Tendsto s atTop (𝓝 a) →
      ∀ᶠ n in atTop, P n (s n)) :
    ∀ᶠ n in atTop, ∀ x ∈ V n, x ∈ W n → P n x := by
  have key : {p : ℕ × X | p.2 ∈ W p.1 → P p.1 p.2} ∈ atTop ×ˢ 𝓝ˢ K := by
    refine hK.mem_prod_nhdsSet_of_forall fun a ha => ?_
    by_contra hnot
    obtain ⟨y, hy, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 hnot)
    simp only [Classical.not_imp] at hbad
    obtain ⟨φ, hφ, hφ'⟩ := strictMono_subseq_of_tendsto_atTop (tendsto_fst.comp hy)
    obtain ⟨s, hsW, hs⟩ := hdense a ha
    obtain ⟨x, hx1, hx2, hx⟩ := ((tendsto_snd.comp hy).comp
      hφ.tendsto_atTop).exists_tendsto_extend_of_strictMono hφ' hs
    have hxW : ∀ᶠ n in atTop, x n ∈ W n := by
      filter_upwards [hsW] with n hn
      by_cases hr : n ∈ range ((Prod.fst ∘ y) ∘ φ)
      · obtain ⟨k, rfl⟩ := hr
        rw [hx1]
        exact (hbad (φ k)).1
      · rwa [hx2 n hr]
    obtain ⟨k, hk⟩ := (hφ'.tendsto_atTop.eventually (h a ha x hxW hx)).exists
    rw [hx1] at hk
    exact (hbad (φ k)).2 hk
  obtain ⟨t, ht, U, hU, htU⟩ := mem_prod_iff.1 key
  filter_upwards [ht, tendsto_smallSets_iff.1 hV U hU] with n hn hVn x hx
  exact htU (mk_mem_prod hn (hVn hx))
