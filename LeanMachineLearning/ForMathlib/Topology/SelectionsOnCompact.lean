/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.Sequences

/-!
# From convergent selections to all points of a sequence of sets

Let `V n` be subsets of a sequentially compact set `K`, and let every point of `K` be the limit of a
sequence `x n ∈ V n`. If a property `P n (x n)` holds eventually for every convergent sequence
`x n ∈ V n`, then eventually it holds for all points of `V n`. This gives uniform statements from
statements about single sequences.

## Main results

* `Filter.Tendsto.exists_tendsto_extend_of_strictMono`: a sequence that converges along a
  subsequence of indices can be extended by a given convergent sequence.
* `IsSeqCompact.eventually_forall_mem_of_forall_tendsto`: the uniform statement.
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

/-- **Uniform statements from convergent selections.** Let `V n` be subsets of a sequentially
compact set `K`, such that every point of `K` is the limit of a sequence `x n` with `x n ∈ V n`
eventually. If `P n (x n)` holds eventually for every such sequence with a limit in `K`, then
eventually `P n x` holds for all `x ∈ V n`. -/
theorem IsSeqCompact.eventually_forall_mem_of_forall_tendsto {K : Set X} (hK : IsSeqCompact K)
    {V : ℕ → Set X} (hV : ∀ n, V n ⊆ K) {P : ℕ → X → Prop}
    (hdense : ∀ a ∈ K, ∃ s : ℕ → X, (∀ᶠ n in atTop, s n ∈ V n) ∧ Tendsto s atTop (𝓝 a))
    (h : ∀ a ∈ K, ∀ s : ℕ → X, (∀ᶠ n in atTop, s n ∈ V n) → Tendsto s atTop (𝓝 a) →
      ∀ᶠ n in atTop, P n (s n)) :
    ∀ᶠ n in atTop, ∀ x ∈ V n, P n x := by
  by_contra hnot
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hnot)
  push Not at hbad
  choose y hyV hyP using hbad
  obtain ⟨a, ha, ψ, hψ, hlim⟩ := hK fun k => hV _ (hyV k)
  obtain ⟨s, hsV, hs⟩ := hdense a ha
  obtain ⟨x, hx1, hx2, hx⟩ := hlim.exists_tendsto_extend_of_strictMono (hφ.comp hψ) hs
  have hxV : ∀ᶠ n in atTop, x n ∈ V n := by
    filter_upwards [hsV] with n hn
    by_cases hr : n ∈ Set.range (φ ∘ ψ)
    · obtain ⟨k, rfl⟩ := hr
      rw [hx1]
      exact hyV (ψ k)
    · rw [hx2 n hr]
      exact hn
  obtain ⟨k, hk⟩ := ((hφ.comp hψ).tendsto_atTop.eventually (h a ha x hxV hx)).exists
  rw [hx1] at hk
  exact hyP (ψ k) hk
