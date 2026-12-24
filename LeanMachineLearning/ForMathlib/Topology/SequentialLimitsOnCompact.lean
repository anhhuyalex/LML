/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Topology.Sequences

/-!
# Eventual containment from the limits of sequences in a compact set

* `IsCompact.eventually_forall_mem_of_tendsto`: let `P i` be a property of points that depends on an
  index `i`, for example "`x` solves the problem with the parameter `i`". If the points with
  `P i` lie in a compact set, and if all limits of sequences of such points lie in an open set `U`,
  then eventually all points with `P i` lie in `U`.

The typical use is a perturbation argument: `U` says that an approximate solution is close to an
exact one, and it contains the limits because the exact solution is unique.
-/

@[expose] public section

open Filter Topology

/-- **Eventual containment from the limits of sequences.** Let `K` be compact in a first countable
space, let `l` be a countably generated filter, and suppose that eventually all points `x` with
`P i x` lie in `K`. If the limit in `K` of every sequence `x n` with `P (i n) (x n)`, where `i n`
tends to `l`, lies in the open set `U`, then eventually all points `x` with `P i x` lie in `U`. -/
theorem IsCompact.eventually_forall_mem_of_tendsto {X ι : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) {l : Filter ι}
    [l.IsCountablyGenerated] {P : ι → X → Prop} (hP : ∀ᶠ i in l, ∀ x, P i x → x ∈ K)
    (h : ∀ (i : ℕ → ι) (x : ℕ → X), ∀ a ∈ K, Tendsto i atTop l → (∀ n, P (i n) (x n)) →
      Tendsto x atTop (𝓝 a) → a ∈ U) :
    ∀ᶠ i in l, ∀ x, P i x → x ∈ U := by
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨i, hi, hx⟩ := exists_seq_forall_of_frequently (hcon.and_eventually hP)
  have hx' (n : ℕ) : ∃ x, P (i n) x ∧ x ∉ U ∧ x ∈ K := by
    obtain ⟨h1, h2⟩ := hx n
    push Not at h1
    obtain ⟨x, h3, h4⟩ := h1
    exact ⟨x, h3, h4, h2 x h3⟩
  choose x hPx hxU hxK using hx'
  obtain ⟨a, ha, φ, hφ, hlim⟩ := hK.tendsto_subseq hxK
  have haU := h (i ∘ φ) (x ∘ φ) a ha (hi.comp hφ.tendsto_atTop) (fun n => hPx (φ n)) hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (hU.mem_nhds haU)).exists
  exact hxU (φ n) hn
