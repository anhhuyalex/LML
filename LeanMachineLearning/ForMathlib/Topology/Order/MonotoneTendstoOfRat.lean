/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.Algebra.Order.Archimedean
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Monotone functions converging on the rationals

A sequence (or filter-indexed family) of monotone functions `u N : ℝ → ℝ` that converges on the
rationals to a function `F` converges at every point `x` where `F` is continuous, and even along a
moving argument `m N → x`: `u N (m N) → F x`.  This is the one-dimensional squeeze behind the state
evolution of mean-field dynamics, where `u N` is an empirical mean of monotone functions and the
pointwise limit on the rationals is the law of large numbers.

* `tendsto_apply_of_monotone_of_tendsto_dense`: the statement for a dense subset of a linear order.
* `tendsto_apply_of_monotone_of_tendsto_rat`: the case of the rational numbers.
-/

@[expose] public section

open Filter
open scoped Topology

/-- **Monotone functions converging on a dense set converge along a moving point at a point of
continuity of the limit.** If every `u i` is monotone, `u i q → F q` for every `q` in a dense set,
`m i → x` and `F` is continuous at `x`, then `u i (m i) → F x`. -/
theorem tendsto_apply_of_monotone_of_tendsto_dense {ι α β : Type*} [LinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α]
    [LinearOrder β] [TopologicalSpace β] [OrderTopology β] {l : Filter ι} {u : ι → α → β}
    {F : α → β} {x : α} {m : ι → α} {s : Set α} (hs : Dense s) (hu : ∀ i, Monotone (u i))
    (hq : ∀ q ∈ s, Tendsto (fun i => u i q) l (𝓝 (F q))) (hm : Tendsto m l (𝓝 x))
    (hF : ContinuousAt F x) : Tendsto (fun i => u i (m i)) l (𝓝 (F x)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨y, hy, hball⟩ := exists_Ioc_subset_of_mem_nhds (hF.eventually (lt_mem_nhds ha))
      (exists_lt x)
    obtain ⟨q, hqs, hq1, hq2⟩ := hs.exists_between hy
    filter_upwards [(hq q hqs).eventually (lt_mem_nhds (hball ⟨hq1, hq2.le⟩)),
      hm.eventually (lt_mem_nhds hq2)] with i h1 h2
    exact h1.trans_le (hu i h2.le)
  · obtain ⟨y, hy, hball⟩ := exists_Ico_subset_of_mem_nhds (hF.eventually (gt_mem_nhds hb))
      (exists_gt x)
    obtain ⟨q, hqs, hq1, hq2⟩ := hs.exists_between hy
    filter_upwards [(hq q hqs).eventually (gt_mem_nhds (hball ⟨hq1.le, hq2⟩)),
      hm.eventually (gt_mem_nhds hq1)] with i h1 h2
    exact (hu i h2.le).trans_lt h1

/-- The case of the rational numbers in `tendsto_apply_of_monotone_of_tendsto_dense`. -/
theorem tendsto_apply_of_monotone_of_tendsto_rat {ι : Type*} {l : Filter ι} {u : ι → ℝ → ℝ}
    {F : ℝ → ℝ} {x : ℝ} {m : ι → ℝ} (hu : ∀ i, Monotone (u i))
    (hq : ∀ q : ℚ, Tendsto (fun i => u i q) l (𝓝 (F q))) (hm : Tendsto m l (𝓝 x))
    (hF : ContinuousAt F x) : Tendsto (fun i => u i (m i)) l (𝓝 (F x)) :=
  tendsto_apply_of_monotone_of_tendsto_dense Rat.denseRange_cast hu
    (Set.forall_mem_range.2 hq) hm hF
