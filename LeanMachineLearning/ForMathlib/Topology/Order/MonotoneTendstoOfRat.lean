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

* `tendsto_apply_of_monotone_of_tendsto_rat`: the statement.
-/

@[expose] public section

open Filter
open scoped Topology

/-- **Monotone functions converging on the rationals converge along a moving point at a point of
continuity of the limit.** If every `u i` is monotone, `u i q → F q` for every rational `q`,
`m i → x` and `F` is continuous at `x`, then `u i (m i) → F x`. -/
theorem tendsto_apply_of_monotone_of_tendsto_rat {ι : Type*} {l : Filter ι} {u : ι → ℝ → ℝ}
    {F : ℝ → ℝ} {x : ℝ} {m : ι → ℝ} (hu : ∀ i, Monotone (u i))
    (hq : ∀ q : ℚ, Tendsto (fun i => u i q) l (𝓝 (F q))) (hm : Tendsto m l (𝓝 x))
    (hF : ContinuousAt F x) : Tendsto (fun i => u i (m i)) l (𝓝 (F x)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hF.eventually (lt_mem_nhds ha))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x - δ < x by linarith)
    have hFq : a < F q := hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    filter_upwards [(hq q).eventually (lt_mem_nhds hFq), hm.eventually (lt_mem_nhds hq2)] with
      i h1 h2
    exact h1.trans_le (hu i h2.le)
  · obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hF.eventually (gt_mem_nhds hb))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + δ by linarith)
    have hFq : F q < b := hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    filter_upwards [(hq q).eventually (gt_mem_nhds hFq), hm.eventually (gt_mem_nhds hq1)] with
      i h1 h2
    exact (hu i h2.le).trans_lt h1
