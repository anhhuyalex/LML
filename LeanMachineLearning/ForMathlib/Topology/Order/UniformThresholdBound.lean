/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Two eventual bounds with a parameter that is chosen or uniform

Asymptotic upper bounds often contain a parameter. This file has two elementary facts about them:
a bound for every fixed value of the parameter is uniform on bounded intervals, and an error of the
form `x / t + c t / 2` can be made small by the choice of `t`.

## Main results

* `Filter.eventually_forall_mem_Icc_le_add`: let `P i S` be a condition that becomes weaker when `S`
  increases, and suppose that for every `S` and `η > 0` eventually `P i S` implies `x i ≤ S + η`.
  Then one can take the same index for all `S` in a bounded interval.
* `Filter.Tendsto.exists_eventually_div_add_mul_div_lt`: if `x i → 0` and `c i → c₀`, then
  `x i / t + c i * t / 2 < η` eventually, for some `t ∈ (0, 1]`.
-/

public section

open Set Topology

namespace Filter

variable {ι : Type*} {l : Filter ι}

/-- **An eventual bound by a threshold is uniform on bounded intervals.** Let `P i S` be a condition
that becomes weaker when `S` increases (`hP`). For every `S` and `η > 0` suppose that eventually
`P i S` implies `x i ≤ S + η` (`h`). Then eventually this implication holds for all `S` in
`[a, b]` at once. -/
theorem eventually_forall_mem_Icc_le_add {P : ι → ℝ → Prop}
    (hP : ∀ i S S', S ≤ S' → P i S → P i S') {x : ι → ℝ}
    (h : ∀ S, ∀ η > 0, ∀ᶠ i in l, P i S → x i ≤ S + η) (a b : ℝ) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ i in l, ∀ S ∈ Icc a b, P i S → x i ≤ S + η := by
  refine isCompact_Icc.induction_on (p := fun t => ∀ᶠ i in l, ∀ S ∈ t, P i S → x i ≤ S + η)
    (by simp) (fun s t hst ht => ht.mono fun i hi S hS => hi S (hst hS))
    (fun s t hs ht => by
      filter_upwards [hs, ht] with i h1 h2 S hS using hS.elim (h1 S) (h2 S)) fun S₀ _ => ?_
  refine ⟨Ioo (S₀ - η / 4) (S₀ + η / 4), mem_nhdsWithin_of_mem_nhds
    (Ioo_mem_nhds (by linarith) (by linarith)), ?_⟩
  filter_upwards [h (S₀ + η / 4) (η / 4) (by positivity)] with i hi S hS hPS
  linarith [hi (hP i S _ hS.2.le hPS), hS.1]

/-- **The choice of a small parameter.** If `x i → 0` and `c i → c₀`, then for every `η > 0` there
is a number `t ∈ (0, 1]` such that `x i / t + c i * t / 2 < η` eventually. -/
theorem Tendsto.exists_eventually_div_add_mul_div_lt {x c : ι → ℝ} {c₀ η : ℝ}
    (hx : Tendsto x l (𝓝 0)) (hc : Tendsto c l (𝓝 c₀)) (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ᶠ i in l, x i / t + c i * t / 2 < η := by
  have h : Tendsto (fun t : ℝ => c₀ * t / 2) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => c₀ * t / 2) (𝓝 0) (𝓝 (c₀ * 0 / 2)) :=
      (tendsto_id.const_mul c₀).div_const 2
    simpa using this.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0, ht1⟩ := ((h.eventually (gt_mem_nhds hη)).and
    (Ioc_mem_nhdsGT zero_lt_one)).exists
  refine ⟨t, ht0, ht1, ?_⟩
  have h2 := (hx.div_const t).add ((hc.mul_const t).div_const 2)
  rw [zero_div, zero_add] at h2
  exact h2.eventually (gt_mem_nhds ht)

end Filter
