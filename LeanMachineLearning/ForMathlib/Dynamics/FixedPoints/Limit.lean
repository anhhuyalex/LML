/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Topology.Compactness.Compact

/-!
# Limits of fixed points of perturbed maps

If the maps `T b` converge uniformly on a compact set `K` to a continuous map `T₀` along a filter,
every limit point of fixed points `u b ∈ K` of `T b` is a fixed point of `T₀`.  If `v` is the
greatest fixed point of `T₀` in `K` and `u b ≥ v`, the fixed points `u b` converge to `v`.

## Main results

* `IsFixedPt.of_mapClusterPt_of_tendstoUniformlyOn`: the limit points are fixed points of `T₀`;
* `tendsto_of_isGreatest_isFixedPt`: the fixed points above the greatest fixed point converge to it.
-/

@[expose] public section

open Filter Set Function
open scoped Topology

variable {X Y : Type*} [MetricSpace X] {l : Filter Y} {K : Set X} {T : Y → X → X}
  {T₀ : X → X} {u : Y → X}

/-- **A limit point of fixed points of uniformly converging maps is a fixed point of the limit.**
If `T b → T₀` uniformly on a compact `K`, `T₀` is continuous, `u b ∈ K` is a fixed point of
`T b` along `l`, and `x` is a cluster point of `u` along `l`, then `T₀ x = x`. -/
theorem IsFixedPt.of_mapClusterPt_of_tendstoUniformlyOn (hT₀ : Continuous T₀)
    (hT : TendstoUniformlyOn T T₀ l K) (hu : ∀ᶠ b in l, u b ∈ K ∧ T b (u b) = u b) {x : X}
    (hx : MapClusterPt x l u) : IsFixedPt T₀ x := by
  have hlim : Tendsto (fun b => dist (u b) (T₀ (u b))) l (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hT ε hε, hu] with b hb hub
    have h : dist (u b) (T₀ (u b)) = dist (T₀ (u b)) (T b (u b)) := by rw [hub.2, dist_comm]
    rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, h]
    exact hb _ hub.1
  have hcont : Continuous fun z => dist z (T₀ z) := continuous_id.dist hT₀
  have hclu : ClusterPt (dist x (T₀ x)) (map (fun b => dist (u b) (T₀ (u b))) l) :=
    hx.continuousAt_comp hcont.continuousAt
  exact (dist_eq_zero.1 (eq_of_nhds_neBot (hclu.mono hlim))).symm

/-- **Fixed points above the greatest fixed point of the limit map converge to it.**  Let
`T b → T₀` uniformly on a compact `K`, `T₀` continuous, and let `v` be the greatest fixed point of
`T₀` in `K`.  If `u b ∈ K` is a fixed point of `T b` with `v ≤ u b`, then `u b → v`. -/
theorem tendsto_of_isGreatest_isFixedPt [PartialOrder X] [OrderClosedTopology X] (hK : IsCompact K)
    (hT₀ : Continuous T₀) (hT : TendstoUniformlyOn T T₀ l K)
    (hu : ∀ᶠ b in l, u b ∈ K ∧ T b (u b) = u b) {v : X}
    (hv : IsGreatest {x | x ∈ K ∧ IsFixedPt T₀ x} v) (hvu : ∀ᶠ b in l, v ≤ u b) :
    Tendsto u l (𝓝 v) := by
  refine hK.tendsto_nhds_of_unique_mapClusterPt (hu.mono fun b hb => hb.1) fun x hxK hx => ?_
  have hxv : v ≤ x := isClosed_Ici.mem_of_mapClusterPt hx hvu
  exact le_antisymm (hv.2 ⟨hxK, IsFixedPt.of_mapClusterPt_of_tendstoUniformlyOn hT₀ hT hu hx⟩) hxv
