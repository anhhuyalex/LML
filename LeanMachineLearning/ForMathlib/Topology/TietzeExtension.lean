/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Complex.Tietze

/-!
# Tietze extension of a function that is bounded and continuous on a closed set

Mathlib states the extension theorem for functions defined on the subtype of a closed set. The
version here is for a function on the whole space that is continuous only on the set.

## Main declarations

* `ContinuousOn.exists_boundedContinuousFunction_eqOn`, and for a compact set, where the bound is
  automatic, `IsCompact.exists_boundedContinuousFunction_eqOn`.
* `exists_continuousMap_forall_eq_of_dist_le`: a function that is uniformly approximated by
  continuous functions has a continuous extension.
-/

@[expose] public section

open Set Filter Topology
open scoped BoundedContinuousFunction

universe u v

/-- A function with values in a finite-dimensional space that is bounded and continuous on a closed
set agrees on this set with a bounded continuous function (Tietze). -/
theorem ContinuousOn.exists_boundedContinuousFunction_eqOn {X E : Type*} [TopologicalSpace X]
    [NormalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {s : Set X}
    (hs : IsClosed s) {f : X → E} (hf : ContinuousOn f s) {M : ℝ} (hM : ∀ x ∈ s, ‖f x‖ ≤ M) :
    ∃ g : X →ᵇ E, EqOn g f s := by
  obtain ⟨g, -, hg⟩ := BoundedContinuousFunction.exists_norm_eq_domRestrict_eq hs ℝ
    (BoundedContinuousFunction.ofNormedAddCommGroup (s.domRestrict f) hf.domRestrict M
      fun x => hM x x.property)
  exact ⟨g, fun x hx => congrFun (congrArg DFunLike.coe hg) ⟨x, hx⟩⟩

/-- A function with values in a finite-dimensional space that is continuous on a compact set agrees
on this set with a bounded continuous function. -/
theorem IsCompact.exists_boundedContinuousFunction_eqOn {X E : Type*} [TopologicalSpace X]
    [T4Space X] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {s : Set X}
    (hs : IsCompact s) {f : X → E} (hf : ContinuousOn f s) : ∃ g : X →ᵇ E, EqOn g f s :=
  let ⟨_, hC⟩ := hs.exists_bound_of_continuousOn hf
  hf.exists_boundedContinuousFunction_eqOn hs.isClosed hC

/-- **A function that is uniformly approximated by continuous functions has a continuous
extension.** Let `F i` be continuous functions on a normal space `X`, with values in a complete
metric space `Y` for which the theorem of Tietze holds, and let `ε i → 0` along a filter. There is
one continuous function `g` with the following property: if `dist y (F i x) ≤ ε i` for all `i`, then
`g x = y`. So `g` extends every function, defined on any subset, that is within `ε i` of `F i` for
all `i`. The function `g` is the limit of `F i` on the closed set of the points where the family
satisfies the Cauchy condition with these errors, extended by the theorem of Tietze. -/
theorem exists_continuousMap_forall_eq_of_dist_le {X : Type u} {Y : Type v} {ι : Type*}
    [TopologicalSpace X] [NormalSpace X] [MetricSpace Y] [CompleteSpace Y]
    [TietzeExtension.{u, v} Y] {l : Filter ι} [l.NeBot]
    (F : ι → C(X, Y)) {ε : ι → ℝ} (hε : Tendsto ε l (𝓝 0)) :
    ∃ g : C(X, Y), ∀ x y, (∀ i, dist y (F i x) ≤ ε i) → g x = y := by
  let s : Set X := {x | ∀ i j, dist (F i x) (F j x) ≤ ε i + ε j}
  have hs : IsClosed s := by
    simp only [s, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le (by fun_prop) (by fun_prop)
  have hC : UniformCauchySeqOn (fun i (x : s) => F i x) l univ := fun u hu => by
    obtain ⟨δ, hδ, hu⟩ := Metric.mem_uniformity_dist.1 hu
    have h := hε.eventually_lt_const (half_pos hδ)
    filter_upwards [h.prod_mk h] with i hi x _
    exact hu ((x.property i.1 i.2).trans_lt (by linarith [hi.1, hi.2]))
  choose f hf using fun x : s => cauchy_map_iff_exists_tendsto.1 (hC.cauchy_map (mem_univ x))
  have hcont : Continuous f := continuousOn_univ.1 <|
    (hC.tendstoUniformlyOn_of_tendsto fun x _ => hf x).continuousOn
      (.of_forall fun i => by fun_prop)
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hs ⟨f, hcont⟩
  refine ⟨g, fun x y hy => ?_⟩
  have hx : x ∈ s := fun i j => (dist_triangle_left _ _ y).trans (add_le_add (hy i) (hy j))
  have h : Tendsto (fun i => F i x) l (𝓝 y) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun i => (dist_comm _ _).trans_le (hy i)) hε)
  exact (DFunLike.congr_fun hg ⟨x, hx⟩).trans (tendsto_nhds_unique (hf ⟨x, hx⟩) h)
