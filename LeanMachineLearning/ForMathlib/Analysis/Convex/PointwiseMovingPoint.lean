/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.PointwiseUniform
public import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.UniformSpace.UniformApproximation
import TauCeti.Analysis.Convex.Function.Topology

/-!
# Pointwise limits of convex functions at moving points

If convex functions `F i` on an open interval converge pointwise to `f`, then the convergence is
locally uniform and `f` is continuous. So `F i (u i)` converges to `f x` when `u i` converges to
`x`.

## Main results

* `ConvexOn.tendsto_comp`: `F i (u i) → f x` for convex functions `F i` and points `u i → x`.
-/

public section

open Filter Set Topology

/-- **Pointwise limits of convex functions at moving points.** Let the functions `F i` be convex on
an open set `D ⊆ ℝ`, and let `F i x → f x` for every `x` in `D`. If `u i → x` for a point `x` of
`D`, then `F i (u i) → f x`. The continuity of `f` is not an assumption: a pointwise limit of convex
functions on an open set is convex, hence continuous. -/
theorem ConvexOn.tendsto_comp {ι : Type*} {l : Filter ι} {F : ι → ℝ → ℝ} {f : ℝ → ℝ} {D : Set ℝ}
    (hD : IsOpen D) (hF : ∀ᶠ i in l, ConvexOn ℝ D (F i))
    (h : ∀ x ∈ D, Tendsto (fun i => F i x) l (𝓝 (f x))) {u : ι → ℝ} {x : ℝ} (hx : x ∈ D)
    (hu : Tendsto u l (𝓝 x)) : Tendsto (fun i => F i (u i)) l (𝓝 (f x)) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hf : ContinuousOn f D := (TauCeti.convexOn_of_tendsto hF.frequently h).continuousOn hD
  obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hD.mem_nhds hx)
  rw [Real.closedBall_eq_Icc] at hsub
  have hxI : Icc (x - δ) (x + δ) ∈ 𝓝 x := Icc_mem_nhds (sub_lt_self x hδ) (lt_add_of_pos_right x hδ)
  exact (ConvexOn.tendstoUniformlyOn_Icc (hF.mono fun i hi => hi.subset hsub (convex_Icc _ _))
    (hf.mono hsub) fun y hy => h y (hsub hy)).tendstoLocallyUniformlyOn.tendsto_comp
    (hf.mono hsub x (mem_of_mem_nhds hxI)) (mem_of_mem_nhds hxI)
    (by rwa [nhdsWithin_eq_nhds.2 hxI])
