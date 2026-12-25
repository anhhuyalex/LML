/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Right-hand limits from linear bounds and derivative of a fixed-point branch

Model-free analysis helpers for parameter-dependent fixed-point equations:

* `tendsto_nhdsGE_zero_of_le`: squeeze `0 ≤ f ≤ g → 0` into `𝓝[≥] 0`.
* `tendsto_nhdsGE_of_le_mul`: if `0 ≤ f a ≤ C * a` for `a ∈ [0, δ)` (`δ > 0`), then `f` tends to
  `0` within `[0, ∞)` as `a → 0⁺`.
* `hasDerivAt_of_fixedPoint_of_continuousAt`: a continuous fixed-point branch
  `x b = G (b * R (x b))` is differentiable when `1 - a * G' * R' ≠ 0`.
-/

@[expose] public section

open Filter Set
open scoped Topology

/-- **Squeeze into `[0, ∞)`:** if `0 ≤ f ≤ g` eventually along `l` and `g → 0`, then `f` tends
to `0` within `[0, ∞)`. Valid in any linearly ordered space with the order topology. -/
theorem tendsto_nhdsGE_zero_of_le {α R : Type*} [TopologicalSpace R] [LinearOrder R]
    [OrderTopology R] [Zero R] {l : Filter α} {f g : α → R}
    (h0 : ∀ᶠ x in l, 0 ≤ f x) (hle : ∀ᶠ x in l, f x ≤ g x) (hg : Tendsto g l (𝓝 0)) :
    Tendsto f l (𝓝[≥] 0) :=
  tendsto_nhdsWithin_iff.2
    ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg h0 hle, h0⟩

/-- **Right-hand limit at `0` within `[0, ∞)` from a linear upper bound:** if `0 ≤ f a` and
`f a ≤ C * a` on `[0, δ)` (`δ > 0`), then `f` tends to `0` in `𝓝[≥] 0` as `a → 0⁺`. -/
theorem tendsto_nhdsGE_of_le_mul {f : ℝ → ℝ} {C δ : ℝ} (hδ : 0 < δ)
    (h : ∀ a ∈ Ico 0 δ, 0 ≤ f a ∧ f a ≤ C * a) :
    Tendsto f (𝓝[≥] 0) (𝓝[≥] 0) := by
  have hc : Continuous fun a : ℝ => max C 0 * a := continuous_const.mul continuous_id
  have h0 : Tendsto (fun a : ℝ => max C 0 * a) (𝓝[≥] 0) (𝓝 0) := by
    have h1 := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ici 0))
    simpa only [mul_zero] using h1
  refine tendsto_nhdsGE_zero_of_le ?_ ?_ h0
  · filter_upwards [Ico_mem_nhdsGE hδ] with a ha
    exact (h a ha).1
  · filter_upwards [Ico_mem_nhdsGE hδ] with a ha
    exact (h a ha).2.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) ha.1)

/-- **Differentiability of a continuous fixed-point branch:** if `x b = G (b * R (x b))` for `b`
near `a`, `x` is continuous at `a`, `G` has derivative `G'` at `a * R (x a)`, `R` has derivative
`R'` at `x a`, and `1 - a * G' * R' ≠ 0`, then `x` is differentiable at `a` with derivative
`(G' * R (x a)) / (1 - a * G' * R')`. The difference quotient of `x` is expressed by those of `G`
and `R`, and these converge because `x` is continuous. -/
theorem hasDerivAt_of_fixedPoint_of_continuousAt {G R x : ℝ → ℝ} {a G' R' : ℝ}
    (hx_fix : ∀ᶠ b in 𝓝 a, x b = G (b * R (x b))) (hx : ContinuousAt x a)
    (hG : HasDerivAt G G' (a * R (x a))) (hR : HasDerivAt R R' (x a))
    (hden : 1 - a * G' * R' ≠ 0) :
    HasDerivAt x ((G' * R (x a)) / (1 - a * G' * R')) a := by
  have hRx : ContinuousAt (fun b => R (x b)) a := hR.continuousAt.comp hx
  have hu : ContinuousAt (fun b => b * R (x b)) a := continuousAt_id.mul hRx
  -- the difference quotients of `G` and `R` along the branch
  let p (b : ℝ) := dslope G (a * R (x a)) (b * R (x b))
  let q (b : ℝ) := dslope R (x a) (x b)
  have hp : Tendsto p (𝓝 a) (𝓝 G') := by
    have h := (continuousAt_dslope_same.2 hG.differentiableAt).tendsto
    rw [dslope_same, hG.deriv] at h
    exact h.comp hu.tendsto
  have hq : Tendsto q (𝓝 a) (𝓝 R') := by
    have h := (continuousAt_dslope_same.2 hR.differentiableAt).tendsto
    rw [dslope_same, hR.deriv] at h
    exact h.comp hx.tendsto
  have hd : Tendsto (fun b => 1 - b * p b * q b) (𝓝 a) (𝓝 (1 - a * G' * R')) :=
    tendsto_const_nhds.sub ((tendsto_id.mul hp).mul hq)
  refine hasDerivAt_iff_tendsto_slope.2 (((((hp.mul (tendsto_const_nhds (x := R (x a)))).div hd hden
    ).mono_left nhdsWithin_le_nhds)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hx_fix,
    nhdsWithin_le_nhds (hd.eventually_ne hden)] with b hb hxb hdb
  have h1 : (b * R (x b) - a * R (x a)) * p b = x b - x a := by
    have h := sub_smul_dslope G (a * R (x a)) (b * R (x b))
    rwa [← hxb, ← hx_fix.self_of_nhds, smul_eq_mul] at h
  have h2 : (x b - x a) * q b = R (x b) - R (x a) := by
    simpa only [smul_eq_mul] using sub_smul_dslope R (x a) (x b)
  rw [slope_def_field, Pi.div_apply, div_eq_div_iff hdb (sub_ne_zero.2 hb)]
  linear_combination h1 + b * p b * h2
