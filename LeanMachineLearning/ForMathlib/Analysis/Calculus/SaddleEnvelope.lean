/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Envelope derivatives for saddle points

If `(x a, y a)` is a saddle point of `(x, y) ↦ G a x y` for every parameter `a` near `a₀` (minimum
in `x ∈ S`, maximum in `y ∈ T`), `(x a, y a) → (x a₀, y a₀)` as `a → a₀`, and the family of
parameter derivatives `a ↦ ∂_a G a x y` is continuous at `(a₀, x a₀, y a₀)`, then the saddle-value
curve `a ↦ G a (x a) (y a)` is differentiable at `a₀` with derivative `∂_a G a₀ (x a₀) (y a₀)`.
Neither differentiability of `(x, y)` in `a` nor second derivatives of `G` are needed: the saddle
inequalities sandwich each difference quotient between two difference quotients at fixed `(x, y)`,
which are evaluated by the mean value theorem.

## Main statements

* `hasDerivWithinAt_saddle_envelope`: within any convex set `A` containing `a₀` (covers `[0, ∞)` at
  `0` as well as interior points).
* `hasDerivAt_saddle_envelope`: the two-sided interior specialization.
-/

@[expose] public section

open Filter Set
open scoped Topology

/-- **Saddle-point envelope theorem on a parameter subset:** let `A ⊆ ℝ` with `a₀ ∈ A`. Suppose that
for `a ∈ A` near `a₀`, `(x a, y a) ∈ S × T` is a saddle point of `G a` (minimizer over `S` in `x`,
maximizer over `T` in `y`), `(x, y)` is continuous within `A` at `a₀`, `b ↦ G b u v` has derivative
`G' b u v` for `(b, u, v)` in an ambient neighborhood of `(a₀, x a₀, y a₀)`, and `G'` is continuous
at `(a₀, x a₀, y a₀)`. Then `a ↦ G a (x a) (y a)` has derivative `G' a₀ (x a₀) (y a₀)` within `A`
at `a₀`. -/
theorem hasDerivWithinAt_saddle_envelope {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {G G' : ℝ → X → Y → ℝ} {A : Set ℝ} {S : Set X} {T : Set Y} {x : ℝ → X} {y : ℝ → Y} {a₀ : ℝ}
    {U : Set ℝ} {Ux : Set X} {Uy : Set Y}
    (ha₀ : a₀ ∈ A) (hU : U ∈ 𝓝 a₀) (hUx : Ux ∈ 𝓝 (x a₀)) (hUy : Uy ∈ 𝓝 (y a₀))
    (hmem : ∀ a ∈ A ∩ U, x a ∈ S ∧ y a ∈ T)
    (hmin : ∀ a ∈ A ∩ U, ∀ x' ∈ S, G a (x a) (y a) ≤ G a x' (y a))
    (hmax : ∀ a ∈ A ∩ U, ∀ y' ∈ T, G a (x a) y' ≤ G a (x a) (y a))
    (hx : ContinuousWithinAt x A a₀) (hy : ContinuousWithinAt y A a₀)
    (hd : ∀ b ∈ U, ∀ u ∈ Ux, ∀ v ∈ Uy, HasDerivAt (fun c => G c u v) (G' b u v) b)
    (hcont : ContinuousAt (fun p : ℝ × X × Y => G' p.1 p.2.1 p.2.2) (a₀, x a₀, y a₀)) :
    HasDerivWithinAt (fun a => G a (x a) (y a)) (G' a₀ (x a₀) (y a₀)) A a₀ := by
  set L : ℝ := G' a₀ (x a₀) (y a₀)
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  -- a ball `V` around `a₀` and a neighborhood `pq` of `(x a₀, y a₀)` with good derivatives
  have hev : ∀ᶠ p : ℝ × X × Y in 𝓝 a₀ ×ˢ 𝓝 (x a₀, y a₀),
      (p.1 ∈ U ∧ p.2 ∈ Ux ×ˢ Uy) ∧ ‖G' p.1 p.2.1 p.2.2 - L‖ ≤ ε := by
    rw [← nhds_prod_eq]
    filter_upwards [prod_mem_nhds hU (prod_mem_nhds hUx hUy),
      hcont.eventually (Metric.closedBall_mem_nhds L hε)] with p hp hp'
    exact ⟨hp, by simpa only [dist_eq_norm] using Metric.mem_closedBall.1 hp'⟩
  obtain ⟨pa, hpa, pq, hpq, hgood⟩ := eventually_prod_iff.1 hev
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hpa
  have ha₀V := Metric.mem_ball_self (x := a₀) hδ
  have hmvt (a) (ha : a ∈ Metric.ball a₀ δ) (q : X × Y) (hq : pq q) :
      |G a q.1 q.2 - G a₀ q.1 q.2 - (a - a₀) * L| ≤ ε * |a - a₀| := by
    have h := (convex_ball a₀ δ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun c => G c q.1 q.2 - c * L) (f' := fun c => G' c q.1 q.2 - L) (C := ε)
      (fun c hc => by
        have h1 := (hgood (hball hc) hq).1
        exact ((hd c h1.1 _ h1.2.1 _ h1.2.2).sub (hasDerivAt_mul_const L)).hasDerivWithinAt)
      (fun c hc => (hgood (hball hc) hq).2) ha₀V ha
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
    convert h using 2
    ring
  have hq₀ : ContinuousWithinAt (fun a => (x a, y a₀)) A a₀ := hx.prodMk continuousWithinAt_const
  have hq₁ : ContinuousWithinAt (fun a => (x a₀, y a)) A a₀ := continuousWithinAt_const.prodMk hy
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds a₀ hδ),
    hq₀.eventually hpq, hq₁.eventually hpq] with a haA haV h₀ h₁
  have haAU : a ∈ A ∩ U := ⟨haA, (hgood (hball haV) h₀).1.1⟩
  have ha₀AU : a₀ ∈ A ∩ U := ⟨ha₀, mem_of_mem_nhds hU⟩
  -- the saddle inequalities at `a` and `a₀`
  have h1 := abs_le.1 (hmvt a haV _ h₀)
  have h2 := abs_le.1 (hmvt a haV _ h₁)
  have h3 := hmax a haAU (y a₀) (hmem a₀ ha₀AU).2
  have h4 := hmin a₀ ha₀AU (x a) (hmem a haAU).1
  have h5 := hmin a haAU (x a₀) (hmem a₀ ha₀AU).1
  have h6 := hmax a₀ ha₀AU (y a) (hmem a haAU).2
  rw [smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact abs_le.2 ⟨by linarith [h1.1], by linarith [h2.2]⟩

/-- **Saddle-point envelope theorem (two-sided):** interior specialization of
`hasDerivWithinAt_saddle_envelope`. -/
theorem hasDerivAt_saddle_envelope {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {G G' : ℝ → X → Y → ℝ} {S : Set X} {T : Set Y} {x : ℝ → X} {y : ℝ → Y} {a₀ : ℝ}
    {U : Set ℝ} {Ux : Set X} {Uy : Set Y}
    (hU : U ∈ 𝓝 a₀) (hUx : Ux ∈ 𝓝 (x a₀)) (hUy : Uy ∈ 𝓝 (y a₀))
    (hmem : ∀ a ∈ U, x a ∈ S ∧ y a ∈ T)
    (hmin : ∀ a ∈ U, ∀ x' ∈ S, G a (x a) (y a) ≤ G a x' (y a))
    (hmax : ∀ a ∈ U, ∀ y' ∈ T, G a (x a) y' ≤ G a (x a) (y a))
    (hx : ContinuousAt x a₀) (hy : ContinuousAt y a₀)
    (hd : ∀ b ∈ U, ∀ u ∈ Ux, ∀ v ∈ Uy, HasDerivAt (fun c => G c u v) (G' b u v) b)
    (hcont : ContinuousAt (fun p : ℝ × X × Y => G' p.1 p.2.1 p.2.2) (a₀, x a₀, y a₀)) :
    HasDerivAt (fun a => G a (x a) (y a)) (G' a₀ (x a₀) (y a₀)) a₀ := by
  rw [← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_saddle_envelope (mem_univ a₀) hU hUx hUy
    (fun a ha => hmem a ha.2) (fun a ha => hmin a ha.2) (fun a ha => hmax a ha.2)
    hx.continuousWithinAt hy.continuousWithinAt hd hcont
