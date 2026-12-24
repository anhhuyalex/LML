/-
Copyright (c) 2026 Isidoor Pinillo Esquivel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Isidoor Pinillo Esquivel
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.Subgradient.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Convex.Topology

/-!
# Fréchet Derivatives and Subgradients

This file establishes the connection between Fréchet derivatives (`HasFDerivWithinAt`,
`HasFDerivAt`) and subgradients (`HasSubgradientWithinAt f g s x`) for convex functions.

## Main statements

* `HasFDerivWithinAt.hasSubgradientWithinAt`: A Fréchet derivative within `s` of a function convex
  on `s` is a subgradient on `s`. `HasFDerivAt.hasSubgradientWithinAt` is the special case of a
  derivative at a point.
* `HasFDerivAt.eq_of_hasSubgradientWithinAt`: Uniqueness of the subgradient at an interior
  differentiable point.
* `HasFDerivWithinAt.subdifferentialWithin_add`: Subdifferential sum rule when one component is
  Fréchet differentiable.
* `ContinuousLinearMap.norm_le_max_div_of_forall_norm_eq`: the norm of a linear form from an upper
  bound on one sphere.
-/

@[expose] public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : E → F} {s : Set E} {x : E} {g h : E →L[ℝ] F}

open scoped Bregman Topology Pointwise
open Filter Set

/-- As `t → 0` along the steps `t` with `x + t • w ∈ s`, the linearization error of a function
Fréchet differentiable within `s` scaled by `t⁻¹` converges to `0`. -/
lemma HasFDerivWithinAt.tendsto_bregDiv_slope_zero
    (hderiv : HasFDerivWithinAt f g s x) (w : E) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • D_[f](x + t • w, x, g))
      (𝓝[(fun t : ℝ ↦ x + t • w) ⁻¹' s \ {0}] 0) (𝓝 0) := by
  have h := (hasDerivWithinAt_iff_tendsto_slope.mp (hderiv.hasLineDerivWithinAt w)).sub_const (g w)
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht.2
  simp [bregDiv, slope, smul_sub, ht0]

/-- Along a segment `[x, z]` in a convex set `s`, the linearization error of a function Fréchet
differentiable within `s` at `x`, scaled by `t⁻¹`, converges to `0` as the step size `t → 0⁺`. -/
lemma HasFDerivWithinAt.tendsto_bregDiv_slope_zero_of_convex
    (hderiv : HasFDerivWithinAt f g s x) (hs : Convex ℝ s) (hx : x ∈ s) {z : E} (hz : z ∈ s) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • D_[f](x + t • (z - x), x, g)) (𝓝[>] 0) (𝓝 0) := by
  have h_sub : Set.Ioc (0 : ℝ) 1 ⊆ (fun t : ℝ ↦ x + t • (z - x)) ⁻¹' s \ {0} :=
    fun t ht ↦ ⟨hs.add_smul_sub_mem hx hz ⟨ht.1.le, ht.2⟩, ht.1.ne'⟩
  refine (hderiv.tendsto_bregDiv_slope_zero (z - x)).mono_left ?_
  rw [← nhdsWithin_Ioc_eq_nhdsGT zero_lt_one]
  exact nhdsWithin_mono _ h_sub

/-- As the step size `t → 0⁺`, the linearization error of a Fréchet differentiable function
scaled by `t⁻¹` converges to `0`. -/
lemma HasFDerivAt.tendsto_bregDiv_slope_zero
    (hderiv : HasFDerivAt f g x) (w : E) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • D_[f](x + t • w, x, g)) (𝓝[>] 0) (𝓝 0) := by
  have h := (hderiv.hasLineDerivAt w).tendsto_slope_zero_right.sub_const (g w)
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht0
  simp [bregDiv, smul_sub, ht0.out.ne']

variable [PartialOrder F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F]

/-- Scaled Bregman divergence monotonicity along segments for convex functions. -/
lemma ConvexOn.bregDiv_slope_le (hf : ConvexOn ℝ s f)
    {z : E} (hx : x ∈ s) (hz : z ∈ s) (J : E →L[ℝ] F)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    t⁻¹ • D_[f](x + t • (z - x), x, J) ≤ D_[f](z, x, J) := by
  have : (1 - t) • x + t • z = x + t • (z - x) := by module
  simpa [this, smul_smul, inv_mul_cancel₀ ht0.ne'] using
    smul_le_smul_of_nonneg_left
      ((hf.bregDiv (y := x) J).2 hx hz (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t))
      (inv_nonneg.mpr ht0.le)

variable [OrderClosedTopology F]

/-- A Fréchet derivative within `s` of a function convex on `s` is a subgradient on `s`. -/
lemma HasFDerivWithinAt.hasSubgradientWithinAt
    (hderiv : HasFDerivWithinAt f g s x) (hf : ConvexOn ℝ s f) (hx : x ∈ s) :
    HasSubgradientWithinAt f g s x := by
  intro z hz
  refine le_of_tendsto (hderiv.tendsto_bregDiv_slope_zero_of_convex hf.1 hx hz) ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_le_nhds zero_lt_one)]
    with t (ht0 : 0 < t) ht1 using hf.bregDiv_slope_le hx hz g ht0 ht1

/-- A Fréchet derivative of a convex function is a subgradient. -/
lemma HasFDerivAt.hasSubgradientWithinAt
    (hderiv : HasFDerivAt f g x) (hf : ConvexOn ℝ s f) (hx : x ∈ s) :
    HasSubgradientWithinAt f g s x :=
  hderiv.hasFDerivWithinAt.hasSubgradientWithinAt hf hx

lemma HasFDerivAt.le_of_hasSubgradientWithinAt
    (hderiv : HasFDerivAt f g x) (hs : s ∈ 𝓝 x) (hsub : HasSubgradientWithinAt f h s x) (w : E) :
    h w ≤ g w := by
  have h_nhds : (fun t : ℝ ↦ x + t • w) ⁻¹' s ∈ 𝓝 0 :=
    (continuous_const.add (continuous_id'.smul continuous_const)).continuousAt.preimage_mem_nhds
      (by simpa using hs)
  refine ge_of_tendsto (hderiv.hasLineDerivAt w).tendsto_slope_zero_right ?_
  filter_upwards [nhdsWithin_le_nhds h_nhds, self_mem_nhdsWithin] with t ht_s (ht_pos : 0 < t)
  have h_le := smul_le_smul_of_nonneg_left (sub_nonneg.mp (hsub (x + t • w) ht_s))
    (inv_nonneg.mpr ht_pos.le)
  simp only [add_sub_cancel_left, map_smul] at h_le
  rwa [← smul_assoc, smul_eq_mul, inv_mul_cancel₀ (by positivity), one_smul] at h_le

/-- Uniqueness of the subgradient at an interior differentiable point. -/
lemma HasFDerivAt.eq_of_hasSubgradientWithinAt
    (hderiv : HasFDerivAt f g x) (hs : s ∈ 𝓝 x) (hsub : HasSubgradientWithinAt f h s x) :
    h = g := by
  ext v
  exact le_antisymm (hderiv.le_of_hasSubgradientWithinAt hs hsub v)
    (by simpa using hderiv.le_of_hasSubgradientWithinAt hs hsub (-v))

/-- The subdifferential of a convex, differentiable function at an interior point
is the singleton containing its derivative. -/
lemma HasFDerivAt.subdifferentialWithin_eq
    (hderiv : HasFDerivAt f g x) (hf : ConvexOn ℝ s f) (hs : s ∈ 𝓝 x) :
    ∂[ℝ, s, x](f) = {g} := by
  ext h
  simp only [mem_subdifferentialWithin, Set.mem_singleton_iff]
  exact ⟨fun hsub ↦ hderiv.eq_of_hasSubgradientWithinAt hs hsub,
    fun h_eq ↦ h_eq ▸ hderiv.hasSubgradientWithinAt hf (mem_of_mem_nhds hs)⟩

/-- The subdifferential of a constant function at an interior point is `{0}`
(the normal cone to `s` at an interior point is trivial). -/
lemma subdifferentialWithin_const_eq (c : F) (hs : s ∈ 𝓝 x) :
    ∂[ℝ, s, x](fun _ : E ↦ c) = {(0 : E →L[ℝ] F)} := by
  ext h
  simp only [mem_subdifferentialWithin, Set.mem_singleton_iff]
  exact ⟨fun hsub ↦ (hasFDerivAt_const c x).eq_of_hasSubgradientWithinAt hs hsub,
    fun h_eq ↦ h_eq ▸ hasSubgradientWithinAt_const c⟩

/-- Subtracting a differentiable summand shifts a subgradient by the derivative of
that summand. Only the remaining function needs to be convex on the domain. -/
lemma HasSubgradientWithinAt.sub_of_hasFDerivWithinAt {f₁ f₂ : E → F} {g₁ g : E →L[ℝ] F}
    (hg : HasSubgradientWithinAt (f₁ + f₂) g s x)
    (hderiv₁ : HasFDerivWithinAt f₁ g₁ s x) (hf₂ : ConvexOn ℝ s f₂) (hx : x ∈ s) :
    HasSubgradientWithinAt f₂ (g - g₁) s x := by
  intro z hz
  refine le_of_tendsto
    (by simpa using (hderiv₁.tendsto_bregDiv_slope_zero_of_convex hf₂.1 hx hz).neg) ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_le_nhds zero_lt_one)] with
    t (ht0 : 0 < t) ht1
  have h_nonneg := smul_nonneg (inv_nonneg.mpr ht0.le)
    (hg _ (hf₂.1.add_smul_sub_mem hx hz ⟨ht0.le, ht1⟩))
  rw [(add_sub_cancel g₁ g).symm, bregDiv_add, smul_add, ← neg_le_iff_add_nonneg'] at h_nonneg
  exact h_nonneg.trans (hf₂.bregDiv_slope_le hx hz (g - g₁) ht0 ht1)

/-- Subdifferential sum rule when `f₁` is convex on `s` and Fréchet differentiable within `s` at
`x` and `f₂` is convex on `s`: `g` is a subgradient of `f₁ + f₂` at `x` if and only if
`g - g₁` is a subgradient of `f₂` at `x`. -/
lemma HasFDerivWithinAt.hasSubgradientWithinAt_add_iff {f₁ f₂ : E → F} {g₁ g : E →L[ℝ] F}
    (hderiv₁ : HasFDerivWithinAt f₁ g₁ s x) (hf₁ : ConvexOn ℝ s f₁) (hf₂ : ConvexOn ℝ s f₂)
    (hx : x ∈ s) :
    HasSubgradientWithinAt (f₁ + f₂) g s x ↔ HasSubgradientWithinAt f₂ (g - g₁) s x := by
  constructor
  · exact fun hg => hg.sub_of_hasFDerivWithinAt hderiv₁ hf₂ hx
  · intro h₂
    simpa using (hderiv₁.hasSubgradientWithinAt hf₁ hx).add h₂

/-- Subdifferential sum rule in set form: `∂[ℝ, s, x](f₁ + f₂) = {g₁} + ∂[ℝ, s, x](f₂)`. -/
lemma HasFDerivWithinAt.subdifferentialWithin_add {f₁ f₂ : E → F} {g₁ : E →L[ℝ] F}
    (hderiv₁ : HasFDerivWithinAt f₁ g₁ s x) (hf₁ : ConvexOn ℝ s f₁) (hf₂ : ConvexOn ℝ s f₂)
    (hx : x ∈ s) :
    ∂[ℝ, s, x](f₁ + f₂) = {g₁} + ∂[ℝ, s, x](f₂) := by
  ext g
  simp [mem_subdifferentialWithin, Set.singleton_add,
    hderiv₁.hasSubgradientWithinAt_add_iff hf₁ hf₂ hx, add_comm g₁, sub_eq_add_neg]

/-- When `f` is convex on `s` and Fréchet differentiable within `s` at `x ∈ s`, its
subdifferential is `g + ∂[ℝ, s, x](0)` (the derivative plus the normal cone to `s` at `x`). -/
lemma HasFDerivWithinAt.subdifferentialWithin_eq_add_zero
    (hderiv : HasFDerivWithinAt f g s x) (hf : ConvexOn ℝ s f) (hx : x ∈ s) :
    ∂[ℝ, s, x](f) = {g} + ∂[ℝ, s, x](fun _ : E ↦ (0 : F)) := by
  rw [← add_zero f]
  exact hderiv.subdifferentialWithin_add hf (convexOn_const (0 : F) hf.1) hx

/-- A continuous linear functional which is at most `C` on the sphere of radius `ρ > 0` has norm at
most `C / ρ`. The maximum with `0` is necessary only for the trivial space, where the sphere is
empty. -/
theorem ContinuousLinearMap.norm_le_max_div_of_forall_norm_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E →L[ℝ] ℝ} {ρ C : ℝ} (hρ : 0 < ρ) (h : ∀ w, ‖w‖ = ρ → g w ≤ C) :
    ‖g‖ ≤ max 0 (C / ρ) := by
  have hv (v : E) (hv : ‖v‖ = 1) : g v ≤ C / ρ := by
    rw [le_div_iff₀' hρ, ← smul_eq_mul, ← map_smul]
    exact h _ (by rw [norm_smul, hv, mul_one, Real.norm_of_nonneg hρ.le])
  refine g.opNorm_le_of_unit_norm (le_max_left _ _) fun v hv1 => ?_
  refine (abs_le.2 ⟨?_, hv v hv1⟩).trans (le_max_right _ _)
  have h1 := hv (-v) (by rwa [norm_neg])
  rw [map_neg] at h1
  linarith

/-- A subgradient at a point of a convex domain prevents the derivative norm from diverging
along every interior approach. Along the segment to a fixed interior point, the subgradient
bounds one directional derivative from below, while an interior ball bounds the others above. -/
theorem HasSubgradientWithinAt.not_tendsto_norm_fderiv_atTop
    {D : Set E} {f : E → ℝ} {k : E} {p : E →L[ℝ] ℝ}
    (hp : HasSubgradientWithinAt f p D k) (hk : k ∈ D) (hc : ConvexOn ℝ D f)
    (hD : (interior D).Nonempty) (hd : DifferentiableOn ℝ f (interior D)) :
    ¬ Tendsto (fun z => ‖fderiv ℝ f z‖) (𝓝[interior D] k) atTop := by
  obtain ⟨y, hy⟩ := hD
  have hdy := (hd y hy).differentiableAt (isOpen_interior.mem_nhds hy)
  have hn : interior D ∩ f ⁻¹' Iio (f y + 1) ∈ 𝓝 y :=
    inter_mem (isOpen_interior.mem_nhds hy)
      (hdy.continuousAt.preimage_mem_nhds (gt_mem_nhds (lt_add_one _)))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hn
  let q (t : ℝ) := k + t • (y - k)
  have hq (t : ℝ) (ht : t ∈ Ioo 0 1) : q t ∈ interior D :=
    hc.1.add_smul_sub_mem_interior hk hy ⟨ht.1, ht.2.le⟩
  have hqev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 1 :=
    eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one))
  have hqc : Continuous q := by dsimp [q]; fun_prop
  have htend : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝[interior D] k) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hqev.mono hq⟩
    simpa only [q, zero_smul, add_zero] using (hqc.continuousAt (x := 0)).tendsto.mono_left
      nhdsWithin_le_nhds
  let C := f y + 1 - f k - p (y - k)
  have hbound (t : ℝ) (ht : t ∈ Ioo 0 1) : ‖fderiv ℝ f (q t)‖ ≤ max 0 (C / (r / 2)) := by
    let g := fderiv ℝ f (q t)
    have hi := hq t ht
    have hg := ((hd _ hi).differentiableAt (isOpen_interior.mem_nhds hi)).hasFDerivAt
    have hgsub := hg.hasSubgradientWithinAt hc (interior_subset hi)
    have hqsub : q t - k = t • (y - k) := by dsimp [q]; abel
    have hqsub' : k - q t = -(t • (y - k)) := by rw [← hqsub, neg_sub]
    have hlow : t * p (y - k) ≤ f (q t) - f k := by
      have h := hp (q t) (interior_subset hi)
      simpa only [bregDiv, hqsub, map_smul, smul_eq_mul, sub_nonneg] using h
    have hhigh : f (q t) - f k ≤ t * g (y - k) := by
      have h := hgsub k hk
      simp only [bregDiv, hqsub', map_neg, map_smul, smul_eq_mul] at h
      linarith
    have hdir := le_of_mul_le_mul_left (hlow.trans hhigh) ht.1
    have hshift : y - q t = (1 - t) • (y - k) := by
      dsimp only [q]
      rw [sub_smul, one_smul, sub_sub]
    refine ContinuousLinearMap.norm_le_max_div_of_forall_norm_eq (half_pos hr) fun w hw => ?_
    have hz := hball (show y + w ∈ Metric.ball y r by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hw]
      exact half_lt_self hr)
    have hzsub : y + w - q t = (y - q t) + w := by abel
    have h := hgsub (y + w) (interior_subset hz.1)
    simp only [bregDiv, hzsub, hshift, map_add, map_smul, smul_eq_mul] at h
    have hl := mul_le_mul_of_nonneg_left hdir (sub_nonneg.2 ht.2.le)
    have hzval : f (y + w) < f y + 1 := hz.2
    dsimp only [C, g] at hl h ⊢
    linarith
  intro h
  obtain ⟨t, ht, hlarge⟩ :=
    (hqev.and ((h.comp htend).eventually_gt_atTop (max 0 (C / (r / 2))))).exists
  exact hlarge.not_ge (hbound t ht)
