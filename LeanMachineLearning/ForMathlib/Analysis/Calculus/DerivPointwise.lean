/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Pointwise facts about derivatives of real functions

* `deriv_mul_zero_of_nonneg`: if `f * g = 0` on `[0, ∞)` and `g` is continuous at `x ≥ 0`
  within `[0, ∞)`, then `deriv f x * g x = 0` (complementary slackness survives differentiation).
* `deriv_bound_of_lipschitz`: a `K`-Lipschitz curve on `[a, b]` (`a < b`) has `‖deriv f x‖ ≤ K` at
  every point of `[a, b]`, endpoints included (Mathlib's `norm_deriv_le_of_lipschitzOn` covers
  interior points only).
* `deriv_piLp_apply`: coordinates of the derivative of a curve in `EuclideanSpace ℝ ι`.
* `deriv_locally_constant_of_eventually_affine`: a function that is affine near `x` has locally
  constant derivative near `x`.

These were used for the lasso path analysis (`Optimization/Lasso/Bounds/Delta.lean`), but nothing
here depends on the lasso model.
-/

@[expose] public section

open Filter Topology

-- If f·g = 0 on [0,∞) with g continuous at x and g(x) ≠ 0, and f is differentiable at x,
-- then deriv f x = 0. The key idea: continuity of g forces g ≠ 0 near x, so f = 0 near x,
-- and unique differentiability on [0,∞) forces deriv f x = 0.
private lemma deriv_eq_zero_of_mul_eq_zero_at_nonzero
    {f g : ℝ → ℝ} {x : ℝ} (hg : ContinuousWithinAt g (Set.Ici 0) x)
    (h_mul : ∀ x ≥ 0, f x * g x = 0) (hx : 0 ≤ x)
    (h_diff : DifferentiableAt ℝ f x) (h_gx : g x ≠ 0) :
    deriv f x = 0 := by
  -- f x = 0 because f·g = 0 and g x ≠ 0
  have h_fx : f x = 0 :=
    (eq_zero_or_eq_zero_of_mul_eq_zero (h_mul x hx)).resolve_right h_gx
  -- g is continuous on [0,∞) at x, so within [0,∞), g stays away from 0 near x
  -- Combine: near x within [0,∞), g ≠ 0, so f = 0 (from h_mul)
  have h_eventually_f : ∀ᶠ y in 𝓝[Set.Ici 0] x, f y = 0 := by
    filter_upwards
      [hg.preimage_mem_nhdsWithin
        (isOpen_compl_singleton.mem_nhds h_gx),
      self_mem_nhdsWithin] with y hy hmem
    exact (eq_zero_or_eq_zero_of_mul_eq_zero (h_mul y hmem)).resolve_right hy
  -- Transfer to f: constant zero function has derivative 0, f equals it near x
  have h_f_deriv_zero : HasDerivWithinAt f 0 (Set.Ici 0) x :=
    (hasDerivWithinAt_const (c := (0 : ℝ)) (s := Set.Ici 0) (x := x)).congr_of_eventuallyEq
      h_eventually_f h_fx
  -- Unique differentiability within [0,∞) at x forces the two to agree
  have h_unique_diff : UniqueDiffWithinAt ℝ (Set.Ici 0) x := by
    rcases hx.eq_or_lt with rfl | hx_pos
    · exact uniqueDiffWithinAt_Ici 0
    · exact uniqueDiffWithinAt_of_mem_nhds (Ici_mem_nhds hx_pos)
  exact h_unique_diff.eq_deriv (Set.Ici 0) (h_diff.hasDerivAt.hasDerivWithinAt) h_f_deriv_zero

/--
If the product `f * g` is identically zero on `[0, ∞)` and `g : ℝ → ℝ` is continuous at `x ≥ 0`
within `[0, ∞)`, then `f'(x) g(x) = 0`.

Informal Proof:
(Source: Standard Real Analysis, e.g., Rudin, Principles of Mathematical Analysis, Chap 5).
If `x = 0` and `f` is not two-sided differentiable at `0`, Lean's `deriv` defaults to `0`,
so `f'(0)g(0)=0`. If `x > 0` or `f` is differentiable at `x`: if `g(x) ≠ 0`, by continuity `g ≠ 0`
on a neighborhood of `x`. Thus `f = 0` on this neighborhood, implying `f'(x) = 0`.
If `g(x) = 0`, then `f'(x)g(x) = 0`. In all cases, the product is `0`.
-/
lemma deriv_mul_zero_of_nonneg
    {f g : ℝ → ℝ} {x : ℝ} (hg : ContinuousWithinAt g (Set.Ici 0) x)
    (h_mul : ∀ x ≥ 0, f x * g x = 0) (hx : 0 ≤ x) :
    deriv f x * g x = 0 := by
  by_cases h_diff : DifferentiableAt ℝ f x
  · by_cases h_gx : g x = 0
    · simp [h_gx]
    · simp [deriv_eq_zero_of_mul_eq_zero_at_nonzero hg h_mul hx h_diff h_gx]
  · simp [deriv_zero_of_not_differentiableAt h_diff]

/-- A derivative within a set, at a point of the set with unique derivatives, of a function which
is `C`-Lipschitz on the set, has norm at most `C`. -/
lemma HasDerivWithinAt.norm_le_of_lipschitzOn {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : 𝕜 → F} {f' : F} {s : Set 𝕜} {x : 𝕜}
    {C : NNReal} (hf : HasDerivWithinAt f f' s x) (hs : UniqueDiffWithinAt 𝕜 s x) (hx : x ∈ s)
    (hlip : LipschitzOnWith C f s) : ‖f'‖ ≤ C := by
  have : (𝓝[s \ {x}] x).NeBot :=
    accPt_principal_iff_nhdsWithin.1 (uniqueDiffWithinAt_iff_accPt.1 hs)
  refine le_of_tendsto (hasDerivWithinAt_iff_tendsto_slope.1 hf).norm ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [slope_def_module, norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hy.2)),
    mul_comm, ← dist_eq_norm, ← dist_eq_norm]
  exact hlip.dist_le_mul y hy.1 x hx

/--
If `f : ℝ → E` is `K`-Lipschitz on `[a, b]`, then `‖f'(x)‖ ≤ K` for all `x ∈ [a, b]`.

Informal Proof:
(Source: Federer, Geometric Measure Theory, Theorem 3.1.6).
Where `f` is differentiable, `‖f'(x)‖ = \lim_{h \to 0} ‖f(x+h) - f(x)‖/|h| ≤ K`.
Where `f` is not differentiable, Lean's `deriv` is defined as `0`, which is `≤ K` since `K ≥ 0`.
-/
lemma deriv_bound_of_lipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b K : ℝ} (hK : 0 ≤ K) (hab : a < b)
    (hlip : LipschitzOnWith (Real.toNNReal K) f (Set.Icc a b)) (x : ℝ) (hx : x ∈ Set.Icc a b) :
    ‖deriv f x‖ ≤ K := by
  by_cases h_diff : DifferentiableAt ℝ f x
  · have h := (h_diff.hasDerivAt.hasDerivWithinAt (s := Set.Icc a b)).norm_le_of_lipschitzOn
      (uniqueDiffOn_Icc hab x hx) hx hlip
    rwa [Real.coe_toNNReal K hK] at h
  · rwa [deriv_zero_of_not_differentiableAt h_diff, norm_zero]

/-- The `i`-th coordinate of the derivative of a curve in `EuclideanSpace ℝ ι` is the derivative
of its `i`-th coordinate. -/
lemma deriv_piLp_apply {ι : Type*} [Finite ι] {z : ℝ → EuclideanSpace ℝ ι} {τ : ℝ}
    (h_diff : DifferentiableAt ℝ z τ) (i : ι) :
    (deriv z τ).ofLp i = deriv (fun x => (z x).ofLp i) τ := by
  have := Fintype.ofFinite ι
  have h1 : HasDerivAt z (deriv z τ) τ := h_diff.hasDerivAt
  let h_proj : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj i
  have h2 : HasDerivAt (h_proj ∘ z) (h_proj (deriv z τ)) τ :=
    h_proj.hasFDerivAt.comp_hasDerivAt τ h1
  change (deriv z τ).ofLp i = deriv (fun x => (z x).ofLp i) τ
  exact h2.deriv.symm

/--
Reusable calculus fact.  If a real function agrees with an affine map on a
neighborhood of a differentiable point, then its derivative is constant on that
neighborhood.  This is the abstract step that turns "the Lasso path is piecewise
linear" into "coordinate derivatives are locally constant at differentiable
points".
-/
lemma deriv_locally_constant_of_eventually_affine {f : ℝ → ℝ} {x : ℝ}
    (h : ∃ a b, ∀ᶠ t in 𝓝 x, f t = a * t + b) :
    ∃ ε > 0, ∀ t, |t - x| < ε → deriv f t = deriv f x := by
  rcases h with ⟨a, b, h_aff⟩
  rw [Metric.eventually_nhds_iff_ball] at h_aff
  rcases h_aff with ⟨ε, hε_pos, h_aff⟩
  use ε, hε_pos
  intro t ht
  have ht' : t ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs]
    exact ht
  have h_affine_deriv {y : ℝ} (hy : y ∈ Metric.ball x ε) : deriv f y = a := by
    have h_eq : f =ᶠ[𝓝 y] fun u => a * u + b := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with u hu
      exact h_aff u hu
    rw [Filter.EventuallyEq.deriv_eq h_eq]
    simp [deriv_const_mul_id]
  rw [h_affine_deriv ht', h_affine_deriv (Metric.mem_ball_self hε_pos)]
