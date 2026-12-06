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

* `deriv_mul_zero_of_nonneg`: if `f * g = 0` on `[0, ∞)` and `g` is continuous there, then
  `deriv f x * g x = 0` for `x ≥ 0` (complementary slackness survives differentiation).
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

-- If f·g = 0 on [0,∞) with g continuous and g(x) ≠ 0, and f is differentiable at x,
-- then deriv f x = 0. The key idea: continuity of g forces g ≠ 0 near x, so f = 0 near x,
-- and unique differentiability on [0,∞) forces deriv f x = 0.
private lemma deriv_eq_zero_of_mul_eq_zero_at_nonzero
    {f g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ici 0))
    (h_mul : ∀ x ≥ 0, f x * g x = 0) {x : ℝ} (hx : 0 ≤ x)
    (h_diff : DifferentiableAt ℝ f x) (h_gx : g x ≠ 0) :
    deriv f x = 0 := by
  -- f x = 0 because f·g = 0 and g x ≠ 0
  have h_fx : f x = 0 :=
    (eq_zero_or_eq_zero_of_mul_eq_zero (h_mul x hx)).resolve_right h_gx
  -- g is continuous on [0,∞) at x, so within [0,∞), g stays away from 0 near x
  -- Combine: near x within [0,∞), g ≠ 0, so f = 0 (from h_mul)
  have h_eventually_f : ∀ᶠ y in 𝓝[Set.Ici 0] x, f y = 0 := by
    filter_upwards
      [(hg.continuousWithinAt hx).preimage_mem_nhdsWithin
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
If `g : ℝ → ℝ` is continuous on `[0, ∞)` and the product `f * g` is identically zero on `[0, ∞)`,
then `f'(x) g(x) = 0` for all `x ≥ 0`.

Informal Proof:
(Source: Standard Real Analysis, e.g., Rudin, Principles of Mathematical Analysis, Chap 5).
If `x = 0` and `f` is not two-sided differentiable at `0`, Lean's `deriv` defaults to `0`,
so `f'(0)g(0)=0`. If `x > 0` or `f` is differentiable at `x`: if `g(x) ≠ 0`, by continuity `g ≠ 0`
on a neighborhood of `x`. Thus `f = 0` on this neighborhood, implying `f'(x) = 0`.
If `g(x) = 0`, then `f'(x)g(x) = 0`. In all cases, the product is `0`.
-/
lemma deriv_mul_zero_of_nonneg
    {f g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ici 0))
    (h_mul : ∀ x ≥ 0, f x * g x = 0) (x : ℝ) (hx : 0 ≤ x) :
    deriv f x * g x = 0 := by
  by_cases h_diff : DifferentiableAt ℝ f x
  · by_cases h_gx : g x = 0
    · simp [h_gx]
    · simp [deriv_eq_zero_of_mul_eq_zero_at_nonzero hg h_mul hx h_diff h_gx]
  · simp [deriv_zero_of_not_differentiableAt h_diff]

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
  rcases hx with ⟨hax, hxb⟩
  by_cases h_diff : DifferentiableAt ℝ f x
  · -- When f is differentiable, bound its derivative norm by K.
    have h_deriv : HasDerivAt f (deriv f x) x := h_diff.hasDerivAt
    -- We use the slope characterization of the derivative and the Lipschitz bound.
    -- Consider two cases: x < b (use right-hand limit) or x = b (use left-hand limit).
    by_cases hx_lt_b : x < b
    · -- Right-hand limit: t → 0⁺
      have h_tendsto : Tendsto (fun t : ℝ => t⁻¹ • (f (x + t) - f x)) (𝓝[>] 0) (𝓝 (deriv f x)) :=
        h_deriv.tendsto_slope_zero_right
      have h_norm_tendsto :
          Tendsto (fun t : ℝ => ‖t⁻¹ • (f (x + t) - f x)‖) (𝓝[>] 0) (𝓝 ‖deriv f x‖) :=
        h_tendsto.norm
      -- For small t > 0, we have x+t ∈ Icc a b, hence ‖f(x+t)-f(x)‖ ≤ K * t.
      -- This bounds each difference quotient by K.
      have h_bound : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖t⁻¹ • (f (x + t) - f x)‖ ≤ K := by
        -- The set (0, b-x) is in 𝓝[>] 0
        have hδ : 0 < b - x := sub_pos.mpr hx_lt_b
        have h_mem : Set.Ioo (0 : ℝ) (b - x) ∈ 𝓝[>] (0 : ℝ) := by
          -- Ioo_mem_nhdsGT is the dual of Ioo_mem_nhdsLT (generated by @[to_dual])
          -- It states: a < b → Ioo a b ∈ 𝓝[>] a
          exact Ioo_mem_nhdsGT hδ
        filter_upwards [h_mem] with t ht
        have ht_pos : 0 < t := ht.1
        have ht_lt : t < b - x := ht.2
        -- x+t ∈ Icc a b
        have hx_t_mem : x + t ∈ Set.Icc a b := by
          have hx_t_lt_b : x + t < b := by linarith
          have ha_le_x_t : a ≤ x + t := by linarith
          exact ⟨ha_le_x_t, hx_t_lt_b.le⟩
        -- Apply Lipschitz condition
        have hlip_bound := hlip.dist_le_mul x ⟨hax, hxb⟩ (x + t) hx_t_mem
        rw [Real.dist_eq, dist_eq_norm] at hlip_bound
        -- hlip_bound : ‖f x - f (x + t)‖ ≤ ↑K.toNNReal * |x - (x + t)|
        -- Flip norm order and simplify the absolute value
        rw [norm_sub_rev] at hlip_bound
        -- hlip_bound : ‖f (x + t) - f x‖ ≤ ↑K.toNNReal * |x - (x + t)|
        have h_abs : |x - (x + t)| = |t| := by
          rw [show x - (x + t) = -t by ring, abs_neg]
        rw [h_abs] at hlip_bound
        rw [abs_of_pos ht_pos] at hlip_bound
        -- hlip_bound : ‖f (x + t) - f x‖ ≤ (Real.toNNReal K : ℝ) * t = K * t
        have h_coe : (Real.toNNReal K : ℝ) = K := Real.coe_toNNReal _ hK
        rw [h_coe] at hlip_bound
        -- Now bound the norm of the slope
        calc
          ‖t⁻¹ • (f (x + t) - f x)‖ = ‖t⁻¹‖ * ‖f (x + t) - f x‖ := by rw [norm_smul]
          _ = |t⁻¹| * ‖f (x + t) - f x‖ := by rw [Real.norm_eq_abs]
          _ = t⁻¹ * ‖f (x + t) - f x‖ := by rw [abs_of_pos (inv_pos.mpr ht_pos)]
          _ ≤ t⁻¹ * (K * t) := by gcongr
          _ = K := by field_simp [ne_of_gt ht_pos]
      -- Since the slopes tend to ‖deriv f x‖ and are ≤ K, we get ‖deriv f x‖ ≤ K
      have h_neBot : NeBot (𝓝[>] (0 : ℝ)) := by infer_instance
      exact le_of_tendsto h_norm_tendsto h_bound
    · -- Then x = b, use left-hand limit t → 0⁻
      have hx_eq_b : x = b := by linarith
      -- Rewrite x to b in the derivative and endpoint hypotheses
      have h_deriv_b : HasDerivAt f (deriv f b) b := by rwa [hx_eq_b] at h_deriv
      have hax_b : a ≤ b := by rwa [← hx_eq_b]
      have hxb_b : b ≤ b := le_refl b
      have h_tendsto : Tendsto (fun t : ℝ => t⁻¹ • (f (b + t) - f b)) (𝓝[<] 0) (𝓝 (deriv f b)) :=
        h_deriv_b.tendsto_slope_zero_left
      have h_norm_tendsto :
          Tendsto (fun t : ℝ => ‖t⁻¹ • (f (b + t) - f b)‖) (𝓝[<] 0) (𝓝 ‖deriv f b‖) :=
        h_tendsto.norm
      -- For small t < 0, b+t ∈ Icc a b, hence the Lipschitz condition bounds the slopes by K.
      have h_bound : ∀ᶠ t : ℝ in 𝓝[<] 0, ‖t⁻¹ • (f (b + t) - f b)‖ ≤ K := by
        -- The set (a-b, 0) is in 𝓝[<] 0
        have hδ : a - b < (0 : ℝ) := by linarith
        have h_mem : Set.Ioo (a - b) (0 : ℝ) ∈ 𝓝[<] (0 : ℝ) := by
          -- Ioo_mem_nhdsLT gives: u < v → Set.Ioo u v ∈ 𝓝[<] v
          -- Here a - b < 0, so we get Set.Ioo (a-b) 0 ∈ 𝓝[<] 0
          exact Ioo_mem_nhdsLT hδ
        filter_upwards [h_mem] with t ht
        have ht_neg : t < 0 := ht.2
        have ht_gt : a - b < t := ht.1
        -- b+t ∈ Icc a b
        have hb_t_mem : b + t ∈ Set.Icc a b := by
          have ha_le_b_t : a ≤ b + t := by linarith
          have hb_t_le_b : b + t ≤ b := by linarith
          exact ⟨ha_le_b_t, hb_t_le_b⟩
        -- Apply Lipschitz condition (both points b+t and b are in Icc a b)
        have hlip_bound := hlip.dist_le_mul (b + t) hb_t_mem b ⟨hax_b, hxb_b⟩
        rw [Real.dist_eq, dist_eq_norm] at hlip_bound
        have h_abs : |(b + t) - b| = |t| := by ring_nf
        rw [h_abs] at hlip_bound
        -- For t < 0, |t| = -t
        rw [abs_of_neg ht_neg] at hlip_bound
        have h_coe : (Real.toNNReal K : ℝ) = K := Real.coe_toNNReal _ hK
        rw [h_coe] at hlip_bound
        -- hlip_bound : ‖f (b + t) - f b‖ ≤ K * (-t)
        have h_inv_neg : t⁻¹ < 0 := inv_lt_zero'.mpr ht_neg
        have h_neg_inv_nonneg : 0 ≤ -t⁻¹ := by linarith
        calc
          ‖t⁻¹ • (f (b + t) - f b)‖ = ‖t⁻¹‖ * ‖f (b + t) - f b‖ := by rw [norm_smul]
          _ = |t⁻¹| * ‖f (b + t) - f b‖ := by rw [Real.norm_eq_abs]
          _ = (-t⁻¹) * ‖f (b + t) - f b‖ := by rw [abs_of_neg h_inv_neg]
          _ ≤ (-t⁻¹) * (K * (-t)) :=
            mul_le_mul_of_nonneg_left hlip_bound h_neg_inv_nonneg
          _ = K := by field_simp [ne_of_lt ht_neg]
      have h_neBot : NeBot (𝓝[<] (0 : ℝ)) := by infer_instance
      -- Rewrite the goal using hx_eq_b
      rw [hx_eq_b]
      exact le_of_tendsto h_norm_tendsto h_bound
  · -- f is not differentiable at x
    rw [deriv_zero_of_not_differentiableAt h_diff]
    rw [norm_zero]
    exact hK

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
