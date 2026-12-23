/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.TangentGap
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp

/-!
# Convexity up to a quadratic function

A function `F` is convex up to a quadratic function if `F x + M x² / 4` is convex. For a
differentiable function this means that the derivative decreases at most with the slope `M / 2`.
This file gives a criterion in terms of the increments of the derivative, and shows that an error of
the order `d ^ (3 / 2)` in the increments does not matter. It also contains the bound of the
derivative of a nonpositive function by its value.

## Main results

* `sq_deriv_le_of_nonpos_of_neg_le_deriv_deriv`: `g' ^ 2 ≤ -2 L g` if `g ≤ 0` and `g'' ≥ -L`.
* `sub_le_mul_of_forall_sub_le_add_sqrt_pow`: removal of an error of the order `d ^ (3 / 2)`.
* `convexOn_add_mul_sq_of_hasDerivAt`: the criterion for the convexity of `F x + M x² / 4`.
* `convexOn_of_forall_exists_add_mul_sub_le`: a function with a supporting line at every point is
  convex.
* `StrongConvexOn.add_mul_sq_norm_sub_le_of_isMinOn`: the quadratic growth at a minimizer.
-/

public section

open Filter Topology Set

variable {L M T : ℝ}

/-- **A nonpositive function with a lower bound on the second derivative** satisfies
`g' ^ 2 ≤ -2 L g`. -/
theorem sq_deriv_le_of_nonpos_of_neg_le_deriv_deriv {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hg' : Differentiable ℝ (deriv g)) (h0 : ∀ x, g x ≤ 0) (hL : ∀ x, -L ≤ deriv (deriv g) x)
    (x : ℝ) : deriv g x ^ 2 ≤ -(2 * L * g x) := by
  have hF (y : ℝ) : HasDerivAt (fun y => g y + L / 2 * y ^ 2) (deriv g y + L * y) y :=
    ((hg y).hasDerivAt.fun_add (((hasDerivAt_id y).fun_pow 2).const_mul (L / 2))).congr_deriv (by
      simp only [id]; ring)
  have hF' : deriv (fun y => g y + L / 2 * y ^ 2) = fun y => deriv g y + L * y :=
    funext fun y => (hF y).deriv
  have hconv : ConvexOn ℝ univ fun y => g y + L / 2 * y ^ 2 := by
    refine convexOn_univ_of_deriv2_nonneg (fun y => (hF y).differentiableAt)
      (hF' ▸ hg'.add (by fun_prop)) fun y => ?_
    have h : HasDerivAt (fun y => deriv g y + L * y) (deriv (deriv g) y + L * 1) y :=
      (hg' y).hasDerivAt.fun_add ((hasDerivAt_id y).const_mul L)
    rw [Function.iterate_succ_apply, Function.iterate_one, hF', h.deriv]
    linarith [hL y]
  -- the tangent at `x` is a lower bound
  have h1 (t : ℝ) : g x + deriv g x * t - L / 2 * t ^ 2 ≤ 0 := by
    have h := hconv.neg.le_add_mul_sub_of_hasDerivAt (mem_univ x) (hF x).fun_neg (mem_univ (x + t))
    simp only [Pi.neg_apply, add_sub_cancel_left] at h
    linarith [h0 (x + t)]
  have h2 := discrim_le_zero (a := L / 2) (b := -deriv g x) (c := -g x) fun t => by linarith [h1 t]
  rw [discrim] at h2
  linarith

/-- An error of the order `d ^ (3 / 2)` in the increments of a function can be removed, by a
subdivision of the interval. -/
theorem sub_le_mul_of_forall_sub_le_add_sqrt_pow {φ : ℝ → ℝ} {a b K : ℝ} (hab : a ≤ b)
    (h : ∀ x y, a ≤ x → x ≤ y → y ≤ b → y - x ≤ 1 →
      φ y - φ x ≤ M * (y - x) + K * √(y - x) ^ 3) : φ b - φ a ≤ M * (b - a) := by
  set d := b - a with hd
  have hd0 : 0 ≤ d := sub_nonneg.2 hab
  have h0 : Tendsto (fun n : ℕ => M * d + K * (√d ^ 3 * √((1 : ℝ) / n))) atTop
      (𝓝 (M * d + K * (√d ^ 3 * √0))) :=
    (((Real.continuous_sqrt.tendsto 0).comp tendsto_one_div_atTop_nhds_zero_nat).const_mul
      _).const_mul K |>.const_add _
  rw [Real.sqrt_zero, mul_zero, mul_zero, add_zero] at h0
  refine ge_of_tendsto h0 ?_
  filter_upwards [eventually_ge_atTop ⌈d⌉₊, eventually_gt_atTop 0] with n hn hn0
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hdn : d / n ≤ 1 := (div_le_one hn').2 ((Nat.le_ceil d).trans (Nat.cast_le.2 hn))
  have hstep (i : ℕ) (hi : i ∈ Finset.range n) : φ (a + (i + 1 : ℕ) * (d / n)) -
      φ (a + i * (d / n)) ≤
      M * (d / n) + K * √(d / n) ^ 3 := by
    have e : a + (i + 1 : ℕ) * (d / n) - (a + i * (d / n)) = d / n := by push_cast; ring
    have h1 : 0 ≤ d / n := by positivity
    have h2 : ((i + 1 : ℕ) : ℝ) * (d / n) ≤ d := by
      rw [← mul_div_assoc, div_le_iff₀ hn', mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Finset.mem_range.1 hi)) hd0
    have h3 := h (a + i * (d / n)) (a + (i + 1 : ℕ) * (d / n))
      (le_add_of_nonneg_right (by positivity)) (by linarith) (by linarith) (by rwa [e])
    rwa [e] at h3
  have h1 := Finset.sum_le_sum hstep
  rw [Finset.sum_range_sub fun i : ℕ => φ (a + i * (d / n)), Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_div_cancel₀ _ hn'.ne', Nat.cast_zero, zero_mul, add_zero, hd,
    add_sub_cancel, ← hd] at h1
  refine h1.trans_eq ?_
  have h2 : √(d / n) ^ 3 = √d ^ 3 * (√(1 / n) * (1 / n)) := by
    rw [div_eq_mul_one_div, Real.sqrt_mul hd0, mul_pow, pow_succ √(1 / (n : ℝ)) 2,
      Real.sq_sqrt (by positivity)]
    ring
  rw [h2]
  field_simp

/-- **A function whose derivative is `-ρ / 2`, where `ρ` increases at most with the slope `M`,** is
convex after the addition of `M x² / 4`. -/
theorem convexOn_add_mul_sq_of_hasDerivAt {F ρ : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 T))
    (hF' : ∀ x ∈ Ioo 0 T, HasDerivAt F (-(ρ x) / 2) x)
    (hρ : ∀ x y, 0 ≤ x → x ≤ y → y ≤ T → ρ y - ρ x ≤ M * (y - x)) :
    ConvexOn ℝ (Icc 0 T) fun x => F x + M / 4 * x ^ 2 := by
  have hd (x : ℝ) (hx : x ∈ Ioo 0 T) : HasDerivAt (fun x => F x + M / 4 * x ^ 2)
      (-(ρ x) / 2 + M / 2 * x) x :=
    ((hF' x hx).fun_add (((hasDerivAt_id x).fun_pow 2).const_mul (M / 4))).congr_deriv (by
      simp only [id]; ring)
  refine MonotoneOn.convexOn_of_deriv (convex_Icc 0 T) (hF.add (by fun_prop)) ?_ ?_
  · rw [interior_Icc]
    exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx y hy hxy
    rw [(hd x hx).deriv, (hd y hy).deriv]
    linarith [hρ x y hx.1.le hxy hy.2.le]

/-- A function on an interval that has a supporting line at every point is convex. -/
theorem convexOn_of_forall_exists_add_mul_sub_le {F : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (h : ∀ m ∈ s, ∃ r, ∀ x ∈ s, F m + r * (x - m) ≤ F x) : ConvexOn ℝ s F := by
  refine ⟨hs, fun x hx y hy a b ha hb hab => ?_⟩
  obtain ⟨r, hr⟩ := h _ (hs hx hy ha hb hab)
  simp only [smul_eq_mul] at hr ⊢
  calc F (a * x + b * y) = a * (F (a * x + b * y) + r * (x - (a * x + b * y))) +
        b * (F (a * x + b * y) + r * (y - (a * x + b * y))) := by
        linear_combination (r * (a * x + b * y) - F (a * x + b * y)) * hab
    _ ≤ a * F x + b * F y := add_le_add (mul_le_mul_of_nonneg_left (hr x hx) ha)
        (mul_le_mul_of_nonneg_left (hr y hy) hb)

/-- **Quadratic growth at a minimizer:** if `b` minimizes an `m`-strongly convex function `f` on
`s`, then `f b + m / 2 * ‖y - b‖ ^ 2 ≤ f y` for every `y ∈ s`. -/
theorem StrongConvexOn.add_mul_sq_norm_sub_le_of_isMinOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} {f : E → ℝ} {m : ℝ} (hf : StrongConvexOn s m f) {b y : E}
    (hmin : IsMinOn f s b) (hb : b ∈ s) (hy : y ∈ s) : f b + m / 2 * ‖y - b‖ ^ 2 ≤ f y := by
  have h : Tendsto (fun t : ℝ => f b + (1 - t) * (m / 2 * ‖y - b‖ ^ 2)) (𝓝[>] 0)
      (𝓝 (f b + (1 - 0) * (m / 2 * ‖y - b‖ ^ 2))) :=
    ((show Continuous fun t : ℝ => f b + (1 - t) * (m / 2 * ‖y - b‖ ^ 2) by fun_prop).tendsto
      0).mono_left nhdsWithin_le_nhds
  rw [sub_zero, one_mul] at h
  refine le_of_tendsto h ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht
  have h0 := sub_nonneg.2 ht.2.le
  have h1 := hf.2 hy hb ht.1.le h0 (add_sub_cancel t 1)
  have h2 := hmin (hf.1 hy hb ht.1.le h0 (add_sub_cancel t 1))
  simp only [smul_eq_mul, mem_ofPred_eq] at h1 h2
  refine le_of_mul_le_mul_left ?_ ht.1
  linarith
