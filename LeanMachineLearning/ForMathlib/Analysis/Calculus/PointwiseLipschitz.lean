/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Local Lipschitz bounds with a variable constant

Poincaré inequalities use a locally Lipschitz function `f` and a bound for `‖f'(x)‖`. This file
gives two criteria which produce both from a bound `B x` at each point `x`. No differentiability of
`f` is assumed: `fderiv` is zero where `f` has no derivative.

* `locallyLipschitz_and_norm_fderiv_le_of_norm_sub_le`: the difference `f x - f y` is bounded by
  `L (x, y) ‖x - y‖` with `L` continuous, and `B x = L (x, x)`.
* `locallyLipschitz_and_norm_fderiv_le_of_hasDerivAt_line`: `f` has a derivative of norm at most
  `B x ‖v‖` along every line `t ↦ x + t v`, and `B` is continuous.
-/

public section

open Filter Set
open scoped Topology NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : E → F}

/-- If `‖f x - f y‖ ≤ L (x, y) ‖x - y‖` with a continuous nonnegative `L`, then `f` is locally
Lipschitz and `‖f'(x)‖ ≤ L (x, x)`. -/
theorem locallyLipschitz_and_norm_fderiv_le_of_norm_sub_le {L : E × E → ℝ} (hL : Continuous L)
    (hL0 : ∀ p, 0 ≤ L p) (h : ∀ x y, ‖f x - f y‖ ≤ L (x, y) * ‖x - y‖) :
    LocallyLipschitz f ∧ ∀ x, ‖fderiv ℝ f x‖ ≤ L (x, x) := by
  refine ⟨fun x => ?_, fun x => le_of_forall_pos_le_add fun ε hε => ?_⟩
  · have h1 : ∀ᶠ p in 𝓝 (x, x), L p < L (x, x) + 1 :=
      hL.continuousAt.eventually_lt_const (lt_add_one _)
    rw [nhds_prod_eq] at h1
    obtain ⟨s, hs, hs'⟩ := (𝓝 x).basis_sets.prod_self.eventually_iff.1 h1
    refine ⟨(L (x, x) + 1).toNNReal, s, hs, LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_⟩
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by linarith only [hL0 (x, x)])]
    exact (h a b).trans
      (mul_le_mul_of_nonneg_right (hs' (x := (a, b)) ⟨ha, hb⟩).le (norm_nonneg _))
  · refine norm_fderiv_le_of_lip' ℝ (by linarith only [hL0 (x, x), hε]) ?_
    have h1 : ∀ᶠ y in 𝓝 x, L (y, x) < L (x, x) + ε :=
      (hL.comp (.prodMk_left x)).continuousAt.eventually_lt_const (lt_add_of_pos_right _ hε)
    filter_upwards [h1] with y hy
    exact (h y x).trans (mul_le_mul_of_nonneg_right hy.le (norm_nonneg _))

/-- If at every point `x` the function `f` has a derivative along every line `t ↦ x + t v`, of
norm at most `B x ‖v‖` with `B` continuous, then `f` is locally Lipschitz and `‖f'(x)‖ ≤ B x`. -/
theorem locallyLipschitz_and_norm_fderiv_le_of_hasDerivAt_line {B : E → ℝ} (hB : Continuous B)
    (hB0 : ∀ x, 0 ≤ B x)
    (h : ∀ x v, ∃ d, HasDerivAt (fun t : ℝ => f (x + t • v)) d 0 ∧ ‖d‖ ≤ B x * ‖v‖) :
    LocallyLipschitz f ∧ ∀ x, ‖fderiv ℝ f x‖ ≤ B x := by
  have key (x : E) {ε : ℝ} (hε : 0 < ε) : ∃ r > 0, ∀ a ∈ Metric.ball x r, ∀ b ∈ Metric.ball x r,
      ‖f a - f b‖ ≤ (B x + ε) * ‖a - b‖ := by
    have h1 : ∀ᶠ y in 𝓝 x, B y < B x + ε :=
      hB.continuousAt.eventually_lt_const (lt_add_of_pos_right _ hε)
    obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 h1
    refine ⟨r, hr, fun a ha b hb =>
      (convex_ball x r).norm_sub_le_of_forall_hasDerivAt_line hb ha fun z hz => ?_⟩
    obtain ⟨d, hd, hdb⟩ := h z (a - b)
    exact ⟨d, hd, hdb.trans (mul_le_mul_of_nonneg_right (hr' z hz).le (norm_nonneg _))⟩
  refine ⟨fun x => ?_, fun x => le_of_forall_pos_le_add fun ε hε => ?_⟩
  · obtain ⟨r, hr, hr'⟩ := key x one_pos
    refine ⟨(B x + 1).toNNReal, _, Metric.ball_mem_nhds x hr,
      LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_⟩
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by linarith only [hB0 x])]
    exact hr' a ha b hb
  · obtain ⟨r, hr, hr'⟩ := key x hε
    refine norm_fderiv_le_of_lip' ℝ (by linarith only [hB0 x, hε]) ?_
    filter_upwards [Metric.ball_mem_nhds x hr] with y hy
    exact hr' y hy x (Metric.mem_ball_self hr)
