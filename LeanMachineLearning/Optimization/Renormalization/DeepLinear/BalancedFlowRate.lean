/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.Optimization.Renormalization.DeepLinear.BalancedFlow
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import LeanMachineLearning.ForMathlib.Analysis.Asymptotics.RpowTheta
import LeanMachineLearning.ForMathlib.Analysis.Calculus.RpowDerivBound
public import LeanMachineLearning.Optimization.ConvexOpt.Basic

/-!
# The rate of the loss along the balanced flow

A deep linear network with `n + 1` weight matrices and balanced weights is trained by gradient flow
on a convex loss `f`, see `BalancedFlow`. Suppose that the infimum of `f` over the ball of radius
`R` has the order `R ^ (-q)` for large `R`. Then the loss has the order `t ^ (-(q L / (q L + 2)))`
with `L = n + 1`. So the exponent grows with the depth and tends to `1`.

The infimum over balls enters through two hypotheses. The lower one, with `a > 0`, is
`∀ᶠ R in atTop, ∀ x, ‖x‖ ≤ R → a * R ^ (-q) ≤ f x`. The upper one is
`∀ᶠ R in atTop, ∃ u, ‖u‖ ≤ R ∧ f u ≤ b * R ^ (-q)`.

* `exists_rpow_le_loss`: the lower bound, for every start.
* `exists_loss_le_rpow`: the upper bound, if `∫₀ᵗ ‖z‖ ^ n` tends to infinity.
* `balancedFlow_loss_isTheta_iff`: the rate holds if and only if the loss at some time is smaller
  than `f 0`.
* `balancedFlow_norm_isTheta`: the growth of the solution.
* `ConvexOpt.ForwardGFTrajectory.loss_isTheta`: gradient flow, one layer, every start.

The theorems assume a solution of the balanced flow on `[0, ∞)`. Its existence is proved in
`BalancedFlowExistence`. Its derivation from the gradient flow of the weight matrices is in
`WeightFlow`. The order of the infimum over balls is found in `PowerLawTask` for data with power
laws.
-/

public section

open Set Filter Asymptotics ConvexOpt
open scoped RealInnerProductSpace

namespace NeuralNetwork

/-- A bound for the solutions `x` of a polynomial inequality that is homogeneous in `x` and `Y`. -/
private theorem le_mul_of_pow_div_le {n : ℕ} {x K M Y : ℝ} (hK0 : 0 ≤ K) (hY : 0 < Y)
    (h6 : x ^ (n + 2) / (n + 2) ≤ K * Y ^ (n + 2) + x * (M * Y ^ (n + 1))) :
    x ≤ max 1 ((n + 2) * (K + M)) * Y := by
  by_contra! hlt
  have hx1 : Y < x :=
    (le_mul_of_one_le_left (by positivity) (le_max_left _ _)).trans_lt hlt
  have hx2 : (n + 2) * (K + M) * Y < x :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans_lt hlt
  have hx0 : 0 < x := hY.trans hx1
  have h9 : K * Y ^ (n + 2) ≤ x * (K * Y ^ (n + 1)) := by
    calc K * Y ^ (n + 2) = Y * (K * Y ^ (n + 1)) := by ring
      _ ≤ _ := by gcongr
  have h10 : x ^ (n + 1) ≤ (n + 2) * (K + M) * Y ^ (n + 1) := by
    refine le_of_mul_le_mul_left ?_ hx0
    rw [div_le_iff₀ (by positivity)] at h6
    calc x * x ^ (n + 1) = x ^ (n + 2) := by ring
      _ ≤ (x * (K * Y ^ (n + 1)) + x * (M * Y ^ (n + 1))) * (n + 2) := by
          refine h6.trans ?_
          gcongr
      _ = _ := by ring
  have h11 : (n + 2) * (K + M) * Y ^ (n + 1) < x ^ (n + 1) := by
    calc (n + 2) * (K + M) * Y ^ (n + 1) = (n + 2) * (K + M) * Y * Y ^ n := by ring
      _ < x * Y ^ n := by gcongr
      _ ≤ x * x ^ n := by gcongr
      _ = _ := by ring
  exact h11.not_ge h10

private theorem pow_mul_rpow_one_div_rpow_neg {C x : ℝ} (hC : 0 ≤ C) (hx : 0 ≤ x) (q m : ℝ)
    (n : ℕ) :
    ((C * x ^ (1 / m)) ^ (n + 1)) ^ (-q) =
      C ^ (-(q * (n + 1))) * x ^ (-(q * (n + 1) / m)) := by
  have h1 : ((C * x ^ (1 / m)) ^ (n + 1)) ^ (-q) = (C * x ^ (1 / m)) ^ (-(q * (n + 1))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    push_cast
    ring_nf
  rw [h1, Real.mul_rpow hC (by positivity), ← Real.rpow_mul hx]
  ring_nf

section Profile
variable {E : Type*} [Norm E] {f : E → ℝ} {a b q : ℝ}

/-- If the infimum of `f` over balls has a positive lower bound of power type, `f` is positive. -/
theorem pos_of_eventually_le_on_ball (ha : 0 < a)
    (hf : ∀ᶠ R in atTop, ∀ x, ‖x‖ ≤ R → a * R ^ (-q) ≤ f x) (x : E) : 0 < f x := by
  obtain ⟨R, h1, h2, h3⟩ := (hf.and ((eventually_ge_atTop ‖x‖).and (eventually_gt_atTop 0))).exists
  exact (by positivity : 0 < a * R ^ (-q)).trans_le (h1 x h2)

/-- Points of a ball whose radius is adapted to the time `s` in the energy inequality. -/
theorem exists_norm_le_and_mul_le (hq : 0 ≤ q) (n : ℕ)
    (hf : ∀ᶠ R in atTop, ∃ u, ‖u‖ ≤ R ∧ f u ≤ b * R ^ (-q)) :
    ∃ M ≥ 1, ∀ s ≥ 0, ∃ u, ‖u‖ ≤ M * (1 + s) ^ ((n + 1) / (q * (n + 1) + n + 2)) ∧
      s * f u ≤ |b| * (1 + s) ^ ((n + 2) / (q * (n + 1) + n + 2)) := by
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 hf
  refine ⟨max R₀ 1, le_max_right _ _, fun s hs => ?_⟩
  have hk : 0 < q * (n + 1) + n + 2 := by positivity
  have hs1 : 1 ≤ 1 + s := by linarith
  have hM : 1 ≤ max R₀ 1 := le_max_right _ _
  have hpow : 1 ≤ (1 + s) ^ ((n + 1) / (q * (n + 1) + n + 2)) :=
    Real.one_le_rpow hs1 (by positivity)
  obtain ⟨u, hu, hfu⟩ := hR₀ (max R₀ 1 * (1 + s) ^ ((n + 1) / (q * (n + 1) + n + 2)))
    ((le_max_left _ _).trans (le_mul_of_one_le_right (by positivity) hpow))
  refine ⟨u, hu, ?_⟩
  have h1 : (max R₀ 1 * (1 + s) ^ ((n + 1) / (q * (n + 1) + n + 2))) ^ (-q) ≤
      (1 + s) ^ (-(q * (n + 1) / (q * (n + 1) + n + 2))) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
    refine (mul_le_of_le_one_left (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hM (by linarith))).trans_eq ?_
    congr 1
    ring
  have h2 : (1 + s) * (1 + s) ^ (-(q * (n + 1) / (q * (n + 1) + n + 2))) =
      (1 + s) ^ ((n + 2) / (q * (n + 1) + n + 2)) := by
    rw [← Real.rpow_one_add' (by positivity)]
    · congr 1
      field_simp
      ring
    · field_simp
      ring_nf
      positivity
  calc s * f u ≤ s * (|b| * (1 + s) ^ (-(q * (n + 1) / (q * (n + 1) + n + 2)))) := by
        gcongr
        refine hfu.trans ?_
        gcongr
        exact le_abs_self b
    _ ≤ (1 + s) * (|b| * (1 + s) ^ (-(q * (n + 1) / (q * (n + 1) + n + 2)))) := by
        gcongr
        linarith
    _ = _ := by rw [← h2]; ring
end Profile

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {n : ℕ} {z : ℝ → E} {a b q : ℝ}

section Flow
variable (hf : Differentiable ℝ f) (hconv : IsConvex f) (hzc : ContinuousOn z (Ici 0))
  (hz : ∀ t > 0, HasDerivAt z (-(‖z t‖ ^ n • gradient f (‖z t‖ ^ n • z t))) t)
include hf hconv hzc hz

/-- With `S = ∫₀ᵀ ‖z‖ ^ n`, the product of `S` and the loss is at most of order
`(1 + S) ^ ((n + 2) / (q (n + 1) + n + 2))`, if the infimum of `f` over the ball of radius `R` is at
most of order `R ^ (-q)`. -/
theorem exists_integral_mul_loss_le (hq : 0 ≤ q)
    (hb : ∀ᶠ R in atTop, ∃ u, ‖u‖ ≤ R ∧ f u ≤ b * R ^ (-q)) :
    ∃ C > 0, ∀ T ≥ 0, (∫ s in (0 : ℝ)..T, ‖z s‖ ^ n) * f (‖z T‖ ^ n • z T) ≤
      C * (1 + ∫ s in (0 : ℝ)..T, ‖z s‖ ^ n) ^ ((n + 2) / (q * (n + 1) + n + 2)) := by
  obtain ⟨M, hM, h⟩ := exists_norm_le_and_mul_le hq n hb
  refine ⟨|b| + ‖z 0‖ ^ (n + 2) / (n + 2) +
    (n + 1) / (n + 2) * M ^ ((n + 2 : ℝ) / (n + 1)) + ‖z 0‖ * M + 1, by positivity, fun T hT => ?_⟩
  have hS : 0 ≤ ∫ s in (0 : ℝ)..T, ‖z s‖ ^ n :=
    intervalIntegral.integral_nonneg hT fun s _ => by positivity
  obtain ⟨u, hu, hfu⟩ := h _ hS
  have hE := balancedFlow_convergence hf hconv hzc hz u hT
  generalize (∫ s in (0 : ℝ)..T, ‖z s‖ ^ n) = S at *
  have hk : 0 < q * (n + 1) + n + 2 := by positivity
  have hS1 : 1 ≤ 1 + S := by linarith
  have h1 : 1 ≤ (1 + S) ^ ((n + 2) / (q * (n + 1) + n + 2)) := Real.one_le_rpow hS1 (by positivity)
  have h2 : ‖u‖ ^ ((n + 2 : ℝ) / (n + 1)) ≤
      M ^ ((n + 2 : ℝ) / (n + 1)) * (1 + S) ^ ((n + 2) / (q * (n + 1) + n + 2)) := by
    refine (Real.rpow_le_rpow (norm_nonneg u) hu (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
    congr 2
    field_simp
  have h3 : -⟪z 0, u⟫ ≤ ‖z 0‖ * (M * (1 + S) ^ ((n + 2) / (q * (n + 1) + n + 2))) := by
    refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    refine mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      (norm_nonneg _)
    exact Real.rpow_le_rpow_of_exponent_le hS1 (by gcongr; norm_num)
  have h4 : (n + 1) / (n + 2) * ‖u‖ ^ ((n + 2 : ℝ) / (n + 1)) ≤ (n + 1) / (n + 2) *
      (M ^ ((n + 2 : ℝ) / (n + 1)) * (1 + S) ^ ((n + 2) / (q * (n + 1) + n + 2))) := by
    gcongr
  have h5 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ‖z 0‖ ^ (n + 2) / (n + 2 : ℝ))
  linarith

/-- The norm of the balanced flow is at most of order `(1 + S) ^ (1 / (q (n + 1) + n + 2))` with
`S = ∫₀ᵀ ‖z‖ ^ n`. -/
theorem exists_norm_balancedFlow_le (hq : 0 ≤ q) (h0 : ∀ x, 0 ≤ f x)
    (hb : ∀ᶠ R in atTop, ∃ u, ‖u‖ ≤ R ∧ f u ≤ b * R ^ (-q)) :
    ∃ C > 0, ∀ T ≥ 0, ‖z T‖ ≤
      C * (1 + ∫ s in (0 : ℝ)..T, ‖z s‖ ^ n) ^ (1 / (q * (n + 1) + n + 2)) := by
  obtain ⟨M, hM, h⟩ := exists_norm_le_and_mul_le hq n hb
  obtain ⟨K, hK⟩ : ∃ K, K = |b| + ‖z 0‖ ^ (n + 2) / (n + 2) + ‖z 0‖ * M := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨max 1 ((n + 2) * (K + M)), by positivity, fun T hT => ?_⟩
  have hS : 0 ≤ ∫ s in (0 : ℝ)..T, ‖z s‖ ^ n :=
    intervalIntegral.integral_nonneg hT fun s _ => by positivity
  obtain ⟨u, hu, hfu⟩ := h _ hS
  have hE := balancedFlow_energy_le hf hconv hzc hz u hT
  have hF := mul_nonneg hS (h0 (‖z T‖ ^ n • z T))
  generalize (∫ s in (0 : ℝ)..T, ‖z s‖ ^ n) = S at *
  have hk : 0 < q * (n + 1) + n + 2 := by positivity
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (1 + S) ^ (1 / (q * (n + 1) + n + 2)) := ⟨_, rfl⟩
  have hY1 : 1 ≤ Y := hY ▸ Real.one_le_rpow (by linarith) (by positivity)
  have hYpow (m : ℕ) : (1 + S) ^ (m / (q * (n + 1) + n + 2)) = Y ^ m := by
    rw [hY, ← Real.rpow_mul_natCast (by positivity)]
    congr 1
    ring
  have h1 := hYpow (n + 1)
  have h2 := hYpow (n + 2)
  push_cast at h1 h2
  rw [h1] at hu
  rw [h2] at hfu
  rw [← hY]
  have h3 : ⟪z T, u⟫ ≤ ‖z T‖ * (M * Y ^ (n + 1)) := (real_inner_le_norm _ _).trans (by gcongr)
  have h4 : -⟪z 0, u⟫ ≤ ‖z 0‖ * (M * Y ^ (n + 1)) :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans (by gcongr))
  have h5 : Y ^ (n + 1) ≤ Y ^ (n + 2) := pow_le_pow_right₀ hY1 (by lia)
  have h6 : ‖z T‖ ^ (n + 2) / (n + 2) ≤ K * Y ^ (n + 2) + ‖z T‖ * (M * Y ^ (n + 1)) := by
    have h7 := mul_le_mul_of_nonneg_left (one_le_pow₀ hY1 : 1 ≤ Y ^ (n + 2))
      (by positivity : 0 ≤ ‖z 0‖ ^ (n + 2) / (n + 2 : ℝ))
    have h8 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ ‖z 0‖ * M)
    rw [hK]
    linarith
  exact le_mul_of_pow_div_le hK0 (by linarith) h6

omit hconv in
/-- If the loss at some time is smaller than `f 0`, the time `∫₀ᵀ ‖z‖ ^ n` tends to infinity: the
flow stays away from `0`. No convexity is needed. -/
theorem tendsto_integral_norm_pow_atTop {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (h0 : f (‖z t₀‖ ^ n • z t₀) < f 0) :
    Tendsto (fun T => ∫ s in (0 : ℝ)..T, ‖z s‖ ^ n) atTop atTop := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (hf.continuous.continuousAt.eventually (lt_mem_nhds h0))
  have hlow (t : ℝ) (ht : t₀ ≤ t) : min 1 ε ≤ ‖z t‖ ^ n := by
    have h1 : ε ≤ ‖z t‖ ^ (n + 1) := by
      by_contra! h
      have h2 := hball (y := ‖z t‖ ^ n • z t) (by simpa [norm_smul, ← pow_succ] using h)
      exact h2.not_ge (antitoneOn_comp_balancedFlow hf hzc hz ht₀ (ht₀.trans ht) ht)
    rcases le_total 1 ‖z t‖ with h | h
    · exact (min_le_left _ _).trans (one_le_pow₀ h)
    · exact (min_le_right _ _).trans (h1.trans (pow_le_pow_of_le_one (norm_nonneg _) h (by lia)))
  obtain ⟨a, ha⟩ : ∃ a, a = max t₀ 1 := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have hd (t : ℝ) (ht : a ≤ t) := hasDerivAt_integral_norm_pow (n := n) hzc (ha0.trans_le ht)
  have hlin := (tendsto_atTop_add_const_right atTop (-a) tendsto_id).const_mul_atTop
    (lt_min one_pos hε)
  refine tendsto_atTop_mono' _ ?_
    (tendsto_atTop_add_const_right _ (∫ s in (0 : ℝ)..a, ‖z s‖ ^ n) hlin)
  filter_upwards [eventually_ge_atTop a] with t ht
  have h := (convex_Ici a).mul_sub_le_image_sub_of_le_deriv (C := min 1 ε)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      rw [(hd s (interior_subset hs)).deriv]
      exact hlow s ((le_max_left _ _).trans (ha ▸ interior_subset hs)))
    a self_mem_Ici t ht ht
  simp only [id_eq]
  linarith

/-- Upper bound for the growth of `∫₀ᵗ ‖z‖ ^ n` in `t`. -/
theorem exists_one_add_integral_rpow_le (hq : 0 ≤ q) (h0 : ∀ x, 0 ≤ f x)
    (hb : ∀ᶠ R in atTop, ∃ u, ‖u‖ ≤ R ∧ f u ≤ b * R ^ (-q)) :
    ∃ C > 0, ∀ t ≥ 1, (1 + ∫ s in (0 : ℝ)..t, ‖z s‖ ^ n) ^
      ((q * (n + 1) + 2) / (q * (n + 1) + n + 2)) ≤ C * t := by
  obtain ⟨C, hC, hnorm⟩ := exists_norm_balancedFlow_le hf hconv hzc hz hq h0 hb
  have hk : 0 < q * (n + 1) + n + 2 := by positivity
  have hS (t : ℝ) (ht : 0 ≤ t) : 0 ≤ ∫ s in (0 : ℝ)..t, ‖z s‖ ^ n :=
    intervalIntegral.integral_nonneg ht fun s _ => by positivity
  have hd (t : ℝ) (ht : 1 ≤ t) :=
    (hasDerivAt_integral_norm_pow (n := n) hzc (zero_lt_one.trans_le ht)).const_add 1
  obtain ⟨p, hp⟩ : ∃ p, p = (q * (n + 1) + 2) / (q * (n + 1) + n + 2) := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; positivity
  have hp1 : 1 / (q * (n + 1) + n + 2) * n = 1 - p := by
    rw [hp]
    field_simp
    ring
  have hy1 : 0 < 1 + ∫ s in (0 : ℝ)..1, ‖z s‖ ^ n := by linarith [hS 1 zero_le_one]
  refine ⟨(1 + ∫ s in (0 : ℝ)..1, ‖z s‖ ^ n) ^ p + p * C ^ n, by positivity, fun t ht => ?_⟩
  rw [← hp]
  have h := rpow_le_of_hasDerivAt_le_rpow (c := C ^ n) hp0.le ht
    (fun s hs => (hd s hs.1).continuousAt.continuousWithinAt) (fun s hs => hd s hs.1.le)
    (fun s hs => by linarith [hS s (zero_le_one.trans hs.1)]) fun s hs => by
      have hs0 : 0 ≤ s := zero_le_one.trans hs.1.le
      have hs1 := hS s hs0
      refine (pow_le_pow_left₀ (norm_nonneg _) (hnorm s hs0) n).trans_eq ?_
      rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), hp1]
  have h1 : 0 ≤ (1 + ∫ s in (0 : ℝ)..1, ‖z s‖ ^ n) ^ p := by positivity
  have h2 : 0 ≤ p * C ^ n := by positivity
  nlinarith

/-- The norm of the balanced flow is at most of order `t ^ (1 / (q (n + 1) + 2))`. -/
theorem exists_norm_balancedFlow_le_rpow (hq : 0 ≤ q) (h0 : ∀ x, 0 ≤ f x)
    (hb : ∀ᶠ R in atTop, ∃ u, ‖u‖ ≤ R ∧ f u ≤ b * R ^ (-q)) :
    ∃ C > 0, ∀ t ≥ 1, ‖z t‖ ≤ C * t ^ (1 / (q * (n + 1) + 2)) := by
  obtain ⟨C, hC, hnorm⟩ := exists_norm_balancedFlow_le hf hconv hzc hz hq h0 hb
  obtain ⟨D, hD, hclock⟩ := exists_one_add_integral_rpow_le hf hconv hzc hz hq h0 hb
  refine ⟨C * D ^ (1 / (q * (n + 1) + 2)), by positivity, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hS : 0 ≤ ∫ s in (0 : ℝ)..t, ‖z s‖ ^ n :=
    intervalIntegral.integral_nonneg ht0 fun s _ => by positivity
  refine (hnorm t ht0).trans ?_
  rw [mul_assoc, ← Real.mul_rpow hD.le ht0]
  gcongr
  refine le_of_eq_of_le ?_ (Real.rpow_le_rpow (by positivity) (hclock t ht) (by positivity))
  rw [← Real.rpow_mul (by positivity)]
  congr 1
  field_simp

/-- **Lower bound for the loss of the balanced flow.** If the infimum of `f` over the ball of radius
`R` has the order `R ^ (-q)`, the loss of a network with `n + 1` layers is at least of order
`t ^ (-(q (n + 1) / (q (n + 1) + 2)))`. There is no condition on the start. -/
theorem exists_rpow_le_loss (hq : 0 ≤ q) (ha0 : 0 < a)
    (ha : ∀ᶠ R in atTop, ∀ x, ‖x‖ ≤ R → a * R ^ (-q) ≤ f x)
    (hb : ∀ᶠ R in atTop, ∃ u, ‖u‖ ≤ R ∧ f u ≤ b * R ^ (-q)) :
    ∃ c > 0, ∀ᶠ t in atTop,
      c * t ^ (-(q * (n + 1) / (q * (n + 1) + 2))) ≤ f (‖z t‖ ^ n • z t) := by
  obtain ⟨C, hC, hnorm⟩ := exists_norm_balancedFlow_le_rpow hf hconv hzc hz hq
    (fun x => (pos_of_eventually_le_on_ball ha0 ha x).le) hb
  have hR : Tendsto (fun t : ℝ => (C * t ^ (1 / (q * (n + 1) + 2))) ^ (n + 1)) atTop atTop :=
    (tendsto_pow_atTop n.succ_ne_zero).comp
      ((tendsto_rpow_atTop (by positivity)).const_mul_atTop hC)
  refine ⟨a * C ^ (-(q * (n + 1))), by positivity, ?_⟩
  filter_upwards [hR.eventually ha, eventually_ge_atTop 1] with t ht ht1
  have ht0 : 0 ≤ t := zero_le_one.trans ht1
  refine le_of_eq_of_le ?_ (ht (‖z t‖ ^ n • z t) ?_)
  · rw [pow_mul_rpow_one_div_rpow_neg hC.le ht0, mul_assoc]
  · rw [norm_smul, norm_pow, norm_norm, ← pow_succ]
    gcongr
    exact hnorm t ht1

/-- The loss is at most of order `(1 + S) ^ (-(q (n + 1) / (q (n + 1) + n + 2)))` with `S = ∫₀ᵗ ‖z‖
^ n`, if `S` tends to infinity. Only an upper bound for the infimum of `f` over balls is needed. -/
theorem exists_eventually_loss_le_clock (hq : 0 ≤ q)
    (hb : ∀ᶠ R in atTop, ∃ u, ‖u‖ ≤ R ∧ f u ≤ b * R ^ (-q))
    (hS : Tendsto (fun T => ∫ s in (0 : ℝ)..T, ‖z s‖ ^ n) atTop atTop) :
    ∃ C > 0, ∀ᶠ t in atTop, f (‖z t‖ ^ n • z t) ≤
      C * (1 + ∫ s in (0 : ℝ)..t, ‖z s‖ ^ n) ^ (-(q * (n + 1) / (q * (n + 1) + n + 2))) := by
  obtain ⟨C, hC, h⟩ := exists_integral_mul_loss_le hf hconv hzc hz hq hb
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [hS.eventually_ge_atTop 1, eventually_ge_atTop 0] with t h1 ht
  have h2 := h t ht
  generalize (∫ s in (0 : ℝ)..t, ‖z s‖ ^ n) = S at *
  have hk : 0 < q * (n + 1) + n + 2 := by positivity
  have h3 : (1 + S) ^ ((n + 2) / (q * (n + 1) + n + 2)) =
      (1 + S) * (1 + S) ^ (-(q * (n + 1) / (q * (n + 1) + n + 2))) := by
    rw [← Real.rpow_one_add' (by positivity)]
    · congr 1
      field_simp
      ring
    · field_simp
      ring_nf
      positivity
  rw [h3] at h2
  refine le_of_mul_le_mul_left (h2.trans ?_) (by positivity : 0 < S)
  calc C * ((1 + S) * (1 + S) ^ (-(q * (n + 1) / (q * (n + 1) + n + 2)))) ≤
      C * ((2 * S) * (1 + S) ^ (-(q * (n + 1) / (q * (n + 1) + n + 2)))) := by
        gcongr
        linarith
    _ = _ := by ring

/-- The norm of the balanced flow is at least of order `(1 + S) ^ (1 / (q (n + 1) + n + 2))` with
`S = ∫₀ᵗ ‖z‖ ^ n`, if `S` tends to infinity: a small loss needs a large predictor. -/
theorem exists_eventually_clock_le_norm (hq : 0 < q) (ha0 : 0 < a)
    (ha : ∀ᶠ R in atTop, ∀ x, ‖x‖ ≤ R → a * R ^ (-q) ≤ f x)
    (hb : ∀ᶠ R in atTop, ∃ u, ‖u‖ ≤ R ∧ f u ≤ b * R ^ (-q))
    (hS : Tendsto (fun T => ∫ s in (0 : ℝ)..T, ‖z s‖ ^ n) atTop atTop) :
    ∃ c > 0, ∀ᶠ t in atTop,
      c * (1 + ∫ s in (0 : ℝ)..t, ‖z s‖ ^ n) ^ (1 / (q * (n + 1) + n + 2)) ≤ ‖z t‖ := by
  obtain ⟨C, hC, h⟩ := exists_eventually_loss_le_clock hf hconv hzc hz hq.le hb hS
  obtain ⟨c, hc0, hc⟩ : ∃ c > 0, a * c ^ (-(q * (n + 1))) = 2 * C := by
    refine ⟨(2 * C / a) ^ (-(q * (n + 1)))⁻¹, by positivity, ?_⟩
    rw [Real.rpow_inv_rpow (by positivity) (neg_ne_zero.2 (by positivity))]
    field_simp
  have hk : 0 < q * (n + 1) + n + 2 := by positivity
  have hR : Tendsto (fun t => (c * (1 + ∫ s in (0 : ℝ)..t, ‖z s‖ ^ n) ^
      (1 / (q * (n + 1) + n + 2))) ^ (n + 1)) atTop atTop :=
    (tendsto_pow_atTop n.succ_ne_zero).comp (((tendsto_rpow_atTop (by positivity)).comp
      (tendsto_atTop_add_const_left _ 1 hS)).const_mul_atTop hc0)
  refine ⟨c, hc0, ?_⟩
  filter_upwards [h, hR.eventually ha, hS.eventually_ge_atTop 0] with t h1 h2 h3
  generalize (∫ s in (0 : ℝ)..t, ‖z s‖ ^ n) = S at *
  by_contra! hlt
  have h4 := h2 (‖z t‖ ^ n • z t) (by
    rw [norm_smul, norm_pow, norm_norm, ← pow_succ]
    gcongr)
  have h5 : a * ((c * (1 + S) ^ (1 / (q * (n + 1) + n + 2))) ^ (n + 1)) ^ (-q) =
      2 * C * (1 + S) ^ (-(q * (n + 1) / (q * (n + 1) + n + 2))) := by
    rw [← hc, pow_mul_rpow_one_div_rpow_neg hc0.le (by positivity), mul_assoc]
  rw [h5] at h4
  have h6 : 0 < C * (1 + S) ^ (-(q * (n + 1) / (q * (n + 1) + n + 2))) := by positivity
  linarith

/-- Lower bound for the growth of `∫₀ᵗ ‖z‖ ^ n` in `t`, if this integral tends to infinity. -/
theorem exists_eventually_le_one_add_integral_rpow (hq : 0 < q) (ha0 : 0 < a)
    (ha : ∀ᶠ R in atTop, ∀ x, ‖x‖ ≤ R → a * R ^ (-q) ≤ f x)
    (hb : ∀ᶠ R in atTop, ∃ u, ‖u‖ ≤ R ∧ f u ≤ b * R ^ (-q))
    (hS : Tendsto (fun T => ∫ s in (0 : ℝ)..T, ‖z s‖ ^ n) atTop atTop) :
    ∃ c > 0, ∀ᶠ t in atTop, c * t ≤ (1 + ∫ s in (0 : ℝ)..t, ‖z s‖ ^ n) ^
      ((q * (n + 1) + 2) / (q * (n + 1) + n + 2)) := by
  obtain ⟨C, hC, h⟩ := exists_eventually_clock_le_norm hf hconv hzc hz hq ha0 ha hb hS
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 (h.and (hS.eventually_ge_atTop 0))
  obtain ⟨t₂, h12, h2⟩ : ∃ t₂, t₁ ≤ t₂ ∧ 0 < t₂ := ⟨max t₁ 1, le_max_left _ _, by positivity⟩
  have hk : 0 < q * (n + 1) + n + 2 := by positivity
  have hd (t : ℝ) (ht : t₂ ≤ t) :=
    (hasDerivAt_integral_norm_pow (n := n) hzc (h2.trans_le ht)).const_add 1
  obtain ⟨p, hp⟩ : ∃ p, p = (q * (n + 1) + 2) / (q * (n + 1) + n + 2) := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; positivity
  have hp1 : 1 / (q * (n + 1) + n + 2) * n = 1 - p := by
    rw [hp]
    field_simp
    ring
  refine ⟨p * C ^ n / 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * t₂)] with t ht
  rw [← hp]
  have h := le_rpow_of_rpow_le_hasDerivAt (c := C ^ n) hp0.le (by linarith : t₂ ≤ t)
    (fun s hs => (hd s hs.1).continuousAt.continuousWithinAt) (fun s hs => hd s hs.1.le)
    (fun s hs => by linarith [(ht₁ s (h12.trans hs.1)).2]) fun s hs => by
      obtain ⟨h3, h4⟩ := ht₁ s (h12.trans hs.1.le)
      refine le_of_eq_of_le ?_ (pow_le_pow_left₀ (by positivity) h3 n)
      rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), hp1]
  have h3 : 0 ≤ (1 + ∫ s in (0 : ℝ)..t₂, ‖z s‖ ^ n) ^ p :=
    Real.rpow_nonneg (by linarith [(ht₁ t₂ h12).2]) _
  have h4 : 0 < p * C ^ n := by positivity
  nlinarith

/-- **Upper bound for the loss of the balanced flow**, if `∫₀ᵗ ‖z‖ ^ n` tends to infinity. By
`tendsto_integral_norm_pow_atTop` this holds if the loss at some time is smaller than `f 0`. -/
theorem exists_loss_le_rpow (hq : 0 < q) (ha0 : 0 < a)
    (ha : ∀ᶠ R in atTop, ∀ x, ‖x‖ ≤ R → a * R ^ (-q) ≤ f x)
    (hb : ∀ᶠ R in atTop, ∃ u, ‖u‖ ≤ R ∧ f u ≤ b * R ^ (-q))
    (hS : Tendsto (fun T => ∫ s in (0 : ℝ)..T, ‖z s‖ ^ n) atTop atTop) :
    ∃ C > 0, ∀ᶠ t in atTop,
      f (‖z t‖ ^ n • z t) ≤ C * t ^ (-(q * (n + 1) / (q * (n + 1) + 2))) := by
  obtain ⟨C, hC, h⟩ := exists_eventually_loss_le_clock hf hconv hzc hz hq.le hb hS
  obtain ⟨c, hc, h'⟩ := exists_eventually_le_one_add_integral_rpow hf hconv hzc hz hq ha0 ha hb hS
  refine ⟨C * c ^ (-(q * (n + 1) / (q * (n + 1) + 2))), by positivity, ?_⟩
  filter_upwards [h, h', eventually_gt_atTop 0, hS.eventually_ge_atTop 0] with t h1 h2 ht h3
  have hk : 0 < q * (n + 1) + n + 2 := by positivity
  refine h1.trans ?_
  rw [mul_assoc, ← Real.mul_rpow hc.le ht.le]
  gcongr
  refine le_of_eq_of_le ?_ (Real.rpow_le_rpow_of_nonpos (by positivity) h2
    (neg_nonpos.2 (by positivity)))
  rw [← Real.rpow_mul (by positivity)]
  congr 1
  field_simp

/-- **The rate of the loss.** If the infimum of the convex loss `f` over the ball of radius `R` has
the order `R ^ (-q)` and `∫₀ᵗ ‖z‖ ^ n` tends to infinity, the loss of a balanced network with `n +
1` layers has the exact order `t ^ (-(q (n + 1) / (q (n + 1) + 2)))`. -/
theorem balancedFlow_loss_isTheta (hq : 0 < q) (ha0 : 0 < a)
    (ha : ∀ᶠ R in atTop, ∀ x, ‖x‖ ≤ R → a * R ^ (-q) ≤ f x)
    (hb : ∀ᶠ R in atTop, ∃ u, ‖u‖ ≤ R ∧ f u ≤ b * R ^ (-q))
    (hS : Tendsto (fun T => ∫ s in (0 : ℝ)..T, ‖z s‖ ^ n) atTop atTop) :
    (fun t => f (‖z t‖ ^ n • z t)) =Θ[atTop]
      fun t => t ^ (-(q * (n + 1) / (q * (n + 1) + 2))) := by
  obtain ⟨c, hc, h1⟩ := exists_rpow_le_loss hf hconv hzc hz hq.le ha0 ha hb
  obtain ⟨C, -, h2⟩ := exists_loss_le_rpow hf hconv hzc hz hq ha0 ha hb hS
  refine isTheta_of_eventually_le_mul (C := C) hc ?_
  filter_upwards [h1, h2, eventually_ge_atTop 0] with t h1 h2 ht
  exact ⟨by positivity, h1, h2⟩

/-- **The rate of the loss and the starts for which it holds.** If the infimum of the convex loss
`f` over the ball of radius `R` has the order `R ^ (-q)`, then the loss of a balanced network with
`n + 1` layers has the exact order `t ^ (-(q (n + 1) / (q (n + 1) + 2)))` if and only if the loss
at some time is smaller than `f 0`, the loss of the zero predictor. -/
theorem balancedFlow_loss_isTheta_iff (hq : 0 < q) (ha0 : 0 < a)
    (ha : ∀ᶠ R in atTop, ∀ x, ‖x‖ ≤ R → a * R ^ (-q) ≤ f x)
    (hb : ∀ᶠ R in atTop, ∃ u, ‖u‖ ≤ R ∧ f u ≤ b * R ^ (-q)) :
    (fun t => f (‖z t‖ ^ n • z t)) =Θ[atTop]
      (fun t => t ^ (-(q * (n + 1) / (q * (n + 1) + 2)))) ↔
        ∃ t₀ ≥ 0, f (‖z t₀‖ ^ n • z t₀) < f 0 := by
  refine ⟨fun h => ?_, fun ⟨t₀, ht₀, h0⟩ =>
    balancedFlow_loss_isTheta hf hconv hzc hz hq ha0 ha hb
      (tendsto_integral_norm_pow_atTop hf hzc hz ht₀ h0)⟩
  have hlim := h.1.trans_tendsto (tendsto_rpow_neg_atTop (by positivity))
  obtain ⟨t, h1, h2⟩ := ((hlim.eventually (gt_mem_nhds (pos_of_eventually_le_on_ball ha0 ha 0))).and
    (eventually_ge_atTop 0)).exists
  exact ⟨t, h2, h1⟩

/-- Under the assumptions of `balancedFlow_loss_isTheta` the norm of the balanced flow has the exact
order `t ^ (1 / (q (n + 1) + 2))`. The predictor `‖z‖ ^ n • z` has the norm `‖z‖ ^ (n + 1)`. -/
theorem balancedFlow_norm_isTheta (hq : 0 < q) (ha0 : 0 < a)
    (ha : ∀ᶠ R in atTop, ∀ x, ‖x‖ ≤ R → a * R ^ (-q) ≤ f x)
    (hb : ∀ᶠ R in atTop, ∃ u, ‖u‖ ≤ R ∧ f u ≤ b * R ^ (-q))
    (hS : Tendsto (fun T => ∫ s in (0 : ℝ)..T, ‖z s‖ ^ n) atTop atTop) :
    (fun t => ‖z t‖) =Θ[atTop] fun t => t ^ (1 / (q * (n + 1) + 2)) := by
  obtain ⟨C, hC, h1⟩ := exists_norm_balancedFlow_le_rpow hf hconv hzc hz hq.le
    (fun x => (pos_of_eventually_le_on_ball ha0 ha x).le) hb
  obtain ⟨c, hc, h2⟩ := exists_eventually_clock_le_norm hf hconv hzc hz hq ha0 ha hb hS
  obtain ⟨d, hd, h3⟩ := exists_eventually_le_one_add_integral_rpow hf hconv hzc hz hq ha0 ha hb hS
  refine isTheta_of_eventually_le_mul (c := c * d ^ (1 / (q * (n + 1) + 2))) (C := C)
    (by positivity) ?_
  filter_upwards [h2, h3, eventually_ge_atTop 1, hS.eventually_ge_atTop 0] with t h2 h3 ht hS0
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hk : 0 < q * (n + 1) + n + 2 := by positivity
  refine ⟨by positivity, le_trans ?_ h2, h1 t ht⟩
  rw [mul_assoc, ← Real.mul_rpow hd.le ht0]
  gcongr
  refine (Real.rpow_le_rpow (by positivity) h3 (by positivity)).trans_eq ?_
  rw [← Real.rpow_mul (by positivity)]
  congr 1
  field_simp
end Flow

/-- **One layer: the rate of gradient flow for a convex loss without a condition on the start.** If
the infimum of `f` over the ball of radius `R` has the order `R ^ (-q)`, the loss along gradient
flow has the exact order `t ^ (-(q / (q + 2)))`. -/
theorem _root_.ConvexOpt.ForwardGFTrajectory.loss_isTheta {w : ℝ → E} {w₀ : E}
    (hw : ForwardGFTrajectory f w₀ w) (hf : Differentiable ℝ f) (hconv : IsConvex f) (hq : 0 < q)
    (ha0 : 0 < a) (ha : ∀ᶠ R in atTop, ∀ x, ‖x‖ ≤ R → a * R ^ (-q) ≤ f x)
    (hb : ∀ᶠ R in atTop, ∃ u, ‖u‖ ≤ R ∧ f u ≤ b * R ^ (-q)) :
    (fun t => f (w t)) =Θ[atTop] fun t => t ^ (-(q / (q + 2))) := by
  simpa using balancedFlow_loss_isTheta (n := 0) hf hconv hw.continuousOn
    (by simpa using hw.ode) hq ha0 ha hb (tendsto_id.congr fun T => by simp)

end NeuralNetwork
