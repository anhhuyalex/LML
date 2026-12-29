/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.Optimization.Renormalization.DeepLinear.BalancedFlow
import LeanMachineLearning.ForMathlib.Analysis.Calculus.ForwardFlow
import LeanMachineLearning.ForMathlib.Analysis.Normed.LocallyLipschitzAlgebra
import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Existence and uniqueness of the balanced flow

The balanced flow `z' = -(‖z‖ ^ n • ∇f (‖z‖ ^ n • z))` of `BalancedFlow` describes the training of
a deep linear network with `n + 1` weight matrices and balanced weights. If the gradient of `f` is
Lipschitz on every ball, then so is the vector field. A loss that is bounded below gives a bound for
the norm of a solution on a bounded time interval. So the flow exists for all times.

* `exists_balancedFlow`: a solution on `[0, ∞)` for every start, jointly continuous in the start and
  the time.
* `balancedFlow_unique`: two solutions with the same start agree on `[0, ∞)`.
-/

public section

open Set Filter ConvexOpt
open scoped RealInnerProductSpace

namespace NeuralNetwork

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `u` is Lipschitz on every ball, so is `x ↦ ‖x‖ ^ n • u x`. -/
private theorem exists_norm_pow_smul_sub_le {u : E → E}
    (hu : ∀ A : ℝ, ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : E, ‖x‖ ≤ A → ‖y‖ ≤ A → ‖u x - u y‖ ≤ K * ‖x - y‖)
    (n : ℕ) (A : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : E, ‖x‖ ≤ A → ‖y‖ ≤ A →
      ‖‖x‖ ^ n • u x - ‖y‖ ^ n • u y‖ ≤ K * ‖x - y‖ := by
  induction n with
  | zero => simpa using hu A
  | succ n ih =>
    obtain ⟨K, hK, h⟩ := ih
    refine ⟨max A 0 * K + (‖‖(0 : E)‖ ^ n • u 0‖ + K * max A 0), by positivity, fun x y hx hy => ?_⟩
    have hA : 0 ≤ A := (norm_nonneg x).trans hx
    have h0 := h y 0 hy (by simpa using hA)
    have h1 : ‖‖y‖ ^ n • u y‖ ≤ ‖‖(0 : E)‖ ^ n • u 0‖ + K * A := by
      have h2 := norm_le_insert' (‖y‖ ^ n • u y) (‖(0 : E)‖ ^ n • u 0)
      rw [sub_zero] at h0
      have h3 : K * ‖y‖ ≤ K * A := by gcongr
      linarith
    have h4 : ‖x‖ ^ (n + 1) • u x - ‖y‖ ^ (n + 1) • u y =
        ‖x‖ • (‖x‖ ^ n • u x - ‖y‖ ^ n • u y) + (‖x‖ - ‖y‖) • ‖y‖ ^ n • u y := by
      rw [pow_succ', pow_succ', mul_smul, mul_smul]
      module
    rw [h4, max_eq_left hA]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_norm, Real.norm_eq_abs]
    calc ‖x‖ * ‖‖x‖ ^ n • u x - ‖y‖ ^ n • u y‖ + |‖x‖ - ‖y‖| * ‖‖y‖ ^ n • u y‖
        ≤ A * (K * ‖x - y‖) + ‖x - y‖ * (‖‖(0 : E)‖ ^ n • u 0‖ + K * A) := by
          gcongr
          · exact h x y hx hy
          · exact abs_norm_sub_norm_le x y
      _ = _ := by ring

variable [CompleteSpace E] {f : E → ℝ} {n : ℕ}

/-- If the gradient of `f` is Lipschitz on every ball, so is the vector field of the balanced
flow. -/
private theorem exists_balancedField_sub_le
    (hg : ∀ A : ℝ, ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : E, ‖x‖ ≤ A → ‖y‖ ≤ A →
      ‖gradient f x - gradient f y‖ ≤ K * ‖x - y‖) (n : ℕ) (A : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : E, ‖x‖ ≤ A → ‖y‖ ≤ A →
      ‖-(‖x‖ ^ n • gradient f (‖x‖ ^ n • x)) - -(‖y‖ ^ n • gradient f (‖y‖ ^ n • y))‖ ≤
        K * ‖x - y‖ := by
  have h := exists_norm_pow_smul_sub_le (u := fun x : E => gradient f (‖x‖ ^ n • x))
    (fun B => by
      obtain ⟨K, hK, h1⟩ := exists_norm_pow_smul_sub_le (u := fun x : E => x)
        (fun _ => ⟨1, zero_le_one, by simp⟩) n B
      obtain ⟨M, hM, h2⟩ := hg (B ^ n * B)
      refine ⟨M * K, by positivity, fun x y hx hy => ?_⟩
      have hball (x : E) (hx : ‖x‖ ≤ B) : ‖‖x‖ ^ n • x‖ ≤ B ^ n * B := by
        have hB : 0 ≤ B := (norm_nonneg x).trans hx
        rw [norm_smul, norm_pow, norm_norm]
        gcongr
      refine (h2 _ _ (hball x hx) (hball y hy)).trans ?_
      rw [mul_assoc]
      gcongr
      exact h1 x y hx hy) n A
  obtain ⟨K, hK, h⟩ := h
  refine ⟨K, hK, fun x y hx hy => ?_⟩
  rw [neg_sub_neg, norm_sub_rev]
  exact h x y hx hy

/-- A solution of the balanced flow on `[0, S]` moves at most by `(S + (F 0 - F S)) / 2`, where
`F t` is the loss at time `t`. -/
private theorem norm_sub_le_of_balancedFlow (hf : Differentiable ℝ f) {z : ℝ → E} {S : ℝ}
    (hS : 0 ≤ S) (hz : ∀ t ∈ Icc 0 S,
      HasDerivWithinAt z (-(‖z t‖ ^ n • gradient f (‖z t‖ ^ n • z t))) (Icc 0 S) t) :
    ‖z S - z 0‖ ≤ (S + (f (‖z 0‖ ^ n • z 0) - f (‖z S‖ ^ n • z S))) / 2 := by
  have hzc : ContinuousOn z (Icc 0 S) := fun t ht => (hz t ht).continuousWithinAt
  have hzd (t : ℝ) (ht : t ∈ Ioo 0 S) := (hz t (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)
  have hF (t : ℝ) (ht : t ∈ Ioo 0 S) := hasDerivAt_comp_balancedFlow (hf _) (hzd t ht)
  obtain ⟨e, he, hev⟩ : ∃ e : E, ‖e‖ ≤ 1 ∧ ⟪e, z S - z 0⟫ = ‖z S - z 0‖ := by
    refine ⟨‖z S - z 0‖⁻¹ • (z S - z 0), ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm]
      exact inv_mul_le_one
    · rw [real_inner_smul_left, real_inner_self_eq_norm_mul_norm, ← mul_assoc]
      exact inv_mul_mul_self _
  have hd (t : ℝ) (ht : t ∈ Ioo 0 S) := ((hasDerivAt_const t e).inner ℝ (hzd t ht)).sub
    (((hasDerivAt_id t).sub (hF t ht)).div_const 2)
  have hanti : AntitoneOn (fun t => ⟪e, z t⟫ - (t - f (‖z t‖ ^ n • z t)) / 2) (Icc 0 S) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 S) ?_ (fun t ht =>
      (hd t (by simpa using ht)).differentiableAt.differentiableWithinAt) fun t ht => ?_
    · exact (continuousOn_const.inner hzc).sub ((continuousOn_id.sub
        (hf.continuous.comp_continuousOn ((hzc.norm.pow n).smul hzc))).div_const 2)
    · refine (hd t (by simpa using ht)).deriv.trans_le ?_
      generalize gradient f (‖z t‖ ^ n • z t) = g
      have h1 : -⟪e, ‖z t‖ ^ n • g⟫ ≤ ‖z t‖ ^ n * ‖g‖ := by
        have h := (neg_le_abs _).trans (abs_real_inner_le_norm e (‖z t‖ ^ n • g))
        rw [norm_smul, norm_pow, norm_norm] at h
        exact h.trans (mul_le_of_le_one_left (by positivity) he)
      have h2 : 0 ≤ n * ‖z t‖ ^ (2 * (n - 1)) * ⟪z t, g⟫ ^ 2 := by
        have := (even_two_mul (n - 1)).pow_nonneg ‖z t‖
        positivity
      have h3 := sq_nonneg (‖z t‖ ^ n * ‖g‖ - 1)
      have h4 : ‖z t‖ ^ (2 * n) = (‖z t‖ ^ n) ^ 2 := by ring
      simp only [inner_zero_left, add_zero, inner_neg_right, h4]
      linarith
  have h := hanti (left_mem_Icc.2 hS) (right_mem_Icc.2 hS) hS
  rw [inner_sub_right] at hev
  simp only at h
  linarith

/-- **Existence of the balanced flow.** Let `f` be differentiable and bounded below, with a gradient
that is Lipschitz on every ball. Then the balanced flow has a solution on `[0, ∞)` for every start,
and the solution depends continuously on the start and the time. -/
theorem exists_balancedFlow (hf : Differentiable ℝ f) {m : ℝ} (hm : ∀ x, m ≤ f x)
    (hg : ∀ A : ℝ, ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : E, ‖x‖ ≤ A → ‖y‖ ≤ A →
      ‖gradient f x - gradient f y‖ ≤ K * ‖x - y‖) (n : ℕ) :
    ∃ Φ : E → ℝ → E, (∀ x, Φ x 0 = x) ∧
      (∀ x, ∀ t > 0, HasDerivAt (Φ x) (-(‖Φ x t‖ ^ n • gradient f (‖Φ x t‖ ^ n • Φ x t))) t) ∧
        Continuous fun q : E × ℝ => Φ q.1 q.2 := by
  refine exists_forward_flow (fun x => -(‖x‖ ^ n • gradient f (‖x‖ ^ n • x)))
    (exists_balancedField_sub_le hg n) fun T r => ?_
  obtain ⟨K, hK, hKg⟩ := hg (r ^ n * r)
  refine ⟨r + (T + (|f 0| + (‖gradient f 0‖ + K * (r ^ n * r)) * (r ^ n * r) - m)) / 2,
    fun z S hS hST hz0 hz => ?_⟩
  have hr : 0 ≤ r := (norm_nonneg _).trans hz0
  have h1 := norm_sub_le_of_balancedFlow hf hS hz
  have h2 : f (‖z 0‖ ^ n • z 0) ≤ |f 0| + (‖gradient f 0‖ + K * (r ^ n * r)) * (r ^ n * r) := by
    have hball : ‖‖z 0‖ ^ n • z 0‖ ≤ r ^ n * r := by
      rw [norm_smul, norm_pow, norm_norm]
      gcongr
    have h3 := (convex_closedBall (0 : E) (r ^ n * r)).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (f := f) (C := ‖gradient f 0‖ + K * (r ^ n * r)) (fun x _ => hf x) (fun x hx => by
        have hx' : ‖x‖ ≤ r ^ n * r := by simpa using hx
        have h4 := hKg x 0 hx' (by simpa using (norm_nonneg x).trans hx')
        have h5 := norm_le_insert' (gradient f x) (gradient f 0)
        rw [sub_zero] at h4
        have h6 : K * ‖x‖ ≤ K * (r ^ n * r) := by gcongr
        have h7 : ‖fderiv ℝ f x‖ = ‖gradient f x‖ := by simp [gradient]
        linarith) (Metric.mem_closedBall_self (by positivity)) (by simpa using hball)
    rw [sub_zero, Real.norm_eq_abs] at h3
    have h8 : (‖gradient f 0‖ + K * (r ^ n * r)) * ‖‖z 0‖ ^ n • z 0‖ ≤
        (‖gradient f 0‖ + K * (r ^ n * r)) * (r ^ n * r) := by gcongr
    linarith [(abs_le.1 h3).2, le_abs_self (f 0)]
  have h9 := norm_le_insert' (z S) (z 0)
  linarith [hm (‖z S‖ ^ n • z S)]

/-- **Uniqueness of the balanced flow**, for a gradient that is Lipschitz on every ball. -/
theorem balancedFlow_unique
    (hg : ∀ A : ℝ, ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : E, ‖x‖ ≤ A → ‖y‖ ≤ A →
      ‖gradient f x - gradient f y‖ ≤ K * ‖x - y‖) {z w : ℝ → E}
    (hzc : ContinuousOn z (Ici 0))
    (hz : ∀ t > 0, HasDerivAt z (-(‖z t‖ ^ n • gradient f (‖z t‖ ^ n • z t))) t)
    (hwc : ContinuousOn w (Ici 0))
    (hw : ∀ t > 0, HasDerivAt w (-(‖w t‖ ^ n • gradient f (‖w t‖ ^ n • w t))) t)
    (h0 : z 0 = w 0) : EqOn z w (Ici 0) :=
  forwardFlow_unique (V := fun x => -(‖x‖ ^ n • gradient f (‖x‖ ^ n • x)))
    (locallyLipschitz_of_lipschitz_on_ball (exists_balancedField_sub_le hg n)) hzc hz hwc hw h0

end NeuralNetwork
