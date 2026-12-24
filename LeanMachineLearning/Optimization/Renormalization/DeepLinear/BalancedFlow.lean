/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.ConvexOpt.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.NormPowSMul

/-!
# Training a balanced deep linear network

A deep linear network with `n + 1` weight matrices and one output computes `x ↦ ⟪θ, x⟫`. If the
matrices are balanced, `W_k W_kᵀ = W_(k+1)ᵀ W_(k+1)`, gradient flow on all matrices for a loss
`f(θ)` is described by one vector `z` with `θ = ‖z‖ ^ n • z` and
`z' = -‖z‖ ^ n • ∇f(θ)`. We call this equation the balanced flow. Its derivation from the matrices
is not in this file. The loss is a differentiable function on a real Hilbert space.

* `hasDerivAt_comp_balancedFlow`, `antitoneOn_comp_balancedFlow`: the loss decreases.
* `balancedFlow_energy_le`: the energy inequality for a convex loss.
* `balancedFlow_convergence`: the bound for the loss.
* `exists_balancedFlow_loss_not_tendsto_zero`: the loss need not tend to its infimum.
-/

public section

open MeasureTheory Set ConvexOpt
open scoped RealInnerProductSpace

namespace NeuralNetwork

section Auxiliary

variable {E : Type*} [NormedAddCommGroup E] {n : ℕ} {z : ℝ → E}

/-- The time `∫₀ᵀ ‖z‖ ^ n` has the derivative `‖z T‖ ^ n` at every positive `T`. -/
theorem hasDerivAt_integral_norm_pow (hzc : ContinuousOn z (Ici 0)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun T => ∫ s in (0 : ℝ)..T, ‖z s‖ ^ n) (‖z t‖ ^ n) t := by
  have hc : ContinuousOn (fun s => ‖z s‖ ^ n) (Ici 0) := hzc.norm.pow n
  refine intervalIntegral.integral_hasDerivAt_right
    ((hc.mono ?_).intervalIntegrable) ?_ (hc.continuousAt (Ici_mem_nhds ht))
  · rw [uIcc_of_le ht.le]
    exact Icc_subset_Ici_self
  · exact (hc.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht

/-- **Young's inequality** for the potential `‖x‖ ^ (n + 2) / (n + 2)` and its conjugate. -/
theorem inner_le_norm_pow_add_norm_rpow [InnerProductSpace ℝ E] (n : ℕ) (x u : E) :
    ⟪x, u⟫ ≤ ‖x‖ ^ (n + 2) / (n + 2) +
      (n + 1) / (n + 2) * ‖u‖ ^ ((n + 2 : ℝ) / (n + 1)) := by
  have hpq : (n + 2 : ℝ).HolderConjugate ((n + 2 : ℝ) / (n + 1)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by linarith [n.cast_nonneg (α := ℝ)], ?_⟩
    field_simp
    ring
  have h := Real.young_inequality_of_nonneg (norm_nonneg x) (norm_nonneg u) hpq
  have h1 : ‖x‖ ^ (n + 2 : ℝ) = ‖x‖ ^ (n + 2) := by norm_cast
  rw [h1, div_div_eq_mul_div, mul_div_assoc, mul_comm (‖u‖ ^ _)] at h
  exact (real_inner_le_norm x u).trans h

end Auxiliary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {n : ℕ} {z : ℝ → E}

/-- **Decrease of the loss along the balanced flow.** With `θ = ‖z‖ ^ n • z` and `g = ∇f(θ)`,
`(f ∘ θ)' = -(‖z‖ ^ (2 n) ‖g‖ ^ 2 + n ‖z‖ ^ (2 (n - 1)) ⟪z, g⟫ ^ 2)`. No convexity is needed. -/
theorem hasDerivAt_comp_balancedFlow {t : ℝ} (hf : DifferentiableAt ℝ f (‖z t‖ ^ n • z t))
    (hz : HasDerivAt z (-(‖z t‖ ^ n • gradient f (‖z t‖ ^ n • z t))) t) :
    HasDerivAt (fun s => f (‖z s‖ ^ n • z s))
      (-(‖z t‖ ^ (2 * n) * ‖gradient f (‖z t‖ ^ n • z t)‖ ^ 2 +
        n * ‖z t‖ ^ (2 * (n - 1)) * ⟪z t, gradient f (‖z t‖ ^ n • z t)⟫ ^ 2)) t := by
  have h := hf.hasGradientAt.hasFDerivAt.comp_hasDerivAt t (hz.norm_pow_smul_self n)
  refine h.congr_deriv ?_
  generalize gradient f (‖z t‖ ^ n • z t) = g
  have h1 : (n * ‖z t‖ ^ (n - 1) / ‖z t‖) * (‖z t‖ ^ n * ⟪z t, g⟫ * ⟪z t, g⟫) =
      n * ‖z t‖ ^ (2 * (n - 1)) * ⟪z t, g⟫ ^ 2 := by
    rcases eq_or_ne (z t) 0 with h0 | h0
    · simp [h0]
    · rcases n with _ | n
      · simp
      · have : ‖z t‖ ≠ 0 := norm_ne_zero_iff.2 h0
        simp
        field_simp
        ring
  simp only [InnerProductSpace.toDual_apply_apply, inner_add_right, inner_smul_right,
    inner_neg_right, real_inner_self_eq_norm_sq]
  rw [real_inner_comm (z t) g]
  linear_combination -h1

/-- The loss does not increase along the balanced flow. No convexity is needed. -/
theorem antitoneOn_comp_balancedFlow (hf : Differentiable ℝ f) (hzc : ContinuousOn z (Ici 0))
    (hz : ∀ t > 0, HasDerivAt z (-(‖z t‖ ^ n • gradient f (‖z t‖ ^ n • z t))) t) :
    AntitoneOn (fun t => f (‖z t‖ ^ n • z t)) (Ici 0) := by
  have hd (t : ℝ) (ht : t ∈ interior (Ici (0 : ℝ))) :=
    hasDerivAt_comp_balancedFlow (hf _) (hz t (by simpa using ht))
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (hf.continuous.comp_continuousOn ((hzc.norm.pow n).smul hzc))
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) fun t ht => ?_
  rw [(hd t ht).deriv, neg_nonpos]
  have := (even_two_mul (n - 1)).pow_nonneg ‖z t‖
  positivity

/-- **Energy inequality for the balanced flow** of a network with `n + 1` layers and a convex loss.
With `θ = ‖z‖ ^ n • z` and the time `s(T) = ∫₀ᵀ ‖z‖ ^ n`, the quantity
`s (f(θ) - f(u)) + ‖z‖ ^ (n + 2) / (n + 2) - ⟪z, u⟫` is at time `T` at most its value at time zero,
for every `u`. For `n = 0` this is `gf_convex_convergence`. -/
theorem balancedFlow_energy_le (hf : Differentiable ℝ f) (hconv : IsConvex f)
    (hzc : ContinuousOn z (Ici 0))
    (hz : ∀ t > 0, HasDerivAt z (-(‖z t‖ ^ n • gradient f (‖z t‖ ^ n • z t))) t)
    (u : E) {T : ℝ} (hT : 0 ≤ T) :
    (∫ s in (0 : ℝ)..T, ‖z s‖ ^ n) * (f (‖z T‖ ^ n • z T) - f u) +
        (‖z T‖ ^ (n + 2) / (n + 2) - ⟪z T, u⟫) ≤
      ‖z 0‖ ^ (n + 2) / (n + 2) - ⟪z 0, u⟫ := by
  have hθc : ContinuousOn (fun t => ‖z t‖ ^ n • z t) (Ici 0) := (hzc.norm.pow n).smul hzc
  have hSc : ContinuousOn (fun T => ∫ s in (0 : ℝ)..T, ‖z s‖ ^ n) (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (f := fun s => ‖z s‖ ^ n) (a := 0) (b := T)
      (((hzc.norm.pow n).mono (by simp [uIcc_of_le hT, Icc_subset_Ici_self])).integrableOn_compact
        isCompact_uIcc)
    rwa [uIcc_of_le hT] at h
  have hanti : AntitoneOn (fun t => (∫ s in (0 : ℝ)..t, ‖z s‖ ^ n) * (f (‖z t‖ ^ n • z t) - f u) +
      (‖z t‖ ^ (n + 2) / (n + 2) - ⟪z t, u⟫)) (Icc 0 T) := by
    have hd (t : ℝ) (ht : t ∈ interior (Icc (0 : ℝ) T)) := by
      rw [interior_Icc] at ht
      exact ((hasDerivAt_integral_norm_pow (n := n) hzc ht.1).mul
        ((hasDerivAt_comp_balancedFlow (hf _) (hz t ht.1)).sub_const (f u))).add
          (((hz t ht.1).norm_pow_add_two_div n).sub
            ((hz t ht.1).inner ℝ (hasDerivAt_const t u)))
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) ?_
      (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) fun t ht => ?_
    · have hsub : Icc 0 T ⊆ Ici 0 := Icc_subset_Ici_self
      have h1 := hf.continuous.comp_continuousOn (hθc.mono hsub)
      have h2 := hzc.mono hsub
      exact (hSc.mul (h1.sub continuousOn_const)).add
        (((h2.norm.pow _).div_const _).sub (h2.inner continuousOn_const))
    · refine (hd t ht).deriv.trans_le ?_
      have hS : 0 ≤ ∫ s in (0 : ℝ)..t, ‖z s‖ ^ n :=
        intervalIntegral.integral_nonneg (interior_subset ht).1 fun s _ => by positivity
      have hc := mul_le_mul_of_nonneg_left (hconv (‖z t‖ ^ n • z t) u)
        (pow_nonneg (norm_nonneg (z t)) n)
      generalize gradient f (‖z t‖ ^ n • z t) = g at hc ⊢
      have hdiss : 0 ≤ ‖z t‖ ^ (2 * n) * ‖g‖ ^ 2 + n * ‖z t‖ ^ (2 * (n - 1)) * ⟪z t, g⟫ ^ 2 := by
        have := (even_two_mul (n - 1)).pow_nonneg ‖z t‖
        positivity
      simp only [inner_sub_right, inner_smul_right, inner_neg_right, inner_neg_left,
        real_inner_smul_left, inner_zero_right, real_inner_comm (z t) g] at hc ⊢
      linarith [mul_nonneg hS hdiss]
  simpa using hanti (left_mem_Icc.2 hT) (right_mem_Icc.2 hT) hT

/-- **Convergence of the balanced flow for a convex loss.** The gap `f(θ(T)) - f(u)` is at most a
constant that depends on `u` and `z 0`, divided by `s(T) = ∫₀ᵀ ‖z‖ ^ n`. The integral can stay
bounded, see `exists_balancedFlow_loss_not_tendsto_zero`. -/
theorem balancedFlow_convergence (hf : Differentiable ℝ f) (hconv : IsConvex f)
    (hzc : ContinuousOn z (Ici 0))
    (hz : ∀ t > 0, HasDerivAt z (-(‖z t‖ ^ n • gradient f (‖z t‖ ^ n • z t))) t)
    (u : E) {T : ℝ} (hT : 0 ≤ T) :
    (∫ s in (0 : ℝ)..T, ‖z s‖ ^ n) * (f (‖z T‖ ^ n • z T) - f u) ≤
      ‖z 0‖ ^ (n + 2) / (n + 2) + (n + 1) / (n + 2) * ‖u‖ ^ ((n + 2 : ℝ) / (n + 1)) -
        ⟪z 0, u⟫ := by
  linarith [balancedFlow_energy_le hf hconv hzc hz u hT,
    inner_le_norm_pow_add_norm_rpow n (z T) u]

/-- The tangent line of `y⁻¹` at `1` is below `y⁻¹`. -/
private theorem two_sub_le_inv {y : ℝ} (hy : 0 < y) : 2 - y ≤ y⁻¹ := by
  rw [← one_div, le_div_iff₀ hy]
  nlinarith [sq_nonneg (y - 1)]

/-- For `y ≤ 1` the tangent line of `x ↦ x⁻¹` at `a⁻¹ ≥ 1` is below `2 - y`. -/
private theorem mul_two_sub_mul_le {a y : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hy : y ≤ 1) :
    a * (2 - y * a) ≤ 2 - y := by
  have h := mul_nonneg (sub_nonneg.2 hy) (sub_nonneg.2 ha1)
  nlinarith [sq_nonneg (a - 1), mul_nonneg h ha]

/-- There is a convex differentiable function on the real line that equals `2 - x` for `x ≤ 1` and
`x⁻¹` for `x ≥ 1`. -/
private theorem exists_isConvex_eq_inv :
    ∃ f : ℝ → ℝ, Differentiable ℝ f ∧ IsConvex f ∧
      (∀ x ≤ 1, f x = 2 - x ∧ gradient f x = -1) ∧ ∀ x ≥ 1, f x = x⁻¹ := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun x => if x ≤ 1 then 2 - x else x⁻¹ := ⟨_, rfl⟩
  have hle {x : ℝ} (hx : x ≤ 1) : f x = 2 - x := by simp [hf, hx]
  have hge {x : ℝ} (hx : 1 ≤ x) : f x = x⁻¹ := by
    rcases hx.eq_or_lt with rfl | hx
    · rw [hle le_rfl]
      norm_num
    · simp [hf, hx.not_ge]
  have hd1 {x : ℝ} (hx : x ≤ 1) : HasDerivAt f (-1) x := by
    have h1 : HasDerivWithinAt f (-1) (Iic 1) x :=
      ((hasDerivAt_id x).const_sub 2).hasDerivWithinAt.congr (fun y hy => hle hy) (hle hx)
    rcases hx.eq_or_lt with rfl | hx'
    · have h2 : HasDerivWithinAt f (-1) (Ici 1) 1 := by
        have h := (hasDerivAt_inv (one_ne_zero (α := ℝ))).hasDerivWithinAt (s := Ici 1)
        simpa using h.congr (fun y hy => hge hy) (hge le_rfl)
      simpa [Iic_union_Ici] using h1.union h2
    · exact h1.hasDerivAt (Iic_mem_nhds hx')
  have hd2 {x : ℝ} (hx : 1 < x) : HasDerivAt f (-(x ^ 2)⁻¹) x :=
    (hasDerivAt_inv (by positivity)).congr_of_eventuallyEq <| by
      filter_upwards [Ioi_mem_nhds hx] with y hy using hge (le_of_lt hy)
  have hg1 {x : ℝ} (hx : x ≤ 1) : gradient f x = -1 := (hd1 hx).hasGradientAt'.gradient
  refine ⟨f, fun x => ?_, fun x y => ?_, fun x hx => ⟨hle hx, hg1 hx⟩, fun x => hge⟩
  · exact (le_or_gt x 1).elim (fun h => (hd1 h).differentiableAt) fun h => (hd2 h).differentiableAt
  · rcases le_or_gt x 1 with hx | hx
    · rw [hle hx, hg1 hx]
      rcases le_or_gt y 1 with hy | hy
      · simp [hle hy]
      · have := two_sub_le_inv (zero_lt_one.trans hy)
        rw [hge hy.le]
        simp
        linarith
    · have hx0 : 0 < x := zero_lt_one.trans hx
      have htan : x⁻¹ + inner ℝ (-(x ^ 2)⁻¹) (y - x) = x⁻¹ * (2 - y * x⁻¹) := by
        simp
        field_simp
        ring
      rw [hge hx.le, (hd2 hx).hasGradientAt'.gradient, htan]
      rcases le_or_gt y 1 with hy | hy
      · rw [hle hy]
        exact mul_two_sub_mul_le (inv_pos.2 hx0).le (inv_lt_one_of_one_lt₀ hx).le hy
      · have hy0 : 0 < y := zero_lt_one.trans hy
        rw [hge hy.le]
        refine (mul_le_mul_of_nonneg_left (two_sub_le_inv (mul_pos hy0 (inv_pos.2 hx0)))
          (inv_pos.2 hx0).le).trans_eq ?_
        field_simp

/-- **A balanced flow whose loss does not tend to the infimum.** There is a convex differentiable
`f` on the real line whose infimum over the ball of radius `R` is `1 / R` for all `R ≥ 1`, and a
balanced flow for two layers that starts at `-1`, with loss above `f 0 = 2` for ever. In the proof
`z t = -exp (-t)`. So a rate for the loss needs a condition on the start. -/
theorem exists_balancedFlow_loss_not_tendsto_zero :
    ∃ (f : ℝ → ℝ) (z : ℝ → ℝ), Differentiable ℝ f ∧ IsConvex f ∧
      (∀ R ≥ 1, IsLeast (f '' Metric.closedBall 0 R) R⁻¹) ∧ Continuous z ∧ z 0 = -1 ∧
      (∀ t, HasDerivAt z (-(‖z t‖ ^ 1 • gradient f (‖z t‖ ^ 1 • z t))) t) ∧
      ∀ t, 2 < f (‖z t‖ ^ 1 • z t) := by
  obtain ⟨f, hd, hconv, hle, hge⟩ := exists_isConvex_eq_inv
  refine ⟨f, fun t => -Real.exp (-t), hd, hconv, fun R hR => ?_, by fun_prop, by simp, fun t => ?_,
    fun t => ?_⟩
  · refine ⟨⟨R, by simp [abs_of_pos (zero_lt_one.trans_le hR)], hge R hR⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hxR : x ≤ R := (abs_le.1 (by simpa using hx)).2
    rcases le_or_gt x 1 with h | h
    · rw [(hle x h).1]
      linarith [inv_le_one_of_one_le₀ hR]
    · rw [hge x h.le]
      gcongr
  · have hexp := Real.exp_pos (-t)
    rw [(hle _ (by simp; nlinarith)).2]
    simpa using ((hasDerivAt_id t).fun_neg.exp).fun_neg
  · have hexp := Real.exp_pos (-t)
    rw [(hle _ (by simp; nlinarith)).1]
    simp

end NeuralNetwork
