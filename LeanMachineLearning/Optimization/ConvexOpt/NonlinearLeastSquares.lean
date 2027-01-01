/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.ConvexOpt.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import LeanMachineLearning.ForMathlib.Analysis.Calculus.CurveLength
import LeanMachineLearning.ForMathlib.Analysis.Calculus.GronwallDecay
import LeanMachineLearning.Optimization.ConvexOpt.GradientDominance
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Gradient flow for nonlinear least squares near the initialization

Let `f : E → F` be a model between Hilbert spaces with the derivative `J x` at `x`, and let `y : F`.
The loss `‖f x - y‖ ^ 2 / 2` has the gradient `(J x)† (f x - y)`. If `σ * ‖v‖ ≤ ‖(J x)† v‖` for all
`v`, then the loss satisfies a Polyak–Łojasiewicz inequality at `x`. So it is enough that this lower
bound holds in a ball around the initialization, whose radius is larger than the distance which the
flow needs. Then the loss converges to zero and the parameters stay in the ball. This is the regime
of lazy training, in which a network behaves like its linearization.

* `ConvexOpt.hasGradientAt_norm_sub_sq_div_two`: the gradient of the loss.
* `ConvexOpt.ForwardGFTrajectory.leastSquares_of_ball`: if `σ * ‖v‖ ≤ ‖(J x)† v‖` in the ball of
  radius `r > ‖f w₀ - y‖ / σ`, the flow moves at most `‖f w₀ - y‖ / σ`, and the residual decays at
  the rate `σ²`.
* `ConvexOpt.ForwardGFTrajectory.leastSquares_scaled`: for the scaled model `α • f`, a lower bound
  for `α` in terms of the initialization is enough.
* `ConvexOpt.norm_sub_le_mul_exp_of_hasDerivAt`, `ConvexOpt.mul_norm_sub_le_of_hasDerivAt_adjoint`:
  the same bounds for a residual which solves a linear equation with coefficients depending on time.

## References

* L. Chizat, E. Oyallon and F. Bach, *On lazy training in differentiable programming*, NeurIPS 2019.
* M. Telgarsky, *Deep learning theory lecture notes* (2021), Section 8.1.
-/

public section

open ContinuousLinearMap Set
open scoped InnerProduct RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

namespace ConvexOpt

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [CompleteSpace F] in
/-- **Decay of a residual.** Let `z' = -Q t (z - y)` in `(a, b)`, where the operators satisfy
`q * ‖v‖ ^ 2 ≤ ⟪Q t v, v⟫`. Then `‖z t - y‖ ≤ ‖z a - y‖ * exp (-q * (t - a))` on `[a, b]`. -/
theorem norm_sub_le_mul_exp_of_hasDerivAt {z : ℝ → F} {Q : ℝ → F →L[ℝ] F} {y : F} {q a b t : ℝ}
    (hz : ContinuousOn z (Icc a b)) (hz' : ∀ t ∈ Ioo a b, HasDerivAt z (-Q t (z t - y)) t)
    (hQ : ∀ t ∈ Ioo a b, ∀ v, q * ‖v‖ ^ 2 ≤ ⟪Q t v, v⟫) (ht : t ∈ Icc a b) :
    ‖z t - y‖ ≤ ‖z a - y‖ * Real.exp (-q * (t - a)) := by
  have h := gronwall_exponential_decay_Icc (E := fun t ↦ ‖z t - y‖ ^ 2) (c := 2 * q)
    ((hz.sub continuousOn_const).norm.pow 2) (fun t ht ↦ ((hz' t ht).sub_const y).norm_sq)
    (fun t ht ↦ ?_) ht
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (h.trans_eq ?_)
    rw [mul_pow, ← Real.exp_natCast_mul]
    congr 2
    push_cast
    ring
  · rw [inner_neg_right, real_inner_comm]
    linarith [hQ t ht (z t - y)]

/-- **The distance moved by the parameters.** Let `v' = -(S t)† r` and `r' = -S t ((S t)† r)` in
`(a, b)`, where `σ * ‖u‖ ≤ ‖(S t)† u‖` with `σ ≥ 0`. Then `σ * ‖v b - v a‖ ≤ ‖r a‖ - ‖r b‖`. No
upper bound for the operators is needed. -/
theorem mul_norm_sub_le_of_hasDerivAt_adjoint {v : ℝ → E} {r : ℝ → F} {S : ℝ → E →L[ℝ] F}
    {σ a b : ℝ} (hσ0 : 0 ≤ σ) (hab : a ≤ b) (hv : ContinuousOn v (Icc a b))
    (hr : ContinuousOn r (Icc a b)) (hv' : ∀ t ∈ Ioo a b, HasDerivAt v (-((S t)†) (r t)) t)
    (hr' : ∀ t ∈ Ioo a b, HasDerivAt r (-S t (((S t)†) (r t))) t)
    (hσ : ∀ t ∈ Ioo a b, ∀ u, σ * ‖u‖ ≤ ‖((S t)†) u‖) : σ * ‖v b - v a‖ ≤ ‖r a‖ - ‖r b‖ := by
  have h2 : 0 < √2 := Real.sqrt_pos.2 two_pos
  have hsqrt {u : ℝ} (hu : 0 ≤ u) : √(2 * u ^ 2) = √2 * u := by
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hu]
  have h := sqrt_mul_norm_sub_le_of_dissipation (w := fun t ↦ (2 : ℝ) • v t)
    (D := fun t ↦ 2 * ‖r t‖ ^ 2) (c := 2 * σ ^ 2) hab (hv.const_smul 2)
    ((hr.norm.pow 2).const_mul 2) (fun t ht ↦ (hv' t ht).const_smul 2)
    (fun t ht ↦ ((hr' t ht).norm_sq).const_mul 2) (fun t _ ↦ by positivity) (fun t ht ↦ ?_)
    fun t ht ↦ ?_
  · rw [← smul_sub, norm_smul, Real.norm_two] at h
    simp only [hsqrt hσ0, hsqrt (norm_nonneg _)] at h
    refine le_of_mul_le_mul_left (?_ : 2 * √2 * _ ≤ 2 * √2 * _) (by positivity)
    linarith
  · rw [inner_neg_right, ← adjoint_inner_left, real_inner_self_eq_norm_sq]
    simp only [norm_smul, norm_neg]
    norm_num
    linarith
  · have h₁ := pow_le_pow_left₀ (by positivity) (hσ t ht (r t)) 2
    rw [norm_smul, norm_neg, Real.norm_two]
    linarith

/-- **The gradient of a nonlinear least squares loss** is the adjoint of the derivative of the
model, applied to the residual. -/
theorem hasGradientAt_norm_sub_sq_div_two {f : E → F} {J : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f J x) (y : F) :
    HasGradientAt (fun x ↦ ‖f x - y‖ ^ 2 / 2) ((J†) (f x - y)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  simp_rw [div_eq_mul_inv]
  refine ((hf.sub_const y).norm_sq.mul_const (2 : ℝ)⁻¹).congr_fderiv ?_
  ext v
  simp [innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, adjoint_inner_left]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- A lower bound for the adjoint of an operator is stable under small perturbations. -/
theorem sub_mul_norm_le_norm_adjoint_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {S T : E →L[ℝ] F} {σ δ : ℝ}
    (hσ : ∀ v, σ * ‖v‖ ≤ ‖(S†) v‖) (hδ : ‖T - S‖ ≤ δ) (v : F) : (σ - δ) * ‖v‖ ≤ ‖(T†) v‖ := by
  have h₁ : ‖((T - S)†) v‖ ≤ δ * ‖v‖ :=
    le_of_opNorm_le _ (by rwa [LinearIsometryEquiv.norm_map]) v
  have h₂ : ‖(S†) v‖ ≤ ‖(T†) v‖ + ‖((T - S)†) v‖ := by
    rw [map_sub, sub_apply]
    linarith [norm_sub_norm_le ((S†) v) ((T†) v), norm_sub_rev ((S†) v) ((T†) v)]
  linarith [hσ v]

variable {f : E → F} {J : E → E →L[ℝ] F} {y : F} {w₀ : E} {w : ℝ → E} {σ r t : ℝ}

/-- **Gradient flow for nonlinear least squares.** In the closed ball of radius `r` around `w₀`, let
`f` have the derivative `J x` with `σ * ‖v‖ ≤ ‖(J x)† v‖` for all `v`, where `σ > 0`. If
`‖f w₀ - y‖ / σ < r`, then the gradient flow of `‖f x - y‖ ^ 2 / 2` from `w₀` moves at most
`‖f w₀ - y‖ / σ`, and `‖f (w t) - y‖ ≤ ‖f w₀ - y‖ * exp (-σ ^ 2 * t)` for all `t ≥ 0`. -/
theorem ForwardGFTrajectory.leastSquares_of_ball
    (hw : ForwardGFTrajectory (fun x ↦ ‖f x - y‖ ^ 2 / 2) w₀ w) (hσ0 : 0 < σ)
    (hr : ‖f w₀ - y‖ / σ < r) (hf : ∀ x, ‖x - w₀‖ ≤ r → HasFDerivAt f (J x) x)
    (hσ : ∀ x, ‖x - w₀‖ ≤ r → ∀ v, σ * ‖v‖ ≤ ‖((J x)†) v‖) (ht : 0 ≤ t) :
    ‖w t - w₀‖ ≤ ‖f w₀ - y‖ / σ ∧ ‖f (w t) - y‖ ≤ ‖f w₀ - y‖ * Real.exp (-σ ^ 2 * t) := by
  have hdist : 2 * √((‖f w₀ - y‖ ^ 2 / 2 - 0) / (2 * σ ^ 2)) = ‖f w₀ - y‖ / σ := by
    have h : (‖f w₀ - y‖ ^ 2 / 2 - 0) / (2 * σ ^ 2) = (‖f w₀ - y‖ / (2 * σ)) ^ 2 := by ring
    rw [h, Real.sqrt_sq (by positivity)]
    field_simp
  have h := hw.norm_sub_le_and_sub_le_of_ball (c := 2 * σ ^ 2) (fstar := 0) (by positivity)
    (hdist.trans_lt hr)
    (fun x hx ↦ (hasGradientAt_norm_sub_sq_div_two (hf x hx) y).differentiableAt)
    (fun x _ ↦ by positivity) (fun x hx ↦ ?_) ht
  · rw [hdist, sub_zero, sub_zero] at h
    refine ⟨h.1, (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_⟩
    calc ‖f (w t) - y‖ ^ 2 ≤ ‖f w₀ - y‖ ^ 2 * Real.exp (-(2 * σ ^ 2) * t) := by linarith [h.2]
      _ = (‖f w₀ - y‖ * Real.exp (-σ ^ 2 * t)) ^ 2 := by
        rw [mul_pow, ← Real.exp_natCast_mul]
        congr 2
        push_cast
        ring
  · rw [(hasGradientAt_norm_sub_sq_div_two (hf x hx) y).gradient]
    calc 2 * σ ^ 2 * (‖f x - y‖ ^ 2 / 2 - 0) = (σ * ‖f x - y‖) ^ 2 := by ring
      _ ≤ ‖((J x)†) (f x - y)‖ ^ 2 := pow_le_pow_left₀ (by positivity) (hσ x hx _) 2

/-- **Lazy training of a scaled model.** Let `f` have the derivative `J x` at every `x`, with
`‖J x - J w₀‖ ≤ β * ‖x - w₀‖` and `σ * ‖v‖ ≤ ‖(J w₀)† v‖` for all `v`, where `σ > 0`. If `α > 0` and
`4 * β * ‖α • f w₀ - y‖ < α * σ ^ 2`, then the gradient flow of `‖α • f x - y‖ ^ 2 / 2` from `w₀`
moves at most `2 * ‖α • f w₀ - y‖ / (α * σ)`, and the residual at time `t ≥ 0` is at most
`‖α • f w₀ - y‖ * exp (-(α * σ / 2) ^ 2 * t)`. -/
theorem ForwardGFTrajectory.leastSquares_scaled {α β : ℝ}
    (hw : ForwardGFTrajectory (fun x ↦ ‖α • f x - y‖ ^ 2 / 2) w₀ w) (hσ0 : 0 < σ) (hα : 0 < α)
    (hf : ∀ x, HasFDerivAt f (J x) x) (hβ : ∀ x, ‖J x - J w₀‖ ≤ β * ‖x - w₀‖)
    (hσ : ∀ v, σ * ‖v‖ ≤ ‖((J w₀)†) v‖) (h : 4 * β * ‖α • f w₀ - y‖ < α * σ ^ 2) (ht : 0 ≤ t) :
    ‖w t - w₀‖ ≤ 2 * ‖α • f w₀ - y‖ / (α * σ) ∧
      ‖α • f (w t) - y‖ ≤ ‖α • f w₀ - y‖ * Real.exp (-(α * σ / 2) ^ 2 * t) := by
  set ρ := ‖α • f w₀ - y‖ with hρ
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  -- A radius `r` in which the derivative changes by at most `σ / 2`.
  obtain ⟨r, hr, hβr⟩ : ∃ r, ρ / (α * σ / 2) < r ∧ β * r ≤ σ / 2 := by
    rcases le_or_gt β 0 with hβ0 | hβ0
    · have hr : 0 ≤ ρ / (α * σ / 2) + 1 := by positivity
      exact ⟨_, lt_add_one _, by nlinarith⟩
    · refine ⟨σ / (2 * β), ?_, le_of_eq (by field_simp)⟩
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
  have hball := hw.leastSquares_of_ball (f := fun x ↦ α • f x) (J := fun x ↦ α • J x)
    (σ := α * σ / 2) (r := r) (by positivity) hr (fun x _ ↦ (hf x).const_smul α)
    (fun x hx v ↦ ?_) ht
  · rwa [div_div_eq_mul_div, mul_comm ρ 2] at hball
  · have hδ : ‖J x - J w₀‖ ≤ σ / 2 := by
      rcases le_or_gt β 0 with hβ0 | hβ0
      · exact (hβ x).trans ((mul_nonpos_of_nonpos_of_nonneg hβ0 (norm_nonneg _)).trans
          (by positivity))
      · exact (hβ x).trans ((mul_le_mul_of_nonneg_left hx hβ0.le).trans hβr)
    have hv := sub_mul_norm_le_norm_adjoint_apply hσ hδ v
    rw [map_smulₛₗ, smul_apply, norm_smul]
    simp only [conj_trivial, Real.norm_of_nonneg hα.le]
    calc α * σ / 2 * ‖v‖ = α * ((σ - σ / 2) * ‖v‖) := by ring
      _ ≤ α * ‖((J x)†) v‖ := mul_le_mul_of_nonneg_left hv hα.le

end ConvexOpt
