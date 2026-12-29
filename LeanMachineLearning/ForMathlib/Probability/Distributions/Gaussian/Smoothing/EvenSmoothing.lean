/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Analysis.Calculus.EvenRectangleInequality
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.SymmetricTilt
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.EvenTiltVariance
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.GaussianTiltedAbsMonotone
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.GaussianTiltedVariance
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LogMeanExpNoise
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Moments.Tilted
import TauCeti.Analysis.Calculus.Deriv.Parity
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth

/-!
# Gaussian smoothing of even functions with a decreasing second derivative

For a function `U` on `ℝ` and a weight `t ≥ 0`, one step of a Parisi recursion replaces `U` by

  `x ↦ t⁻¹ log 𝔼 exp (t U(x + s G))`,

with a standard Gaussian variable `G` and the mean `𝔼 U(x + s G)` for `t = 0`
(`ProbabilityTheory.logMeanExp`). This file has two facts about such a step for an even function
`U`. The first fact is that the step keeps the property "`U''` decreases on `[0, ∞)`". The second
fact is that, among the weights `t ∈ [0, 1]`, the weight `1` gives the largest derivative on
`[0, ∞)`. Both facts use the point `x` as a field: up to an explicit factor, the law of the noise
around `x` is the law around `0` with the additional exponent `(x / s) z`.

## Main results

* `ProbabilityTheory.antitoneOn_deriv_deriv_logMeanExp_comp_add_mul_gaussianReal`: the step keeps
  the monotonicity of the second derivative.
* `ProbabilityTheory.deriv_logMeanExp_comp_add_mul_gaussianReal_le`: the comparison of the
  derivatives.

## References

* R. S. Ellis, J. L. Monroe, C. M. Newman, *The GHS and other correlation inequalities for a class
  of even ferromagnets*, Communications in Mathematical Physics 46 (1976). The monotonicity of the
  variance in the field comes from there.
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace ProbabilityTheory

variable {U W : ℝ → ℝ} {D D₂ s t : ℝ}

local notation "γ" => gaussianReal 0 1

/-- One step of the smoothing. -/
local notation "smooth[" U ", " s ", " t "]" => fun x => logMeanExp (fun z => U (x + s * z)) γ t

/-- Only the absolute value of the standard deviation matters. -/
private theorem smooth_abs (U : ℝ → ℝ) (s t : ℝ) : smooth[U, |s|, t] = smooth[U, s, t] := by
  funext x
  simp only [logMeanExp, cgf, mgf]
  rw [integral_gaussianReal_abs_mul 1 (fun y => U (x + y)) s,
    integral_gaussianReal_abs_mul 1 (fun y => Real.exp (t * U (x + y))) s]

/-- The exponent `t U(s z)` is Lipschitz. -/
private theorem lipschitzWith_mul_comp_mul (hU : Differentiable ℝ U) (hD : ∀ x, |deriv U x| ≤ D)
    (s t : ℝ) : LipschitzWith (‖t‖₊ * (D.toNNReal * ‖s‖₊)) fun z => t * U (s * z) := by
  have h1 : LipschitzWith ‖s‖₊ fun z : ℝ => s * z :=
    (lipschitzWith_iff_norm_sub_le).2 fun a b => by rw [← mul_sub, norm_mul]; rfl
  have h2 : LipschitzWith ‖t‖₊ fun z : ℝ => t * z :=
    (lipschitzWith_iff_norm_sub_le).2 fun a b => by rw [← mul_sub, norm_mul]; rfl
  exact h2.comp ((hU.lipschitzWith_of_abs_deriv_le hD).comp h1)

/-- Integrability of bounded functions times the weights in a field. -/
private theorem integrable_mul_exp_mul_comp (hU : Differentiable ℝ U) (hD : ∀ x, |deriv U x| ≤ D)
    (s t x : ℝ) {φ : ℝ → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ z, |φ z| ≤ C) :
    Integrable (fun z => φ z * Real.exp (t * U (s * z) + x * z)) γ := by
  have h : LipschitzWith (‖t‖₊ * (D.toNNReal * ‖s‖₊) + ‖x‖₊) fun z => t * U (s * z) + x * z :=
    (lipschitzWith_mul_comp_mul hU hD s t).add
      ((lipschitzWith_iff_norm_sub_le).2 fun a b => by rw [← mul_sub, norm_mul]; rfl)
  have he := h.integrable_exp_mul_gaussianReal (m := 0) (v := 1) 1 0 1
  simp only [one_mul, zero_add] at he
  exact he.bdd_mul hφ.aestronglyMeasurable (ae_of_all _ hC)

/-- The derivative of a smoothing as a tilted mean in the field `x / s`. -/
private theorem deriv_smooth (hU : Differentiable ℝ U) (hD : ∀ x, |deriv U x| ≤ D) (hs : s ≠ 0)
    (t x : ℝ) : deriv smooth[U, s, t] x =
      ∫ z, deriv U (s * z) ∂Measure.tilted γ fun z => t * U (s * z) + x / s * z := by
  have hL := hU.lipschitzWith_of_abs_deriv_le hD
  rw [(hasDerivAt_logMeanExp_comp_add hU hD (by fun_prop)
    (fun _ => hL.integrable_comp_add_mul_gaussianReal x s)
    (hL.integrable_exp_mul_gaussianReal (m := 0) (v := 1) t x s)).deriv]
  exact integral_tilted_comp_add_mul_gaussianReal (deriv U) (fun y => t * U y) hs x

/-- **Comparison of the derivatives of two smoothings.** Let `U` and `W` be even functions with
bounded derivatives, let `U'` increase on `[0, ∞)`, and let `U' ≤ W'` there. The derivative of
`x ↦ t⁻¹ log 𝔼 exp (t U(x + s G))` with a weight `t ∈ [0, 1]` is at most the derivative of
`x ↦ log 𝔼 exp W(x + s G)` on `[0, ∞)`. So the weight `1` gives the largest derivative. -/
theorem deriv_logMeanExp_comp_add_mul_gaussianReal_le (hU : Differentiable ℝ U)
    (hD : ∀ x, |deriv U x| ≤ D) (hW : Differentiable ℝ W) (hD₂ : ∀ x, |deriv W x| ≤ D₂)
    (hUe : U.Even) (hWe : W.Even) (hUm : MonotoneOn (deriv U) (Ici 0))
    (hUW : ∀ x, 0 ≤ x → deriv U x ≤ deriv W x) (ht : t ∈ Icc (0 : ℝ) 1) (s : ℝ) {x : ℝ}
    (hx : 0 ≤ x) :
    deriv (fun x => logMeanExp (fun z => U (x + s * z)) (gaussianReal 0 1) t) x ≤
      deriv (fun x => logMeanExp (fun z => W (x + s * z)) (gaussianReal 0 1) 1) x := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp only [zero_mul, add_zero, logMeanExp_const]
    exact hUW x hx
  rw [← smooth_abs U, ← smooth_abs W]
  have hs := abs_pos.2 hs0
  generalize |s| = s at hs
  have hodd {f : ℝ → ℝ} (hf : f.Even) (y : ℝ) : deriv f (-y) = -deriv f y :=
    TauCeti.deriv_neg_eq_neg_of_eventually_even (.of_forall hf)
  have hU0 (y : ℝ) (hy : 0 ≤ y) : 0 ≤ deriv U y := by
    have h0 : deriv U 0 = 0 := by linarith [hodd hUe 0, congrArg (deriv U) (neg_zero (G := ℝ))]
    exact h0 ▸ hUm self_mem_Ici hy hy
  rw [deriv_smooth hU hD hs.ne', deriv_smooth hW hD₂ hs.ne']
  have hmU : Measurable fun z => deriv U (s * z) := (measurable_deriv U).comp (by fun_prop)
  have hmW : Measurable fun z => deriv W (s * z) := (measurable_deriv W).comp (by fun_prop)
  have h1 {f : ℝ → ℝ} {C : ℝ} (hf : Differentiable ℝ f) (hC : ∀ x, |deriv f x| ≤ C) (t : ℝ) :
      Integrable (fun z => Real.exp (t * f (s * z) + x / s * z)) γ := by
    simpa only [one_mul] using integrable_mul_exp_mul_comp hf hC s t (x / s)
      (φ := fun _ => 1) measurable_const (C := 1) fun _ => by simp
  refine integral_tilted_add_mul_le (fun z => by rw [mul_neg, hodd hUe])
    (fun z => by rw [mul_neg, hodd hWe]) (fun z => by rw [mul_neg, hUe])
    (fun z => by rw [mul_neg, hWe])
    (fun a ha b hb hab => hUm (mul_nonneg hs.le ha) (mul_nonneg hs.le hb)
      (mul_le_mul_of_nonneg_left hab hs.le))
    (fun z hz => hUW _ (mul_nonneg hs.le hz)) ?_ (div_nonneg hx hs.le) (h1 hU hD t) (h1 hW hD₂ 1)
    (integrable_mul_exp_mul_comp hU hD s t _ hmU fun _ => hD _)
    (integrable_mul_exp_mul_comp hW hD₂ s 1 _ hmU fun _ => hD _)
    (integrable_mul_exp_mul_comp hW hD₂ s 1 _ hmW fun _ => hD₂ _)
  have hd (z : ℝ) : HasDerivAt (fun z => 1 * W (s * z) - t * U (s * z))
      (1 * (deriv W (s * z) * s) - t * (deriv U (s * z) * s)) z := by
    have hl : HasDerivAt (fun z => s * z) s z := by simpa using (hasDerivAt_id z).const_mul s
    exact (((hW _).hasDerivAt.comp z hl).const_mul 1).sub
      (((hU _).hasDerivAt.comp z hl).const_mul t)
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun z _ => (hd z).continuousAt.continuousWithinAt)
    (fun z _ => (hd z).differentiableAt.differentiableWithinAt) fun z hz => ?_
  rw [interior_Ici, mem_Ioi] at hz
  have h2 := mul_nonneg hs.le hz.le
  have h3 := mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_left (hU0 _ h2) ht.2).trans (hUW _ h2)) hs.le
  rw [(hd z).deriv]
  linarith

/-- The smoothing with a weight `t > 0` as a cumulant generating function in the field `x / s`. -/
private theorem smooth_eq_cgf (hU : Differentiable ℝ U) (hD : ∀ x, |deriv U x| ≤ D) (hs : s ≠ 0)
    (ht : t ≠ 0) (x : ℝ) : smooth[U, s, t] x =
      t⁻¹ * (-((x / s) ^ 2 / 2) + Real.log (∫ z, Real.exp (t * U (s * z)) ∂γ) +
        cgf id (Measure.tilted γ fun z => t * U (s * z)) (x / s)) := by
  have h0 : Integrable (fun z => Real.exp (t * U (s * z))) γ := by
    simpa using integrable_mul_exp_mul_comp hU hD s t 0 (φ := fun _ => 1) measurable_const (C := 1)
      fun _ => by simp
  have h1 : Integrable (fun z => Real.exp (t * U (s * z) + x / s * z)) γ := by
    simpa only [one_mul] using integrable_mul_exp_mul_comp hU hD s t (x / s)
      (φ := fun _ => 1) measurable_const (C := 1) fun _ => by simp
  have h := integral_gaussianReal_add_const_eq (fun z => Real.exp (t * U (s * z))) (x / s)
  have e1 (z : ℝ) : s * (z + x / s) = x + s * z := by field_simp; ring
  have e2 (z : ℝ) : Real.exp (t * U (s * z)) * Real.exp (x / s * z - (x / s) ^ 2 / 2) =
      Real.exp (-((x / s) ^ 2 / 2)) * Real.exp (t * U (s * z) + x / s * z) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  simp only [e1, e2, integral_const_mul] at h
  have e3 : ∫ z, Real.exp (x / s * id z) ∂(Measure.tilted γ fun z => t * U (s * z)) =
      (∫ z, Real.exp (t * U (s * z) + x / s * z) ∂γ) / ∫ z, Real.exp (t * U (s * z)) ∂γ := by
    rw [integral_tilted_eq_div]
    simp only [id_eq, ← Real.exp_add, add_comm]
  dsimp only
  simp only [logMeanExp_of_ne_zero ht, h, cgf, mgf, e3]
  rw [Real.log_mul (Real.exp_pos _).ne'
    (integral_exp_pos h1).ne', Real.log_exp, Real.log_div (integral_exp_pos h1).ne'
    (integral_exp_pos h0).ne']
  ring

/-- The exponentials of the smoothing are integrable in every field. -/
private theorem integrable_exp_mul_comp (hU : Differentiable ℝ U) (hD : ∀ x, |deriv U x| ≤ D)
    (s t x : ℝ) : Integrable (fun z => Real.exp (t * U (s * z) + x * z)) γ := by
  simpa only [one_mul] using integrable_mul_exp_mul_comp hU hD s t x (φ := fun _ => 1)
    measurable_const (C := 1) fun _ => by simp

/-- Without a weight, the second derivative of the smoothing is a tilted mean of `U''`. -/
private theorem deriv_deriv_smooth_zero (hU : Differentiable ℝ U) (hD : ∀ x, |deriv U x| ≤ D)
    (hU' : Differentiable ℝ (deriv U)) (hD₂ : ∀ x, |deriv (deriv U) x| ≤ D₂) (hs : s ≠ 0) (x : ℝ) :
    deriv (deriv smooth[U, s, 0]) x =
      ∫ z, deriv (deriv U) (s * z) ∂Measure.tilted γ fun z => 0 * U (s * z) + x / s * z := by
  have hL := hU.lipschitzWith_of_abs_deriv_le hD
  have h := deriv_deriv_logMeanExp_comp_add (μ := gaussianReal 0 1) (t := 0) hU hD hU' hD₂
    (Z := fun z => s * z) (by fun_prop)
    (fun _ x => hL.integrable_comp_add_mul_gaussianReal x s) (fun x => by simp) x
  simp only [zero_mul, add_zero] at h
  rw [h, ← integral_tilted_comp_add_mul_gaussianReal _ (fun y => 0 * U y) hs x]
  simp only [zero_mul]

/-- With a weight `t > 0`, the second derivative of the smoothing is an affine function of a
variance in the field `x / s`. -/
private theorem deriv_deriv_smooth (hU : Differentiable ℝ U) (hD : ∀ x, |deriv U x| ≤ D)
    (hs : s ≠ 0) (ht : t ≠ 0) (x : ℝ) : deriv (deriv smooth[U, s, t]) x =
      t⁻¹ * ((Var[id; Measure.tilted γ fun z => t * U (s * z) + x / s * z] - 1) / s ^ 2) := by
  have h0 := integrable_exp_mul_comp hU hD s t
  have h00 : Integrable (fun z => Real.exp (t * U (s * z))) γ := by simpa using h0 0
  set ν := Measure.tilted γ fun z => t * U (s * z) with hν
  have hS : integrableExpSet id ν = univ := eq_univ_of_forall fun a => by
    refine (integrable_tilted_iff h00 _).2 ((h0 a).congr
      (ae_of_all _ fun z => ?_))
    simp only [id_eq, smul_eq_mul, Real.exp_add]
  have hin (a : ℝ) : a ∈ interior (integrableExpSet id ν) := by simp [hS]
  have hK (a : ℝ) : AnalyticAt ℝ (cgf id ν) a := analyticAt_cgf (hin a)
  have hdiv (x : ℝ) : HasDerivAt (fun x : ℝ => x / s) (1 / s) x := (hasDerivAt_id x).div_const s
  have h1 (x : ℝ) : deriv smooth[U, s, t] x =
      t⁻¹ * (deriv (cgf id ν) (x / s) - x / s) * (1 / s) := by
    rw [funext (smooth_eq_cgf hU hD hs ht)]
    refine ((((((hdiv x).pow 2).div_const 2).neg.add_const _).add
      ((hK (x / s)).differentiableAt.hasDerivAt.comp x (hdiv x))).const_mul t⁻¹).deriv.trans ?_
    push_cast
    ring
  have h2 : HasDerivAt (fun x => t⁻¹ * (deriv (cgf id ν) (x / s) - x / s) * (1 / s))
      (t⁻¹ * (deriv (deriv (cgf id ν)) (x / s) * (1 / s) - 1 / s) * (1 / s)) x :=
    ((((hK (x / s)).deriv.differentiableAt.hasDerivAt.comp x (hdiv x)).sub
      (hdiv x)).const_mul t⁻¹).mul_const (1 / s)
  have h3 := variance_tilted_mul (hin (x / s))
  rw [hν, tilted_tilted h00, ← hν] at h3
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h3
  rw [funext h1, h2.deriv, ← h3]
  simp only [Pi.add_def, id_eq]
  ring

/-- **Smoothing preserves the concavity of the derivative on `[0, ∞)`.** Let `U` be an even function
with bounded first two derivatives, and let `U''` decrease on `[0, ∞)`. For `t ≥ 0` the second
derivative of `x ↦ t⁻¹ log 𝔼 exp (t U(x + s G))`, with a standard Gaussian variable `G`, decreases
on `[0, ∞)`. For `t = 0` the function is `x ↦ 𝔼 U(x + s G)`. -/
theorem antitoneOn_deriv_deriv_logMeanExp_comp_add_mul_gaussianReal (hU : Differentiable ℝ U)
    (hD : ∀ x, |deriv U x| ≤ D) (hU' : Differentiable ℝ (deriv U))
    (hD₂ : ∀ x, |deriv (deriv U) x| ≤ D₂) (hUe : U.Even)
    (hanti : AntitoneOn (deriv (deriv U)) (Ici 0)) (ht : 0 ≤ t) (s : ℝ) :
    AntitoneOn (deriv (deriv fun x => logMeanExp (fun z => U (x + s * z)) (gaussianReal 0 1) t))
      (Ici 0) := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simpa only [zero_mul, add_zero, logMeanExp_const] using hanti
  rw [← smooth_abs U]
  have hs := abs_pos.2 hs0
  generalize |s| = s at hs
  have hdiv {x y : ℝ} (hxy : x ≤ y) : x / s ≤ y / s := div_le_div_of_nonneg_right hxy hs.le
  rcases ht.eq_or_lt with rfl | ht
  · have he (y : ℝ) : deriv (deriv U) (-y) = deriv (deriv U) y :=
      TauCeti.deriv_neg_eq_of_eventually_odd (.of_forall fun z =>
        TauCeti.deriv_neg_eq_neg_of_eventually_even (.of_forall hUe))
    have h := antitoneOn_integral_tilted_add_mul (ν := gaussianReal 0 1)
      (φ := fun z => deriv (deriv U) (s * z)) (g := fun z => 0 * U (s * z))
      (fun z => by rw [mul_neg, he]) (fun z => by simp only [zero_mul])
      (fun a ha b hb hab => hanti (mul_nonneg hs.le ha) (mul_nonneg hs.le hb)
        (mul_le_mul_of_nonneg_left hab hs.le))
      (integrable_exp_mul_comp hU hD s 0)
      fun x => integrable_mul_exp_mul_comp hU hD s 0 x
        ((measurable_deriv (deriv U)).comp (by fun_prop)) fun _ => hD₂ _
    intro x hx y hy hxy
    rw [deriv_deriv_smooth_zero hU hD hU' hD₂ hs.ne', deriv_deriv_smooth_zero hU hD hU' hD₂ hs.ne']
    exact h (div_nonneg hx hs.le) (div_nonneg hy hs.le) (hdiv hxy)
  · have h := antitoneOn_variance_tilted_add_mul_gaussianReal
      (lipschitzWith_mul_comp_mul hU hD s t) (fun z => by rw [mul_neg, hUe])
      fun p₁ p₂ q₁ q₂ hp hq => by
        have h := hUe.add_add_le_of_antitoneOn_deriv_deriv hU hU' hanti
          (p₁ := s * p₁) (p₂ := s * p₂) (q₁ := s * q₁) (q₂ := s * q₂)
          (by simpa only [abs_mul] using mul_le_mul_of_nonneg_left hp (abs_nonneg s))
          (by simpa only [abs_mul] using mul_le_mul_of_nonneg_left hq (abs_nonneg s))
        simpa only [mul_add, mul_sub] using mul_le_mul_of_nonneg_left h ht.le
    intro x hx y hy hxy
    rw [deriv_deriv_smooth hU hD hs.ne' ht.ne', deriv_deriv_smooth hU hD hs.ne' ht.ne']
    have h1 := h (div_nonneg hx hs.le) (div_nonneg hy hs.le) (hdiv hxy)
    dsimp only at h1
    gcongr

end ProbabilityTheory
