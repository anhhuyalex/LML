/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConstantPath
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetricEquation
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetricInstability
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.TanhSecondMoment
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp
import TauCeti.Probability.Distributions.Gaussian.Poincare
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables

/-!
# Replica symmetry fails for even activations

Let `F x = log 𝔼 exp f(x + √(1 - q) ξ)`. If a constant overlap path `q = 𝔼 tanh² (z √r)` with
`r > 0` minimizes the variational formula of the Ising perceptron, then `r = α 𝔼 F'(√q z)²`, which
is the second replica-symmetric equation (`ReplicaSymmetricEquation`). For an even activation `f`
the function `F'` is odd, and the Gaussian Poincaré inequality gives
`𝔼 F'(√q z)² ≤ q 𝔼 F''(√q z)²`. The corresponding inequality for `tanh` is strict:
`q < r 𝔼 (1 - tanh² (z √r))²`. The product of the three inequalities is

`1 < α 𝔼 F''(√q z)² 𝔼 (1 - tanh² (z √r))²`,

so the constant path is beyond the Almeida–Thouless line and is not a minimizer. Hence, for an even
activation, the only constant path that can be a minimizer is `0`, and it is not one if
`α F''(0)² > 1`. No numerical computation is needed.

The example is `f x = log cosh (β x)`, where `F''(0) = β²`. For this activation the partition
function of the perceptron is the one of a bipartite model with two groups of `±1` spins. So for
`α β⁴ > 1` no constant path is a minimizer.

## Main results

* `SpinGlasses.one_lt_mul_integral_mul_integral_of_even`: for an even activation the inequality
  `r ≤ α 𝔼 F'(√q z)²` implies the instability condition.
* `SpinGlasses.perceptronParisiValue_lt_const_of_even`: for an even activation a constant path
  `q > 0` is not a minimizer, and `q = 0` is not one if `α F''(0)² > 1`.
* `SpinGlasses.perceptronParisiValue_lt_const_log_cosh`: the example `f x = log cosh (β x)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

variable {f : ℝ → ℝ} {C α β q r : ℝ}

/-! ### Even activations -/

/-- The mean of the square of the derivative of an even function, by the Gaussian Poincaré
inequality: `𝔼 F'(s z)² ≤ s² 𝔼 F''(s z)²`. -/
theorem integral_deriv_sq_le_of_even {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {D D₂ : ℝ}
    (hD : ∀ x, |deriv F x| ≤ D) (hD₂ : ∀ x, |deriv (deriv F) x| ≤ D₂) (he : ∀ x, F (-x) = F x)
    (s : ℝ) : ∫ z, deriv F (s * z) ^ 2 ∂gaussianReal 0 1 ≤
      s ^ 2 * ∫ z, deriv (deriv F) (s * z) ^ 2 ∂gaussianReal 0 1 := by
  obtain ⟨-, -, h1⟩ := (contDiff_succ_iff_deriv (n := 1)).1 hF
  have hodd (x : ℝ) : deriv F (-x) = -deriv F x := by
    have h := deriv_comp_neg (f := F) (x := x)
    rw [funext he] at h
    rw [h, neg_neg]
  have hd (z : ℝ) : deriv (fun z => deriv F (s * z)) z = s * deriv (deriv F) (s * z) := by
    have h := ((h1.differentiable one_ne_zero (s * z)).hasDerivAt.comp z
      ((hasDerivAt_id z).const_mul s)).deriv
    rw [mul_one, mul_comm] at h
    exact h
  have h := TauCeti.Probability.variance_le_integral_deriv_sq_gaussianReal
    (f := fun z => deriv F (s * z)) (h1.comp (contDiff_const.mul contDiff_id))
    ⟨D, fun z => hD _⟩ ⟨|s| * D₂, fun z => by
      rw [hd, abs_mul]; exact mul_le_mul_of_nonneg_left (hD₂ _) (abs_nonneg s)⟩
  have h0 : ∫ z, deriv F (s * z) ∂gaussianReal 0 1 = 0 := by
    have h2 := integral_neg_eq_self (fun z => deriv F (s * z)) (gaussianReal 0 1)
    simp only [mul_neg, hodd, integral_neg] at h2
    linarith
  have hm : Continuous fun z => deriv F (s * z) := h1.continuous.comp (continuous_const_mul s)
  rw [variance_of_integral_eq_zero hm.aemeasurable h0] at h
  simpa only [hd, mul_pow, integral_const_mul] using h

/-- **The instability condition holds at every solution for an even activation.** Let `f` be even
and of bounded oscillation, let `r > 0` and `q = 𝔼 tanh² (z √r)`, and let `r ≤ α 𝔼 F'(√q z)²`, for
example with equality, which is the second replica-symmetric equation. Then
`1 < α 𝔼 F''(√q z)² 𝔼 (1 - tanh² (z √r))²`. -/
theorem one_lt_mul_integral_mul_integral_of_even (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (heven : ∀ x, f (-x) = f x) (hα : 0 ≤ α)
    (hr : 0 < r) (hq : q = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1)
    (h : r ≤ α * ∫ z, deriv (fun x => Real.log (∫ y, Real.exp (f (x + √(1 - q) * y))
      ∂gaussianReal 0 1)) (√q * z) ^ 2 ∂gaussianReal 0 1) :
    1 < α * (∫ z, deriv (deriv fun x => Real.log (∫ y, Real.exp (f (x + √(1 - q) * y))
      ∂gaussianReal 0 1)) (√q * z) ^ 2 ∂gaussianReal 0 1) *
        ∫ z, (1 - Real.tanh (z * √r) ^ 2) ^ 2 ∂gaussianReal 0 1 := by
  have hq01 : q ∈ Ioo (0 : ℝ) 1 := hq ▸ integral_tanh_sq_sqrt_mem_Ioo hr
  obtain ⟨h1, D, D₂, h2⟩ := exists_bounds_deriv_log_integral_exp_comp_add_gaussianReal hf hC
    (s := √(1 - q)) (Real.sqrt_pos.2 (sub_pos.2 hq01.2)).ne'
  have h3 := integral_deriv_sq_le_of_even h1 (fun x => (h2 x).1) (fun x => (h2 x).2) (fun x => by
    rw [← integral_neg_eq_self _ (gaussianReal 0 1)]
    simp only [mul_neg, ← neg_add, heven]) √q
  have h4 := integral_tanh_sq_lt_sq_mul_integral (Real.sqrt_pos.2 hr).ne'
  rw [Real.sq_sqrt hq01.1.le] at h3
  simp only [mul_comm √r, Real.sq_sqrt hr.le, ← hq] at h4
  set A := ∫ z, deriv (deriv fun x => Real.log (∫ y, Real.exp (f (x + √(1 - q) * y))
      ∂gaussianReal 0 1)) (√q * z) ^ 2 ∂gaussianReal 0 1
  set B := ∫ z, (1 - Real.tanh (z * √r) ^ 2) ^ 2 ∂gaussianReal 0 1
  have h5 : r ≤ α * A * q := by linarith [mul_le_mul_of_nonneg_left h3 hα]
  have hA : 0 < α * A := pos_of_mul_pos_left (hr.trans_le h5) hq01.1.le
  have h6 := h5.trans_lt (mul_lt_mul_of_pos_left h4 hA)
  exact lt_of_mul_lt_mul_left (by linarith) hr.le

/-- **The entropy of the constant path** `1` is infinite. -/
theorem isingEntropy_const_one :
    isingEntropy (stepPath 1 (fun p => p) κ[1]) = ⊤ := by
  have hi : Integrable (fun z : ℝ => |z|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl).abs
  have hpos : 0 < ∫ z, |z| ∂gaussianReal 0 1 :=
    integral_pos_of_integrable_nonneg_ne_zero (x := 1) continuous_abs hi
      (fun z => abs_nonneg z) (by simp)
  refine (EReal.eq_top_iff_forall_lt _).2 fun y => ?_
  obtain ⟨r, hy, hr⟩ := (((Real.tendsto_sqrt_atTop.atTop_mul_const hpos).eventually_gt_atTop
    (y + Real.log 2)).and (eventually_ge_atTop 0)).exists
  have h := le_isingEntropy (stepPath 1 (fun p => p) κ[1])
    (isStepPath_const hr)
  have hint : ∫ u in (0 : ℝ)..1, stepPath 1 (fun p => p) κ[r] u *
      stepPath 1 (fun p => p) κ[1] u = r := by
    rw [intervalIntegral.integral_congr (g := fun _ => r) fun u hu => by
      rw [uIcc_of_le zero_le_one] at hu
      simp only [stepPath_const _ hu.1, mul_one]]
    simp
  rw [hint, isingFieldFunctional_of_one_interval (isStepPath_const hr)] at h
  refine (EReal.coe_lt_coe_iff.2 ?_).trans_le h
  have h1 : ∫ z, (√r * |z| - Real.log 2) ∂gaussianReal 0 1 ≤
      ∫ z, Real.log (Real.cosh (√r * z)) ∂gaussianReal 0 1 := by
    refine integral_mono ((hi.const_mul _).sub (integrable_const _))
      (by simpa using integrable_log_cosh_affine_gaussianReal √r 0) fun z => ?_
    have h2 := Real.abs_le_log_two_mul_cosh (√r * z)
    rw [Real.log_two_mul_cosh, abs_mul, abs_of_nonneg (Real.sqrt_nonneg r)] at h2
    linarith
  rw [integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul] at h1
  simp only [integral_const, probReal_univ, one_smul, one_ne_zero, ite_false] at h1 ⊢
  linarith

/-- **For an even activation no constant path `q > 0` is a minimizer.** Let `f` be even, measurable
and of bounded oscillation, for example bounded or Lipschitz. The value of the variational formula
is strictly smaller than the value at every constant path `q ∈ (0, 1]`. The same holds for `q = 0`
if `α F''(0)² > 1`, with `F x = log 𝔼 exp f(x + ξ)`. -/
theorem perceptronParisiValue_lt_const_of_even (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (heven : ∀ x, f (-x) = f x) (hα : 0 ≤ α)
    (hq : q ∈ Icc (0 : ℝ) 1) (h0 : q = 0 → 1 < α * deriv (deriv fun x =>
      Real.log (∫ y, Real.exp (f (x + y)) ∂gaussianReal 0 1)) 0 ^ 2) :
    (perceptronParisiValue f α : EReal) <
      ((α * stepPathRecursion f 1 1 (fun p => p) κ[q] : ℝ) : EReal) +
        isingEntropy (stepPath 1 (fun p => p) κ[q]) := by
  rcases hq.1.eq_or_lt with rfl | hq0
  · have h := perceptronParisiValue_lt_perceptronRSFunctional_of_one_lt (α := α) (r := 0) (q := 0)
      hf hC le_rfl (by simp) (by simpa using h0 rfl)
    rwa [← EReal.coe_lt_coe_iff, coe_perceptronRSFunctional_sub_log_two f α le_rfl (by simp)] at h
  rcases hq.2.eq_or_lt with rfl | hq1
  · rw [isingEntropy_const_one, EReal.coe_add_top]
    exact EReal.coe_lt_top _
  obtain ⟨r, hqr', hqr⟩ := exists_integral_tanh_sq_sqrt_eq ⟨hq0.le, hq1⟩
  have hr := hq0.trans_le hqr'
  replace hqr := hqr.symm
  by_contra hmin
  have h1 := (eq_mul_oneJumpSecondMoment_of_forall_const_le hf hC hr.le (.inr hα) hqr fun v hv =>
    (not_lt.1 hmin).trans (perceptronParisiValue_le_stepPathRecursion_add_isingEntropy hf
      (isBigO_of_oscillation hC) hα (isStepPath_const hv.1) (by simpa using hv.2.le))).le
  rw [oneJumpSecondMoment_self] at h1
  have h2 := perceptronParisiValue_lt_perceptronRSFunctional_of_one_lt hf hC hr.le hqr
    (one_lt_mul_integral_mul_integral_of_even hf hC heven hα hr hqr h1)
  rw [← EReal.coe_lt_coe_iff, coe_perceptronRSFunctional_sub_log_two f α hr.le hqr] at h2
  exact hmin h2

/-- **Failure of replica symmetry for an explicit activation.** For `f x = log cosh (β x)` and
`α β⁴ > 1` no constant path is a minimizer of the variational formula of the Ising perceptron. -/
theorem perceptronParisiValue_lt_const_log_cosh (hα : 1 < α * β ^ 4) (hq : q ∈ Icc (0 : ℝ) 1) :
    (perceptronParisiValue (fun x => Real.log (Real.cosh (β * x))) α : EReal) <
      ((α * stepPathRecursion (fun x => Real.log (Real.cosh (β * x))) 1 1 (fun p => p)
        κ[q] : ℝ) : EReal) +
          isingEntropy (stepPath 1 (fun p => p) κ[q]) := by
  have hα0 : 0 ≤ α := by
    by_contra h
    linarith [mul_nonpos_of_nonpos_of_nonneg (not_le.1 h).le (by positivity : 0 ≤ β ^ 4)]
  refine perceptronParisiValue_lt_const_of_even (C := |β|) (by fun_prop) (fun x y => ?_)
    (fun x => by rw [mul_neg, Real.cosh_neg]) hα0 hq fun _ => ?_
  · refine (Real.abs_log_cosh_sub_log_cosh_le _ _).trans ?_
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg β)
  · have e : (fun x => Real.log (∫ y, Real.exp (Real.log (Real.cosh (β * (x + y))))
        ∂gaussianReal 0 1)) = fun x => Real.log (Real.cosh (β * x)) + β ^ 2 / 2 :=
      funext fun x => by
      simpa only [logMeanExp_one, mul_add] using logMeanExp_log_cosh_gaussianReal (β * x) β
    have h1 (x : ℝ) : HasDerivAt (fun x => Real.log (Real.cosh (β * x)) + β ^ 2 / 2)
        (Real.tanh (β * x) * β) x :=
      ((Real.hasDerivAt_log_cosh (β * x)).comp x (by simpa using (hasDerivAt_id x).const_mul β)
        ).add_const _
    have h2 : HasDerivAt (fun x => Real.tanh (β * x) * β) ((1 - Real.tanh (β * 0) ^ 2) * β * β) 0 :=
      ((Real.hasDerivAt_tanh_one_sub_sq (β * 0)).comp 0
        (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul β)).mul_const β
    rw [e, funext fun x => (h1 x).deriv, h2.deriv]
    simpa [← pow_two, ← pow_mul] using hα

end SpinGlasses
