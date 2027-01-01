/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.LogBoundedAverage
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.OutputChannel
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.RegularOutputChannel

/-!
# The derivatives of the density of a nonlinear channel with Gaussian noise

The output of the channel for the input `s` is `φ (s, A) + Z`, where `Z` is standard Gaussian and
`A` is an independent variable. If `φ` is bounded and has bounded first and second derivatives in
`s`, then the density of the output relative to the law of `Z` has derivatives in `s` that are at
most `C y` times the density, where `C y` is a polynomial in `|y|`. So the channel is regular, and
the replica-symmetric formula holds for the generalized linear models with these channels.

## Main results

* `ProbabilityTheory.exists_isRegularOutputChannel_nonlinearKernel`: the channel is regular.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
  Section 4, for the hypotheses on `φ`.
-/

public section

open MeasureTheory Real Set

namespace ProbabilityTheory

variable {A : Type*} [MeasurableSpace A] {P : Measure A} [IsProbabilityMeasure P]
  {φ : ℝ → A → ℝ} {B B' : ℝ}

/-- The density of the output `φ (s, A) + Z` relative to the law of `Z` is a probability density. -/
theorem integral_nonlinearKernel (hφ : Measurable (Function.uncurry φ)) (hB : ∀ s a, |φ s a| ≤ B)
    (s : ℝ) : ∫ y, nonlinearKernel P φ y s ∂gaussianReal 0 1 = 1 := by
  have hm : Measurable (φ s) := hφ.comp measurable_prodMk_left
  have hi : Integrable (fun p : ℝ × A => exp (p.1 * φ s p.2 - φ s p.2 ^ 2 / 2))
      ((gaussianReal 0 1).prod P) := by
    refine ((integrable_exp_mul_abs_gaussianReal (m := 0) (v := 1) B).comp_fst P).mono'
      (by fun_prop) (.of_forall fun p => ?_)
    rw [norm_of_nonneg (exp_pos _).le, exp_le_exp]
    have h := mul_le_mul_of_nonneg_left (hB s p.2) (abs_nonneg p.1)
    rw [← abs_mul] at h
    linarith [le_abs_self (p.1 * φ s p.2), sq_nonneg (φ s p.2)]
  simp only [nonlinearKernel_def]
  rw [integral_integral_swap hi]
  have h (a : A) : ∫ y, exp (y * φ s a - φ s a ^ 2 / 2) ∂gaussianReal 0 1 = 1 := by
    simp only [exp_sub, integral_div, mul_comm _ (φ s a), integral_exp_mul_gaussianReal_zero_one]
    exact div_self (exp_pos _).ne'
  simp [h]

/-- The Gaussian density with the mean `h s`, relative to the standard Gaussian density, has
derivatives in `s` that are at most a polynomial in `|y|` times the density. -/
private theorem hasLogBoundedDerivs_exp_mul_sub_sq {h : ℝ → ℝ} (hB' : 0 ≤ B')
    (hB : ∀ s, |h s| ≤ B) (hc : ContDiff ℝ 2 h) (h1 : ∀ s, |deriv h s| ≤ B')
    (h2 : ∀ s, |deriv (deriv h) s| ≤ B') (y : ℝ) :
    HasLogBoundedDerivs (fun s => exp (y * h s - h s ^ 2 / 2))
      (B' * (|y| + B) + (B' * (|y| + B) + B' ^ 2) + (B' * (|y| + B)) ^ 2) := by
  have hb (s : ℝ) : |y - h s| ≤ |y| + B := (abs_sub _ _).trans (by linarith [hB s])
  have hd := hc.differentiable two_ne_zero
  have hd' : Differentiable ℝ (deriv h) :=
    ((contDiff_succ_iff_deriv (n := 1)).1 hc).2.2.differentiable one_ne_zero
  have e1 : deriv (fun s => y * h s - h s ^ 2 / 2) = fun s => deriv h s * (y - h s) :=
    funext fun s => ((((hd s).hasDerivAt.const_mul y).sub
      (((hd s).hasDerivAt.pow 2).div_const 2)).congr_deriv (by simp; ring)).deriv
  refine hasLogBoundedDerivs_exp_of_deriv (by fun_prop) (fun s => ?_) fun s => ?_
  · rw [e1, abs_mul]
    exact mul_le_mul (h1 s) (hb s) (abs_nonneg _) hB'
  · rw [e1, ((hd' s).hasDerivAt.fun_mul ((hd s).hasDerivAt.const_sub y)).deriv]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul (h2 s) (hb s) (abs_nonneg _) hB'
    · rw [abs_mul, abs_neg, ← sq]
      exact pow_le_pow_left₀ (abs_nonneg _) (h1 s) 2

/-- **The channel with the output `φ (s, A) + Z` is regular.** Here `Z` is standard Gaussian and the
independent variable `A` has the law `P`. The function `φ` is bounded by `B`, and its first two
derivatives in `s` exist, are continuous and are bounded by `B'`. The density of the output is taken
relative to the law of `Z`. -/
theorem exists_isRegularOutputChannel_nonlinearKernel (hφ : Measurable (Function.uncurry φ))
    (hB : ∀ s a, |φ s a| ≤ B) (hc : ∀ a, ContDiff ℝ 2 fun s => φ s a)
    (h1 : ∀ s a, |deriv (fun s => φ s a) s| ≤ B')
    (h2 : ∀ s a, |deriv (deriv fun s => φ s a) s| ≤ B') : ∃ C m M : ℝ → ℝ,
      IsRegularOutputChannel (gaussianReal 0 1) (nonlinearKernel P φ) C m M := by
  obtain ⟨a₀⟩ : Nonempty A := P.nonempty_of_neZero
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 a₀)
  have hB0' : 0 ≤ B' := (abs_nonneg _).trans (h1 0 a₀)
  set c : ℝ → ℝ := fun y => B' * (|y| + B) with hcdef
  have hexp (y : ℝ) (a : A) := hasLogBoundedDerivs_exp_mul_sub_sq hB0' (fun s => hB s a) (hc a)
    (fun s => h1 s a) (fun s => h2 s a) y
  have hi (y s : ℝ) : Integrable (fun a => exp (y * φ s a - φ s a ^ 2 / 2)) P :=
    integrable_nonlinearKernel hφ hB y s
  refine ⟨fun y => c y + (c y + B' ^ 2) + c y ^ 2, fun y => exp (-(B * |y| + B ^ 2 / 2)),
    fun y => exp (B * |y|), measurable_nonlinearKernel hφ, by fun_prop, by fun_prop, by fun_prop,
    fun y => ?_, fun y => exp_pos _, nonlinearKernel_mem_Icc hφ hB, integral_nonlinearKernel hφ hB,
    ?_⟩
  · simp only [funext (nonlinearKernel_def P φ y)]
    exact .integral_real (hexp y) (hi y)
  · refine ((integrable_exp_mul_abs_gaussianReal (m := 0) (v := 1) (8 * B' + 5 * B)).const_mul
      (exp (8 * (B' + B' * B) + B ^ 2))).mono' ?_ (.of_forall fun y => ?_)
    · simp only [hcdef, log_exp]
      exact (by fun_prop : Continuous _).aestronglyMeasurable
    simp only [log_exp, abs_neg]
    have hy := abs_nonneg y
    rw [abs_of_nonneg (by positivity : 0 ≤ B * |y| + B ^ 2 / 2),
      abs_of_nonneg (by positivity : 0 ≤ B * |y|), norm_of_nonneg (by positivity)]
    have hcy : 0 ≤ c y := by positivity
    have h3 : 1 + (c y + (c y + B' ^ 2) + c y ^ 2) ≤ exp (B' + c y) ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) (add_one_le_exp (B' + c y)) 2
      nlinarith [mul_nonneg hB0' hcy]
    have h4 := add_one_le_exp (2 * (B * |y|) + B ^ 2 / 2)
    calc _ ≤ (exp (B' + c y) ^ 2) ^ 4 *
          (exp (B * |y|) * exp (2 * (B * |y|) + B ^ 2 / 2) ^ 2) := by
          gcongr
          linarith
      _ = _ := by
          simp only [← exp_natCast_mul, ← exp_add, hcdef]
          congr 1
          push_cast
          ring

end ProbabilityTheory
