/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.LogBoundedAverage
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.LogBoundedDeriv
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.OutputChannel

/-!
# The derivatives of the density of a nonlinear channel with Gaussian noise

The output of the channel for the input `s` is `φ (s, A) + Z`, where `Z` is standard Gaussian and
`A` is an independent variable. If `φ` is bounded and has bounded first and second derivatives in
`s`, then the density of the output relative to the law of `Z` has derivatives in `s` that are at
most `C y` times the density, where `C y` is a polynomial in `|y|`. So the derivative of the free
entropy of a generalized linear model along the interpolation exists for these channels.

## Main results

* `ProbabilityTheory.exists_hasLogBoundedDerivs_nonlinearKernel`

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

/-- **The channel with the output `φ (s, A) + Z`.** Here `Z` is standard Gaussian and the
independent variable `A` has the law `P`. If `φ` is bounded by `B`, and its first two derivatives in
`s` exist, are continuous and are bounded by `B'`, then the density of the output relative to the
law of `Z` satisfies the hypotheses of
`ProbabilityTheory.hasDerivAt_integral_integral_mul_log_glm_product`. -/
theorem exists_hasLogBoundedDerivs_nonlinearKernel (hφ : Measurable (Function.uncurry φ))
    (hB : ∀ s a, |φ s a| ≤ B) (hc : ∀ a, ContDiff ℝ 2 fun s => φ s a)
    (h1 : ∀ s a, |deriv (fun s => φ s a) s| ≤ B')
    (h2 : ∀ s a, |deriv (deriv fun s => φ s a) s| ≤ B') : ∃ C m M : ℝ → ℝ,
      (∀ y, HasLogBoundedDerivs (nonlinearKernel P φ y) (C y)) ∧ (∀ y, 0 < m y) ∧
        (∀ y s, nonlinearKernel P φ y s ∈ Icc (m y) (M y)) ∧
          Integrable (fun y => (1 + C y) ^ 2 * (M y * (1 + |log (m y)| + |log (M y)|)))
            (gaussianReal 0 1) := by
  obtain ⟨a₀⟩ : Nonempty A := P.nonempty_of_neZero
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 a₀)
  have hB0' : 0 ≤ B' := (abs_nonneg _).trans (h1 0 a₀)
  set c : ℝ → ℝ := fun y => B' * (|y| + B) with hcdef
  have hb (y s : ℝ) (a : A) : |y - φ s a| ≤ |y| + B := (abs_sub _ _).trans (by linarith [hB s a])
  have hexp (y : ℝ) (a : A) : HasLogBoundedDerivs
      (fun s => exp (y * φ s a - φ s a ^ 2 / 2)) (c y + (c y + B' ^ 2) + c y ^ 2) := by
    have hd := (hc a).differentiable two_ne_zero
    have hd' : Differentiable ℝ (deriv fun s => φ s a) :=
      ((contDiff_succ_iff_deriv (n := 1)).1 (hc a)).2.2.differentiable one_ne_zero
    have e1 : deriv (fun s => y * φ s a - φ s a ^ 2 / 2) =
        fun s => deriv (fun s => φ s a) s * (y - φ s a) := funext fun s =>
      ((((hd s).hasDerivAt.const_mul y).sub (((hd s).hasDerivAt.pow 2).div_const 2)).congr_deriv
        (by simp; ring)).deriv
    refine hasLogBoundedDerivs_exp_of_deriv (by have := hc a; fun_prop) (fun s => ?_) fun s => ?_
    · rw [e1, abs_mul]
      exact mul_le_mul (h1 s a) (hb y s a) (abs_nonneg _) hB0'
    · rw [e1, ((hd' s).hasDerivAt.fun_mul ((hd s).hasDerivAt.const_sub y)).deriv]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul (h2 s a) (hb y s a) (abs_nonneg _) hB0'
      · rw [abs_mul, abs_neg, ← sq]
        exact pow_le_pow_left₀ (abs_nonneg _) (h1 s a) 2
  have hi (y s : ℝ) : Integrable (fun a => exp (y * φ s a - φ s a ^ 2 / 2)) P :=
    integrable_nonlinearKernel hφ hB y s
  refine ⟨fun y => c y + (c y + B' ^ 2) + c y ^ 2, fun y => exp (-(B * |y| + B ^ 2 / 2)),
    fun y => exp (B * |y|), fun y => ?_, fun y => exp_pos _, nonlinearKernel_mem_Icc hφ hB, ?_⟩
  · simp only [funext (nonlinearKernel_def P φ y)]
    exact .integral_real (hexp y) (hi y)
  · refine ((integrable_exp_mul_abs_gaussianReal (m := 0) (v := 1) (4 * B' + 3 * B)).const_mul
      (exp (4 * (B' + B' * B) + B ^ 2 / 2))).mono' ?_ (.of_forall fun y => ?_)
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
    calc _ ≤ (exp (B' + c y) ^ 2) ^ 2 * (exp (B * |y|) * exp (2 * (B * |y|) + B ^ 2 / 2)) := by
          gcongr
          linarith
      _ = _ := by
          simp only [← exp_natCast_mul, ← exp_add, hcdef]
          congr 1
          push_cast
          ring

end ProbabilityTheory
