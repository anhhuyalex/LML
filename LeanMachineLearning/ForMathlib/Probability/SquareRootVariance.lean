/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtSub
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.CompoundPoincare
import LeanMachineLearning.ForMathlib.Probability.OneSidedEfronStein

/-!
# The variance of a square root

If the variance of a nonnegative variable grows like its mean, then its square root has a bounded
variance. This file proves this for functions of independent variables whose squared drops add up to
at most `W f`, by the Efron–Stein inequality, and for Poisson variables, by the Poincaré
inequality of the Poisson law.

## Main results

* `ProbabilityTheory.memLp_and_variance_sqrt_pi_le_integral_of_drop_le_mul`,
  `ProbabilityTheory.memLp_and_variance_sqrt_pi_le_integral`.
* `ProbabilityTheory.variance_sqrt_poissonMeasure_le`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercises 3.20 and 3.23.
-/

public section

open Function MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {P : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (P i)] {f : (∀ i, α i) → ℝ}

/-- **The variance of a square root.** Let `f ≥ 0`, and let the sum of the mean squared drops of
`f`, when one coordinate after the other is resampled, be at most `W f` with `W ≥ 0`. Then `√f` is
square integrable and `Var √f ≤ E W`. -/
theorem memLp_and_variance_sqrt_pi_le_integral_of_drop_le_mul {W : (∀ i, α i) → ℝ}
    (hf : Measurable f) (hf0 : 0 ≤ᵐ[Measure.pi P] f) (hW : Integrable W (Measure.pi P))
    (hW0 : 0 ≤ᵐ[Measure.pi P] W)
    (h : ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (f x - f (update x i y)) 0 ^ 2) ∂(P i) ≤ ENNReal.ofReal (W x * f x)) :
    MemLp (fun x ↦ √(f x)) 2 (Measure.pi P) ∧
      Var[fun x ↦ √(f x); Measure.pi P] ≤ ∫ x, W x ∂Measure.pi P :=
  memLp_and_variance_pi_le_integral_of_sum_lintegral_le hf.sqrt hW hW0
    (ae_sum_lintegral_sq_max_sqrt_le hf0 hW0 h)

/-- **The variance of a square root** (Boucheron, Lugosi and Massart, Exercise 3.20, there without
the necessary condition `0 ≤ W`). Let `f ≥ 0`, and let `g i ≤ f` not depend on the coordinate `i`.
If `∑ i, (f - g i)² ≤ W f` with `0 ≤ W`, then `√f` is square integrable and `Var √f ≤ E W`. -/
theorem memLp_and_variance_sqrt_pi_le_integral {g : ι → (∀ i, α i) → ℝ} {W : (∀ i, α i) → ℝ}
    (hf : Measurable f) (hf0 : 0 ≤ᵐ[Measure.pi P] f) (hgi : ∀ i x y, g i (update x i y) = g i x)
    (hgf : ∀ᵐ x ∂Measure.pi P, ∀ i, g i x ≤ f x) (hW : Integrable W (Measure.pi P))
    (hW0 : 0 ≤ᵐ[Measure.pi P] W)
    (h : ∀ᵐ x ∂Measure.pi P, ∑ i, (f x - g i x) ^ 2 ≤ W x * f x) :
    MemLp (fun x ↦ √(f x)) 2 (Measure.pi P) ∧
      Var[fun x ↦ √(f x); Measure.pi P] ≤ ∫ x, W x ∂Measure.pi P := by
  refine memLp_and_variance_sqrt_pi_le_integral_of_drop_le_mul hf hf0 hW hW0 ?_
  filter_upwards [ae_sum_lintegral_sq_max_le_of_le hgi hgf, h] with x h1 h2
  exact h1.trans (ENNReal.ofReal_le_ofReal h2)

end Product

/-- **The variance of the square root of a Poisson variable** (Boucheron, Lugosi and Massart,
Exercise 3.23): `Var √X ≤ r E [1 / (4 X + 1)]` for a Poisson variable `X` with the mean `r`. -/
theorem variance_sqrt_poissonMeasure_le (r : ℝ≥0) :
    Var[fun n : ℕ ↦ √n; poissonMeasure r] ≤
      r * ∫ n : ℕ, 1 / (4 * (n : ℝ) + 1) ∂poissonMeasure r := by
  have hi : Integrable (fun n : ℕ ↦ 1 / (4 * (n : ℝ) + 1)) (poissonMeasure r) :=
    .of_bound .of_discrete 1 (ae_of_all _ fun n ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact (div_le_one (by positivity)).2 (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]))
  have h1 := evariance_poissonMeasure_le r fun n ↦ √n
  have h2 : ∫⁻ n : ℕ, ENNReal.ofReal ((√((n + 1 : ℕ) : ℝ) - √n) ^ 2) ∂poissonMeasure r ≤
      ENNReal.ofReal (∫ n : ℕ, 1 / (4 * (n : ℝ) + 1) ∂poissonMeasure r) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun n ↦ by positivity)]
    refine lintegral_mono fun n ↦ ENNReal.ofReal_le_ofReal ?_
    push_cast
    exact Real.sq_sqrt_add_one_sub_sqrt_le n.cast_nonneg
  have h3 : 0 ≤ ∫ n : ℕ, 1 / (4 * (n : ℝ) + 1) ∂poissonMeasure r :=
    integral_nonneg fun n ↦ by positivity
  refine (ENNReal.toReal_mono (by finiteness) (h1.trans (mul_le_mul_right h2 _))).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal h3, ENNReal.coe_toReal]

end ProbabilityTheory
