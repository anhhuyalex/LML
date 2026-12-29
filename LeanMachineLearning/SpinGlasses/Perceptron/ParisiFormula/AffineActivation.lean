/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePath
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExpGrowth
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.WeightedGaussianRecursion
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathExtension

/-!
# The recursion for an affine activation

For an affine terminal function `f x = a x + c` the Parisi recursion is explicit. One step with the
weight `ζ` and the variance `δ²` adds the constant `a² ζ δ² / 2`. So the value of the recursion at a
monotone path `q : (0, 1) → [0, T]` is `a² (T - ∫ q) / 2 + c`. It depends only on the mean of the
path.

## Main results

* `SpinGlasses.stepPathRecursion_affine`: the value at a step path.
* `SpinGlasses.monotonePathRecursion_affine`: the value at a monotone path.
* `SpinGlasses.deriv_deriv_parisiRecursion_affine`: the second derivatives are zero.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

variable {T : ℝ} {k : ℕ} {ζ p : ℕ → ℝ} {q : ℝ → ℝ}

/-- The recursion for the terminal function `x ↦ a x + c` adds the constant
`a² ∑ p, ζ p * δ p ^ 2 / 2`. -/
theorem parisiRecursion_affine (a c : ℝ) (r : ℕ) (ζ δ : ℕ → ℝ) (x : ℝ) :
    parisiRecursion (fun x => a * x + c) r ζ δ x =
      a * x + (a ^ 2 * (∑ p ∈ Finset.range r, ζ p * δ p ^ 2) / 2 + c) := by
  have h := parisiRecursion_add_affine (f := fun _ => 0) measurable_const
    (isBigO_one_add_abs_of_forall_abs_le (C := 0) fun _ => by simp) a c r ζ δ x
  simpa only [zero_add, parisiRecursion_const] using h

/-- For an affine terminal function the second derivatives of the functions in the recursion are
zero. -/
theorem deriv_deriv_parisiRecursion_affine (a c : ℝ) (r : ℕ) (ζ δ : ℕ → ℝ) (x : ℝ) :
    deriv (deriv (parisiRecursion (fun x => a * x + c) r ζ δ)) x = 0 := by
  have hd (b : ℝ) : deriv (fun x => a * x + b) = fun _ => a := funext fun x => by simp
  rw [funext (parisiRecursion_affine a c r ζ δ), hd, deriv_const]

/-- **The value at a step path for the affine function** `x ↦ a x + c` is
`a² (T - ∫ q) / 2 + c`. -/
theorem stepPathRecursion_affine (a c : ℝ) (h : IsStepPath k ζ p) (hT : p k ≤ T) :
    stepPathRecursion (fun x => a * x + c) T k ζ p =
      a ^ 2 * (T - ∫ u in (0 : ℝ)..1, stepPath k ζ p u) / 2 + c := by
  rw [stepPathRecursion_def, parisiRecursion_affine, ← h.sum_weight_mul_increment T]
  simp only [mul_zero, zero_add]
  refine congrArg (fun s => a ^ 2 * s / 2 + c) (Finset.sum_congr rfl fun i hi => ?_)
  rw [Real.sq_sqrt (h.increment_nonneg hT (Finset.mem_range.1 hi))]

/-- **The value at a monotone path for the affine function** `x ↦ a x + c` is
`a² (T - ∫ q) / 2 + c`. -/
theorem monotonePathRecursion_affine (a c : ℝ) (hq : IsMonotonePath T q) :
    monotonePathRecursion (fun x => a * x + c) T q =
      a ^ 2 * (T - ∫ u in (0 : ℝ)..1, q u) / 2 + c := by
  obtain ⟨ζ, p, -, hp, -, hlim, -⟩ := hq.exists_seq_isStepPath
  have hO : (fun x : ℝ => a * x + c) =O[⊤] fun x => 1 + |x| :=
    isBigO_one_add_abs_of_forall_abs_le_mul (C := |a| + |c|) fun x => by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      nlinarith [mul_nonneg (abs_nonneg c) (abs_nonneg x), abs_nonneg a]
  have h1 := tendsto_stepPathRecursion_monotonePathRecursion (by fun_prop) hO hq
    (fun n => (hp n).1) (fun n => (hp n).2.1) hlim
  have h2 : Tendsto (fun n => ∫ u in (0 : ℝ)..1, stepPath (n + 1) (ζ n) (p n) u) atTop
      (𝓝 (∫ u in (0 : ℝ)..1, q u)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => ?_) hlim)
    rw [← intervalIntegral.integral_sub (hp n).1.monotone_stepPath.intervalIntegrable
      hq.intervalIntegrable]
    exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
  refine tendsto_nhds_unique h1 (Tendsto.congr (fun n =>
    (stepPathRecursion_affine a c (hp n).1 (hp n).2.1).symm) ?_)
  exact (((h2.const_sub T).const_mul (a ^ 2)).div_const 2).add_const c

end SpinGlasses
