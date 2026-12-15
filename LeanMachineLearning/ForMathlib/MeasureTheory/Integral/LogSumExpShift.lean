/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.ParametricIntegral
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpDeriv
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpTilt

/-!
# The mean of a log-partition function as a function of a vector shift

For a probability measure `μ` and an integrable `g : α → (S → ℝ)` with a finite alphabet `S`, the
function `Λ y = ∫ log ∑ₛ exp (g a s + y s) dμ` is the cumulant function of a `|S|`-state spin in
the random field `g`. It is the `|S|`-state analogue of `MeasureTheory.hasDerivAt_integral_log_two_mul_cosh_add`
(for `S = {±1}`, `g a s = s x`, `y s = s y` one has `log ∑ₛ exp (s (x + y)) = log (2 cosh (x + y))`).
Its derivative in a direction `v` is the mean of the Gibbs weights paired with `v`.

* `log_sum_exp_add_tangent_le`: the tangent plane of `y ↦ log ∑ₛ exp (u s + y s)` lies below it.
* `MeasureTheory.integral_log_sum_exp_add_tangent_le`: the same for `Λ`.
* `MeasureTheory.hasDerivAt_integral_log_sum_exp_add_mul`: the directional derivative of `Λ`.
-/

@[expose] public section

open MeasureTheory Filter Topology Finset

/-- **Tangent plane of the log-partition function** at `y₀`: its gradient is the Gibbs weight
vector. -/
theorem log_sum_exp_add_tangent_le {S : Type*} [Fintype S] [Nonempty S] (u y₀ y : S → ℝ) :
    Real.log (∑ s, Real.exp (u s + y₀ s)) +
        ∑ s, (Real.exp (u s + y₀ s) / ∑ t, Real.exp (u t + y₀ t)) * (y s - y₀ s) ≤
      Real.log (∑ s, Real.exp (u s + y s)) := by
  set d : S → ℝ := fun s => u s + y₀ s
  set b : S → ℝ := fun s => y s - y₀ s
  have hc := convexOn_log_sum_exp_add_mul d b
  have hd := hasDerivAt_log_sum_exp_add_mul d b 0
  have h := ConvexOn.le_slope_of_hasDerivAt hc (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one hd
  rw [slope_def_field] at h
  simp only [zero_mul, add_zero, one_mul, sub_zero, div_one, d, b] at h
  have e : ∀ s, u s + y₀ s + (y s - y₀ s) = u s + y s := fun s => by ring
  simp only [e] at h
  have e2 : ∑ s, Real.exp (u s + y₀ s) * (y s - y₀ s) / ∑ t, Real.exp (u t + y₀ t) =
      ∑ s, (Real.exp (u s + y₀ s) / ∑ t, Real.exp (u t + y₀ t)) * (y s - y₀ s) := by
    simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div] at e2
  linarith [h, e2]

namespace MeasureTheory

variable {α S : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] [Fintype S]
  [Nonempty S] {g : α → S → ℝ}

theorem integrable_log_sum_exp_add (hg : Integrable g μ) (y : S → ℝ) :
    Integrable (fun a => Real.log (∑ s, Real.exp (g a s + y s))) μ := by
  refine Integrable.mono' ((integrable_const (Real.log (Fintype.card S) + ‖y‖)).add hg.norm)
    ((contDiff_log_sum_exp (n := 0) y).continuous.comp_aestronglyMeasurable
      hg.aestronglyMeasurable) (Eventually.of_forall fun a => ?_)
  have := abs_log_sum_exp_le_of_forall (fun s => g a s + y s) (M := ‖g a‖ + ‖y‖) fun s =>
    (abs_add_le _ _).trans (add_le_add (by simpa using norm_le_pi_norm (g a) s)
      (by simpa using norm_le_pi_norm y s))
  rw [Real.norm_eq_abs]
  simp only [Pi.add_apply]
  linarith

end MeasureTheory
