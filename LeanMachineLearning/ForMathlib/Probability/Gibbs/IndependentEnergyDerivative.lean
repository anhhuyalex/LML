/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.ExchangeableDisorder
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FiniteGibbsMeasure
import LeanMachineLearning.ForMathlib.Probability.Gibbs.IndependentEnergyTerms
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax

/-!
# The derivative of the mean free energy in one of the independent energy terms

Let `S` be a finite set of configurations, and let the energy of `s` be a sum `∑ a, u s (x a)` over
independent points `x a` with the same law. The derivative of the mean of `log ∑ s, exp (∑ a, ·)` in
the direction `w` is the mean of the Gibbs average of `∑ a, w s (x a)`. All terms of this sum have
the same mean. If one point is integrated separately, then the derivative is the number of points
times the mean of the average of `w s y` for the Gibbs measure of the other points, tilted by the
energy `u s y` of the fresh point `y`.

## Main results

* `ProbabilityTheory.hasDerivAt_integral_log_sum_exp_iid`: the derivative.
* `ProbabilityTheory.convexOn_integral_log_sum_exp_iid`: convexity in the same parameter.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace ProbabilityTheory

variable {S X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {u w : S → X → ℝ} {B : ℝ}

/-- The mean of the Gibbs average of a sum over independent points is the number of the points times
the mean for one fresh point. -/
private theorem integral_integral_sum_tilted_eq [Finite S] [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (hu : ∀ s, Measurable (u s))
    (hw : ∀ s, Measurable (w s)) (hB : ∀ s x, |w s x| ≤ B) (M : ℕ) :
    ∫ x, ∫ s, ∑ a, w s (x a) ∂((Measure.count : Measure S).tilted fun s => ∑ a, u s (x a))
        ∂(Measure.pi fun _ : Fin (M + 1) => μ) =
      (M + 1 : ℝ) * ∫ x, ∫ y, ∫ s, w s y
        ∂(((Measure.count : Measure S).tilted fun s => ∑ a, u s (x a)).tilted fun s => u s y)
          ∂μ ∂(Measure.pi fun _ : Fin M => μ) := by
  have h (ρ : Measure S) [IsProbabilityMeasure ρ] (g : S → ℝ) :
      ∫ τ : Unit → S, g (τ ()) ∂(Measure.pi fun _ => ρ) = ∫ s, g s ∂ρ :=
    integral_comp_eval (μ := fun _ : Unit => ρ) (measurable_of_finite g).aestronglyMeasurable
  have hp {m : ℕ} (x : Fin m → X) : IsProbabilityMeasure
      ((Measure.count : Measure S).tilted fun s => ∑ a, u s (x a)) :=
    isProbabilityMeasure_tilted .of_finite
  have hp' (x : Fin M → X) (y : X) : IsProbabilityMeasure (((Measure.count : Measure S).tilted
      fun s => ∑ a, u s (x a)).tilted fun s => u s y) := isProbabilityMeasure_tilted .of_finite
  simpa only [h, fun x : Fin (M + 1) → X => h ((Measure.count : Measure S).tilted
      fun s => ∑ a, u s (x a)) fun s => ∑ a, w s (x a),
      fun (x : Fin M → X) (y : X) => h (((Measure.count : Measure S).tilted
        fun s => ∑ a, u s (x a)).tilted fun s => u s y) fun s => w s y] using
    integral_integral_sum_pi_count_tilted_eq_mul_fresh (R := Unit) (μ := μ) hu
      (Φ := fun τ => w (τ ())) (fun _ => hw _) (fun _ => hB _) M

variable [Fintype S] [Nonempty S]

/-- **The derivative of the mean free energy for independent energy terms.** Let `u s` be integrable
and let `w s` be bounded. The derivative at `t = 0` of the mean of `log ∑ s, exp (∑ a, (u + t w))`
for `M + 1` independent points is `M + 1` times the mean of the average of `w s y` for the Gibbs
measure of `M` points, tilted by the energy `u s y` of a fresh point `y`. -/
theorem hasDerivAt_integral_log_sum_exp_iid [MeasurableSpace S] [MeasurableSingletonClass S]
    (hu : ∀ s, Measurable (u s)) (hui : ∀ s, Integrable (u s) μ) (hw : ∀ s, Measurable (w s))
    (hB : ∀ s x, |w s x| ≤ B) (M : ℕ) :
    HasDerivAt (fun t => ∫ x, Real.log (∑ s, Real.exp (∑ a, (u s (x a) + t * w s (x a))))
        ∂(Measure.pi fun _ : Fin (M + 1) => μ))
      ((M + 1 : ℝ) * ∫ x, ∫ y, ∫ s, w s y
        ∂(((Measure.count : Measure S).tilted fun s => ∑ a, u s (x a)).tilted fun s => u s y)
          ∂μ ∂(Measure.pi fun _ : Fin M => μ)) 0 := by
  rw [← integral_integral_sum_tilted_eq hu hw hB M]
  have h := hasDerivAt_integral_log_sum_exp_path (μ := Measure.pi fun _ : Fin (M + 1) => μ)
    (f := fun t x s => ∑ a, (u s (x a) + t * w s (x a))) (f' := fun _ x s => ∑ a, w s (x a))
    (t := 0) (S := Set.univ) (B := fun _ => ((M + 1 : ℕ) : ℝ) * B) univ_mem
    (fun t s => (Finset.measurable_fun_sum _ fun a _ => ((hu s).comp (measurable_pi_apply a)).add
      (((hw s).comp (measurable_pi_apply a)).const_mul t)).aemeasurable)
    (integrable_log_sum_exp fun s => by simpa using integrable_sum_comp_eval fun _ => hui s)
    (fun x t _ s => .fun_sum fun a _ => by
      simpa using ((hasDerivAt_id t).mul_const (w s (x a))).const_add (u s (x a)))
    (integrable_const _) fun x t _ s => ?_
  · simpa only [zero_mul, add_zero] using h
  · exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ => hB s _).trans_eq
      (by simp))

/-- **The mean free energy is convex** in the coefficient of the integrable energy term `w`. -/
theorem convexOn_integral_log_sum_exp_iid (hu : ∀ s, Integrable (u s) μ)
    (hw : ∀ s, Integrable (w s) μ) (M : ℕ) :
    ConvexOn ℝ Set.univ fun t => ∫ x, Real.log (∑ s, Real.exp (∑ a, (u s (x a) + t * w s (x a))))
      ∂(Measure.pi fun _ : Fin M => μ) := by
  refine convexOn_integral_log_sum_exp convex_univ (fun x s => ⟨convex_univ, ?_⟩) fun t _ s =>
    integrable_sum_comp_eval fun _ => (hu s).add ((hw s).const_mul t)
  intro t _ t' _ a b _ _ hab
  refine le_of_eq ?_
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination (- u s (x i)) * hab

end ProbabilityTheory
