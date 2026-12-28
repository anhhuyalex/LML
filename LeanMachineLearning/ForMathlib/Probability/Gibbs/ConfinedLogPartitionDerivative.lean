/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.QuadraticTilt
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Derivative of the logarithm of a confined partition function

Let `e r x` be an exponent on a finite-dimensional real normed space that depends on a real
parameter `r`. If near `r = t` the exponent is at most `A + B ‖x‖ - κ ‖x‖²` with `κ > 0`, and its
derivative in `r` has at most polynomial growth in `x`, then `r ↦ log ∫ exp (e r x)` is
differentiable at `t`, and its derivative is the average of the derivative of `e` under the Gibbs
measure.

## Main results

* `MeasureTheory.hasDerivAt_log_integral_exp_of_confining`: the derivative.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume I, Springer, 2011, Section 3.1.
-/

public section

open Filter Topology

namespace MeasureTheory

/-- **Derivative of the logarithm of a confined partition function.** If, for `r` near `t`, the
exponent `e r` is confined by `A + B ‖x‖ - κ ‖x‖²` and has a derivative in `r` bounded by
`C (1 + ‖x‖) ^ m`, then `r ↦ log ∫ exp (e r x) ∂μ` has at `t` the derivative `∫ e' t x` under the
Gibbs measure `μ.tilted (e t)`. -/
theorem hasDerivAt_log_integral_exp_of_confining {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {κ A B C : ℝ} {m : ℕ} (hκ : 0 < κ) {e e' : ℝ → E → ℝ} {t : ℝ}
    {s : Set ℝ} (hs : s ∈ 𝓝 t) (hem : ∀ r ∈ s, Measurable (e r))
    (hconf : ∀ r ∈ s, ∀ x, e r x ≤ A + B * ‖x‖ - κ * ‖x‖ ^ 2)
    (he' : ∀ r ∈ s, ∀ x, |e' r x| ≤ C * (1 + ‖x‖) ^ m)
    (hd : ∀ x, ∀ r ∈ s, HasDerivAt (fun q => e q x) (e' r x) r) :
    HasDerivAt (fun r => Real.log (∫ x, Real.exp (e r x) ∂μ)) (∫ x, e' t x ∂μ.tilted (e t)) t := by
  have hts : t ∈ s := mem_of_mem_nhds hs
  have hb (n : ℕ) (c : ℝ) : Integrable (fun x : E => c * Real.exp A *
      ((1 + ‖x‖) ^ n * Real.exp (B * ‖x‖ - κ * ‖x‖ ^ 2))) μ :=
    (integrable_one_add_norm_pow_mul_exp hκ B n).const_mul _
  have hexp : ∀ r ∈ s, ∀ x, Real.exp (e r x) ≤
      Real.exp A * Real.exp (B * ‖x‖ - κ * ‖x‖ ^ 2) := fun r hr x => by
    rw [← Real.exp_add, ← add_sub_assoc]
    exact Real.exp_le_exp.2 (hconf r hr x)
  refine hasDerivAt_log_integral_exp_of_dominated (E := e) (E' := e') hs
    (eventually_of_mem hs fun r hr => (hem r hr).exp.aestronglyMeasurable) ?_
    (hb m C)
    (ae_of_all _ fun x r hr => ?_) (ae_of_all _ hd)
  · refine (hb 0 1).mono' (hem t hts).exp.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul, pow_zero, one_mul]
    exact hexp t hts x
  · rw [abs_mul, Real.abs_exp]
    refine (mul_le_mul (he' r hr x) (hexp r hr x) (Real.exp_pos _).le
      ((abs_nonneg _).trans (he' r hr x))).trans_eq ?_
    ring

end MeasureTheory
