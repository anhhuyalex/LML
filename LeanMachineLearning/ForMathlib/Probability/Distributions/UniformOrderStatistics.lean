/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Variance
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Dirichlet.Moments
import TauCeti.Probability.Distributions.Dirichlet.Spacing
import TauCeti.Probability.Distributions.OrderStatistic.Basic

/-!
# Variances and gaps of the order statistics of a uniform sample

The `k`-th order statistic of `n` independent uniform variables on `[0, 1]` has a beta law, and the
gaps have a Dirichlet law. This file records the variance of an order statistic and the mean square
of a gap. They show how much the bounds of `ProbabilityTheory.memLp_and_variance_orderStatistic_le`
lose for uniform variables.

## Main results

* `ProbabilityTheory.variance_orderStatistic_pi_uniformMeasure`: the variance.
* `ProbabilityTheory.integral_orderStatistic_sub_sq_pi_uniformMeasure`: the mean square of a gap.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 3.3.
-/

open MeasureTheory TauCeti TauCeti.Probability

public section

namespace ProbabilityTheory

variable {n : ℕ}

/-- **The variance of an order statistic of a uniform sample**: for the `k`-th smallest of `n`
variables, counted from `0`, it is `(k + 1) (n - k) / ((n + 1) ^ 2 (n + 2))`. -/
theorem variance_orderStatistic_pi_uniformMeasure (k : Fin n) :
    Var[orderStatistic k; Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1] =
      (k + 1) * (n - k) / ((n + 1) ^ 2 * (n + 2)) := by
  have hk : 0 < (n : ℝ) - k := sub_pos.2 (Nat.cast_lt.2 k.is_lt)
  have h : HasLaw (orderStatistic k) (betaMeasure ((k : ℝ) + 1) ((n : ℝ) - k))
      (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1) :=
    ⟨(measurable_orderStatistic k).aemeasurable, map_orderStatistic_pi_uniformMeasure k⟩
  rw [h.variance_eq, variance_id_betaMeasure (by positivity) hk]
  congr 1
  ring

/-- **The mean square of a gap of a uniform sample** is `2 / ((n + 1) (n + 2))` at every position.
-/
theorem integral_orderStatistic_sub_sq_pi_uniformMeasure {k : ℕ} (hk : k + 1 < n) :
    ∫ x, (orderStatistic ⟨k + 1, hk⟩ x - orderStatistic ⟨k, k.lt_succ_self.trans hk⟩ x) ^ 2
      ∂Measure.pi (fun _ : Fin n ↦ uniformMeasure 0 1) = 2 / ((n + 1) * (n + 2)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h : HasLaw (fun x : Fin (m + 1) → ℝ ↦ (EuclideanSpace.equiv (Fin (m + 1 + 1)) ℝ).symm
      (tupleSpacings 0 1 fun i ↦ orderStatistic i x)) (dirichletMeasure fun _ ↦ 1)
      (Measure.pi fun _ : Fin (m + 1) ↦ uniformMeasure 0 1) := by
    refine ⟨Measurable.aemeasurable ?_, map_tupleSpacings_orderStatistics_pi_uniformMeasure _⟩
    exact (EuclideanSpace.equiv (Fin (m + 1 + 1)) ℝ).symm.continuous.measurable.comp
      ((measurable_tupleSpacings 0 1).comp measurable_orderStatistics)
  have hs (x : Fin (m + 1) → ℝ) :
      tupleSpacings 0 1 (fun i ↦ orderStatistic i x) (⟨k, by omega⟩ : Fin m).castSucc.succ =
        orderStatistic ⟨k + 1, hk⟩ x - orderStatistic ⟨k, k.lt_succ_self.trans hk⟩ x :=
    tupleSpacings_castSucc_succ 0 1 (fun i ↦ orderStatistic i x) ⟨k, by omega⟩
  simp only [← hs, sq]
  refine (h.integral_comp (f := fun y ↦ y (⟨k, by omega⟩ : Fin m).castSucc.succ *
    y (⟨k, by omega⟩ : Fin m).castSucc.succ) (by fun_prop)).trans ?_
  rw [integral_mul_eval_dirichletMeasure fun _ ↦ one_pos, covariance_self (by fun_prop),
    variance_eval_dirichletMeasure fun _ ↦ one_pos]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  field_simp
  ring

end ProbabilityTheory
