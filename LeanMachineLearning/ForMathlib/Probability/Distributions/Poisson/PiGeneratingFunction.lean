/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Moments
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# The generating function of a sum of independent Poisson counts

For independent coordinates `ω j = (n_j, b_j)` with `n_j ~ Po(lam)` and a mark `b_j` of an
independent probability law, the sum of the counts over a set `S` of coordinates has the
generating function `𝔼 x ^ ∑_{j ∈ S} n_j = exp (lam |S| (x - 1))`
(`integrable_and_integral_pow_sum_pi_poissonMeasure_prod`). It is the exponential moment of the
number of terms of the diluted model through a given site (Talagrand, proof of Lemma 6.7.3),
without identifying the law of the sum.
-/

@[expose] public section

open MeasureTheory Real Finset
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {C : Type*} [Fintype C]

/-- **Generating function of independent Poisson counts with different rates and bases.** If the
coordinates `ω j = (n_j, b_j)` are independent with `n_j ~ Po(lam j)` and an independent mark
`b_j ~ ν j` (a probability measure on a space `β j`, possibly different for each `j`), then for a
set `S` of coordinates and bases `x j`, the product `∏_{j ∈ S} x j ^ n_j` is integrable with
integral `exp (∑_{j ∈ S} lam j * (x j - 1))`. -/
theorem integrable_and_integral_prod_pow_pi_poissonMeasure_prod {β : C → Type*}
    [∀ j, MeasurableSpace (β j)] (ν : ∀ j, Measure (β j)) [∀ j, IsProbabilityMeasure (ν j)]
    (lam : C → ℝ≥0) (S : Finset C) (x : C → ℝ) :
    Integrable (fun ω : ∀ j, ℕ × β j => ∏ j ∈ S, x j ^ (ω j).1)
        (Measure.pi fun j => (poissonMeasure (lam j)).prod (ν j)) ∧
      ∫ ω : ∀ j, ℕ × β j, ∏ j ∈ S, x j ^ (ω j).1
          ∂(Measure.pi fun j => (poissonMeasure (lam j)).prod (ν j)) =
        exp (∑ j ∈ S, lam j * (x j - 1)) := by
  classical
  set g : ∀ j, ℕ × β j → ℝ := fun j z => if j ∈ S then x j ^ z.1 else 1 with hg
  have hprod : ∀ ω : ∀ j, ℕ × β j, ∏ j ∈ S, x j ^ (ω j).1 = ∏ j, g j (ω j) := fun ω => by
    simp only [hg]
    rw [Finset.prod_ite_mem univ S, univ_inter]
  have hint : ∀ j, Integrable (g j) ((poissonMeasure (lam j)).prod (ν j)) := fun j => by
    by_cases hj : j ∈ S
    · simp only [hg, hj, ite_true]
      exact (integrable_pow_poissonMeasure (lam j) (x j)).comp_fst (ν j)
    · simp only [hg, hj, ite_false]
      exact integrable_const _
  have hI : ∀ j, ∫ z, g j z ∂((poissonMeasure (lam j)).prod (ν j)) =
      if j ∈ S then exp (lam j * (x j - 1)) else 1 := fun j => by
    by_cases hj : j ∈ S
    · simp only [hg, hj, ite_true]
      rw [integral_fun_fst (fun n : ℕ => x j ^ n), integral_pow_poissonMeasure]
      simp
    · simp only [hg, hj, ite_false]
      simp
  simp_rw [hprod]
  refine ⟨Integrable.fintype_prod_dep hint, ?_⟩
  rw [integral_fintype_prod_eq_prod]
  simp_rw [hI]
  rw [Finset.prod_ite_mem univ S, univ_inter, Real.exp_sum]

variable {β : Type*} [MeasurableSpace β]

/-- **Generating function of a sum of independent Poisson counts.** If the coordinates
`ω j = (n_j, b_j)` are independent with `n_j ~ Po(lam)` and an independent mark `b_j ~ ν`
(a probability measure), then for a set `S` of coordinates the power `x ^ ∑_{j ∈ S} n_j`
is integrable with integral `exp (lam |S| (x - 1))`. -/
theorem integrable_and_integral_pow_sum_pi_poissonMeasure_prod (ν : Measure β)
    [IsProbabilityMeasure ν] (lam : ℝ≥0) (S : Finset C) (x : ℝ) :
    Integrable (fun ω : C → ℕ × β => x ^ ∑ j ∈ S, (ω j).1)
        (Measure.pi fun _ : C => (poissonMeasure lam).prod ν) ∧
      ∫ ω : C → ℕ × β, x ^ ∑ j ∈ S, (ω j).1 ∂(Measure.pi fun _ : C => (poissonMeasure lam).prod ν)
        = exp (lam * S.card * (x - 1)) := by
  have h := integrable_and_integral_prod_pow_pi_poissonMeasure_prod (fun _ : C => ν)
    (fun _ => lam) S (fun _ => x)
  simp only [Finset.prod_pow_eq_pow_sum, Finset.sum_const, nsmul_eq_mul] at h
  rwa [← mul_assoc, mul_comm (S.card : ℝ) (lam : ℝ)] at h

end ProbabilityTheory
