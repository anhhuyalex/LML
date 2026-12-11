/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Moments
public import Mathlib.MeasureTheory.Integral.Pi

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

variable {C β : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace β]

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
  set g : C → ℕ × β → ℝ := fun j z => if j ∈ S then x ^ z.1 else 1 with hg
  have hprod : ∀ ω : C → ℕ × β, x ^ ∑ j ∈ S, (ω j).1 = ∏ j, g j (ω j) := fun ω => by
    simp only [hg]
    rw [Finset.prod_ite_mem univ S, univ_inter, Finset.prod_pow_eq_pow_sum]
  have hint : ∀ j, Integrable (g j) ((poissonMeasure lam).prod ν) := fun j => by
    by_cases hj : j ∈ S
    · simp only [hg, hj, ite_true]
      exact (integrable_pow_poissonMeasure lam x).comp_fst ν
    · simp only [hg, hj, ite_false]
      exact integrable_const _
  have hI : ∀ j, ∫ z, g j z ∂((poissonMeasure lam).prod ν) =
      if j ∈ S then exp (lam * (x - 1)) else 1 := fun j => by
    by_cases hj : j ∈ S
    · simp only [hg, hj, ite_true]
      rw [integral_fun_fst (fun n : ℕ => x ^ n), integral_pow_poissonMeasure]
      simp
    · simp only [hg, hj, ite_false]
      simp
  simp_rw [hprod]
  refine ⟨Integrable.fintype_prod_dep hint, ?_⟩
  rw [integral_fintype_prod_eq_prod]
  simp_rw [hI]
  rw [Finset.prod_ite_mem univ S, univ_inter, Finset.prod_const, ← Real.exp_nat_mul]
  congr 1
  ring

end ProbabilityTheory
