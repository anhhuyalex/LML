/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianExp
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def

/-!
# The integer moments of a Gaussian partition function

For a centred Gaussian field `X` on a finite set, the moment of order `n` of the partition
function `∑ a, exp (X a + h a)` is the sum over `n` replicas `σ` of
`exp (∑ i, h (σ i) + (∑ i j, 𝔼 X (σ i) X (σ j)) / 2)`. This is the starting point of the
replica method (Krzakala–Zdeborová, (15.14)–(15.19) and (15.62)).

## Main results

* `ProbabilityTheory.integral_sum_exp_pow_of_hasGaussianLaw`: the moment formula.
-/

@[expose] public section

open MeasureTheory Finset Real

namespace ProbabilityTheory

variable {α R Ω : Type*} [Fintype α] [Fintype R] [DecidableEq R] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {X : α → Ω → ℝ}

/-- **The replica formula for the moments of a Gaussian partition function.** -/
theorem integral_sum_exp_pow_of_hasGaussianLaw
    (hX : HasGaussianLaw (fun ω a => X a ω) P) (hX0 : ∀ a, ∫ ω, X a ω ∂P = 0) (h : α → ℝ) :
    ∫ ω, (∑ a, exp (X a ω + h a)) ^ Fintype.card R ∂P =
      ∑ σ : R → α, exp (∑ r, h (σ r) + (∑ r, ∑ r', ∫ ω, X (σ r) ω * X (σ r') ω ∂P) / 2) := by
  have := hX.isProbabilityMeasure
  have hZ (σ : R → α) : HasGaussianLaw (fun ω => ∑ r, X (σ r) ω) P := by
    have := hX.map_fun (∑ r, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α => ℝ) (σ r))
    simpa using this
  have hint (σ : R → α) : ∫ ω, ∏ r, exp (X (σ r) ω + h (σ r)) ∂P =
      exp (∑ r, h (σ r) + (∑ r, ∑ r', ∫ ω, X (σ r) ω * X (σ r') ω ∂P) / 2) ∧
      Integrable (fun ω => ∏ r, exp (X (σ r) ω + h (σ r))) P := by
    have hfun : (fun ω => ∏ r, exp (X (σ r) ω + h (σ r))) =
        fun ω => exp (∑ r, h (σ r)) * exp (1 * ∑ r, X (σ r) ω) := by
      funext ω
      rw [← exp_sum, ← exp_add, sum_add_distrib, one_mul, add_comm]
    have hmean : ∫ ω, ∑ r, X (σ r) ω ∂P = 0 := by
      rw [integral_finsetSum _ fun r _ => (hX.eval (σ r)).integrable]
      simp [hX0]
    have hvar : Var[fun ω => ∑ r, X (σ r) ω; P] =
        ∑ r, ∑ r', ∫ ω, X (σ r) ω * X (σ r') ω ∂P := by
      rw [variance_fun_sum fun r => (hX.eval (σ r)).memLp_two]
      refine sum_congr rfl fun r _ => sum_congr rfl fun r' _ => ?_
      rw [covariance_eq_sub (hX.eval (σ r)).memLp_two (hX.eval (σ r')).memLp_two,
        hX0, zero_mul, sub_zero]
      rfl
    rw [hfun]
    refine ⟨?_, (HasGaussianLaw.integrable_exp_mul_gaussianReal (hZ σ) 1).const_mul _⟩
    rw [integral_const_mul, integral_exp_mul_of_hasGaussianLaw (hZ σ), hmean, hvar,
      ← exp_add]
    ring_nf
  have hpow (ω : Ω) : (∑ a, exp (X a ω + h a)) ^ Fintype.card R =
      ∑ σ : R → α, ∏ r, exp (X (σ r) ω + h (σ r)) := by
    rw [← card_univ, ← prod_const, Fintype.prod_sum]
  simp_rw [hpow]
  rw [integral_finsetSum _ fun σ _ => (hint σ).2]
  exact sum_congr rfl fun σ _ => (hint σ).1

end ProbabilityTheory
