/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Rescale
public import LeanMachineLearning.SpinGlasses.Talagrand.DecoupledSystems.SKDecoupled

/-!
# The Gaussian representation of a quadratic spin energy

For any finite index type, any `c ≥ 0` and any field `h`, the sum over spin configurations of
`exp (c / 2 * (∑ σ i)^2 + h * ∑ σ i)` is `2 ^ card ι` times a Gaussian average of
`cosh (√c g + h) ^ card ι`. This is the first display of the proof of Talagrand's Lemma 4.1.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SpinGlasses

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Gaussian linearization of a quadratic spin energy. -/
theorem sum_exp_sq_add_eq_card_pow_mul_integral_cosh_pow {c h : ℝ} (hc : 0 ≤ c) :
    ∑ σ : ι → ℤˣ, Real.exp (c / 2 * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((σ i : ℤ) : ℝ)) =
      2 ^ Fintype.card ι *
        ∫ g, Real.cosh (√c * g + h) ^ Fintype.card ι ∂gaussianReal 0 1 := by
  have key : ∀ σ : ι → ℤˣ, Real.exp (c / 2 * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
      h * ∑ i, ((σ i : ℤ) : ℝ)) =
      ∫ g, Real.exp (∑ i, ((σ i : ℤ) : ℝ) * (√c * g + h)) ∂gaussianReal 0 1 := fun σ => by
    set k : ℝ := ∑ i, ((σ i : ℤ) : ℝ) with hk
    have h1 : ∀ g : ℝ, Real.exp (∑ i, ((σ i : ℤ) : ℝ) * (√c * g + h)) =
        Real.exp (h * k) * Real.exp ((√c * k) * g) := fun g => by
      rw [← Real.exp_add, ← Finset.sum_mul, ← hk]; congr 1; ring
    simp_rw [h1]
    rw [integral_const_mul]
    have := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (√c * k)
    simp only [mgf, id] at this
    rw [this, ← Real.exp_add]
    congr 1
    have : √c ^ 2 = c := Real.sq_sqrt hc
    push_cast
    nlinarith [this]
  have hint : ∀ σ : ι → ℤˣ, Integrable (fun g =>
      Real.exp (∑ i, ((σ i : ℤ) : ℝ) * (√c * g + h))) (gaussianReal 0 1) := fun σ => by
    set k : ℝ := ∑ i, ((σ i : ℤ) : ℝ) with hk
    have h1 : ∀ g : ℝ, Real.exp (∑ i, ((σ i : ℤ) : ℝ) * (√c * g + h)) =
        Real.exp (h * k) * Real.exp ((√c * k) * g) := fun g => by
      rw [← Real.exp_add, ← Finset.sum_mul, ← hk]; congr 1; ring
    simp_rw [h1]
    exact (integrable_exp_mul_gaussianReal (√c * k)).const_mul _
  simp_rw [key]
  rw [← integral_finsetSum _ fun σ _ => hint σ, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  simp only
  rw [decoupled_partition_function_eq (fun _ : ι => √c * g + h), Finset.prod_const,
    Finset.card_univ]

end SpinGlasses
