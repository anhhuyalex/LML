/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.Probability.Moments.LipschitzVariance
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LogPartitionUniversality

/-!
# The log-partition function of an energy that is linear in real variables

Let `a k` be functions on a finite measure space with `|a k| ≤ A k`. This file collects the basic
properties of the log-partition function `g ↦ log ∫ exp (∑ₖ g k a k) dη` for real variables `g k`:
it is Lipschitz and continuous, and for independent variables with finite second moments its
variance is at most `∑ₖ A k² Var (g k)`. Vectors in Hilbert spaces in place of the numbers `g k` are
in `LogPartitionUniversality.lean`.

## Main results

* `ProbabilityTheory.abs_log_integral_exp_sum_mul_sub_le`: the Lipschitz bound.
* `ProbabilityTheory.continuous_log_integral_exp_sum_mul`: continuity.
* `ProbabilityTheory.memLp_and_variance_log_integral_exp_sum_mul_le`: the bound for the variance.

## References

* S. Boucheron, G. Lugosi, P. Massart, *Concentration inequalities*, 2013, Theorem 3.1: the
  inequality of Efron and Stein.
-/

public section

open MeasureTheory Function
open scoped RealInnerProductSpace

namespace ProbabilityTheory

variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] {η : Measure α} [IsFiniteMeasure η]
  {a : ι → α → ℝ} {A : ι → ℝ}

omit [MeasurableSpace α] in
private lemma sum_inner_eq_sum_mul (x : ι → ℝ) (σ : α) :
    ∑ k, ⟪x k, a k σ⟫ = ∑ k, x k * a k σ := by
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

/-- The exponential of the energy `∑ₖ x k a k` is integrable. -/
theorem integrable_exp_sum_mul_of_ae_abs_le (ha : ∀ k, AEStronglyMeasurable (a k) η)
    (hA : ∀ k, ∀ᵐ σ ∂η, |a k σ| ≤ A k) (x : ι → ℝ) :
    Integrable (fun σ => Real.exp (∑ k, x k * a k σ)) η := by
  simpa only [sum_inner_eq_sum_mul] using integrable_exp_sum_inner_of_ae_norm_le ha hA x

/-- **The log-partition function is Lipschitz** in the coefficients of the energy. -/
theorem abs_log_integral_exp_sum_mul_sub_le [NeZero η] (ha : ∀ k, AEStronglyMeasurable (a k) η)
    (hA : ∀ k, ∀ᵐ σ ∂η, |a k σ| ≤ A k) (x y : ι → ℝ) :
    |Real.log (∫ σ, Real.exp (∑ k, x k * a k σ) ∂η) -
      Real.log (∫ σ, Real.exp (∑ k, y k * a k σ) ∂η)| ≤ ∑ k, |x k - y k| * A k := by
  simpa only [sum_inner_eq_sum_mul, Real.norm_eq_abs] using
    abs_log_integral_exp_sum_inner_sub_le ha hA x y

/-- The log-partition function is continuous in the coefficients of the energy. -/
theorem continuous_log_integral_exp_sum_mul (ha : ∀ k, AEStronglyMeasurable (a k) η)
    (hA : ∀ k, ∀ᵐ σ ∂η, |a k σ| ≤ A k) :
    Continuous fun x : ι → ℝ => Real.log (∫ σ, Real.exp (∑ k, x k * a k σ) ∂η) := by
  simpa only [sum_inner_eq_sum_mul] using continuous_log_integral_exp_sum_inner ha hA

/-- The log-partition function of independent integrable coefficients is integrable. -/
theorem integrable_log_integral_exp_sum_mul (ha : ∀ k, AEStronglyMeasurable (a k) η)
    (hA : ∀ k, ∀ᵐ σ ∂η, |a k σ| ≤ A k) {μ : ι → Measure ℝ} [∀ k, IsProbabilityMeasure (μ k)]
    (hμ : ∀ k, Integrable (fun x => x) (μ k)) :
    Integrable (fun x : ι → ℝ => Real.log (∫ σ, Real.exp (∑ k, x k * a k σ) ∂η))
      (Measure.pi μ) := by
  simpa only [sum_inner_eq_sum_mul] using
    integrable_log_integral_exp_sum_inner ha hA fun k => (hμ k).norm

/-- **The variance of the log-partition function** of independent coefficients with finite second
moments is at most `∑ₖ A k² Var (g k)`. -/
theorem memLp_and_variance_log_integral_exp_sum_mul_le [NeZero η]
    (ha : ∀ k, AEStronglyMeasurable (a k) η) (hA : ∀ k, ∀ᵐ σ ∂η, |a k σ| ≤ A k)
    {μ : ι → Measure ℝ} [∀ k, IsProbabilityMeasure (μ k)]
    (hμ : ∀ k, MemLp (fun x => x) 2 (μ k)) :
    MemLp (fun x : ι → ℝ => Real.log (∫ σ, Real.exp (∑ k, x k * a k σ) ∂η)) 2 (Measure.pi μ) ∧
      Var[fun x : ι → ℝ => Real.log (∫ σ, Real.exp (∑ k, x k * a k σ) ∂η); Measure.pi μ] ≤
        ∑ k, A k ^ 2 * Var[fun x => x; μ k] := by
  classical
  have h := memLp_and_variance_pi_le_of_abs_sub_le (P := μ)
    (continuous_log_integral_exp_sum_mul ha hA).measurable (ψ := fun k x => A k * x)
    (fun k => by fun_prop) (fun k => (hμ k).const_mul _) fun k x y => by
      refine (abs_log_integral_exp_sum_mul_sub_le ha hA _ _).trans ?_
      rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp), update_self, ← mul_sub]
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)).trans_eq
        ((mul_comm _ _).trans (abs_mul _ _).symm)
  exact ⟨h.1, h.2.trans_eq (Finset.sum_congr rfl fun k _ => variance_const_mul _ _ _)⟩

end ProbabilityTheory
