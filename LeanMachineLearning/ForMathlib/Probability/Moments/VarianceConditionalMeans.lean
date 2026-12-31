/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
import Mathlib.Probability.Moments.Covariance
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# The variance of a function of independent variables and its means given one variable

Let `f` be a function of independent variables `x i`. The inequality of Efron and Stein is an upper
bound for its variance. This file proves a lower bound: the variance is at least the sum over `i` of
the variances of the conditional means `𝔼 [f | x i]`. These means are the terms of the first order
in the decomposition of Hoeffding. There is equality if `f` is a sum of functions of one variable.

## Main results

* `ProbabilityTheory.covariance_integral_prod_right`: the covariance of a function of two
  independent variables with its mean over the second variable.
* `ProbabilityTheory.sum_variance_integral_update_le`: the lower bound.

## References

* B. Efron, C. Stein, *The jackknife estimate of variance*, Ann. Statist. 9 (1981), 586–596: the
  decomposition into orthogonal terms.
-/

public section

open MeasureTheory Function Finset

namespace ProbabilityTheory

/-- **The covariance of a function of two independent variables with its mean over the second
variable** is the variance of this mean. -/
theorem covariance_integral_prod_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : α × β → ℝ} (hF : MemLp F 2 (μ.prod ν)) :
    cov[F, fun q => ∫ b, F (q.1, b) ∂ν; μ.prod ν] = Var[fun a => ∫ b, F (a, b) ∂ν; μ] := by
  have hG := (ae_memLp_two_and_memLp_two_integral_prod_right hF).2
  have hG' : MemLp (fun q : α × β => ∫ b, F (q.1, b) ∂ν) 2 (μ.prod ν) :=
    hG.comp_measurePreserving measurePreserving_fst
  have h1 := integral_prod _ (hF.integrable_mul hG')
  have h2 := integral_prod _ (hG'.integrable one_le_two)
  simp only [Pi.mul_apply, integral_mul_const, integral_const, probReal_univ, one_smul] at h1 h2
  rw [covariance_eq_sub hF hG', variance_eq_sub hG, integral_prod F (hF.integrable one_le_two)]
  simp only [Pi.mul_apply, Pi.pow_apply, h1, h2, pow_two]

/-- **A lower bound for the variance of a function of independent variables:** the sum of the
variances of the means of `f` over all variables but one is at most the variance of `f`. -/
theorem sum_variance_integral_update_le {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : MemLp f 2 (Measure.pi μ)) :
    ∑ i, Var[fun x => ∫ y, f (update y i x) ∂Measure.pi μ; μ i] ≤ Var[f; Measure.pi μ] := by
  let g (i : ι) (x : α i) : ℝ := ∫ y, f (update y i x) ∂Measure.pi μ
  have hΦ (i : ι) : MeasurePreserving (fun q : α i × (∀ j, α j) => update q.2 i q.1)
      ((μ i).prod (Measure.pi μ)) (Measure.pi μ) :=
    (TauCeti.measurePreserving_update_prod_pi μ i).comp Measure.measurePreserving_swap
  have hF (i : ι) : MemLp (fun q : α i × (∀ j, α j) => f (update q.2 i q.1)) 2
      ((μ i).prod (Measure.pi μ)) := hf.comp_measurePreserving (hΦ i)
  have hg (i : ι) : MemLp (g i) 2 (μ i) :=
    (ae_memLp_two_and_memLp_two_integral_prod_right (hF i)).2
  have hge (i : ι) : MemLp (fun y : ∀ j, α j => g i (y i)) 2 (Measure.pi μ) :=
    (hg i).comp_measurePreserving (measurePreserving_eval μ i)
  have hcov (i : ι) : cov[f, fun y => g i (y i); Measure.pi μ] = Var[g i; μ i] := by
    have h1 := covariance_map (μ := (μ i).prod (Measure.pi μ))
      (Z := fun q : α i × (∀ j, α j) => update q.2 i q.1) (X := f) (Y := fun y => g i (y i))
      (by rw [(hΦ i).map_eq]; exact hf.aestronglyMeasurable)
      (by rw [(hΦ i).map_eq]; exact (hge i).aestronglyMeasurable) (hΦ i).aemeasurable
    rw [(hΦ i).map_eq] at h1
    rw [h1]
    simp only [Function.comp_def, update_self]
    exact covariance_integral_prod_right (hF i)
  have h := variance_sub hf (memLp_finsetSum' univ fun i _ => hge i)
  rw [covariance_sum_right hge hf, sum_congr rfl fun i _ => hcov i, variance_sum_pi hg] at h
  linarith [variance_nonneg (f - ∑ i, fun y : ∀ j, α j => g i (y i)) (Measure.pi μ)]

end ProbabilityTheory
