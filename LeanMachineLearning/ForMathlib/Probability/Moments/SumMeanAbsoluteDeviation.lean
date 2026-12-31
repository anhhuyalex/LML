/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Moments.Variance

/-!
# The mean absolute deviation of a sum of bounded independent variables

The mean absolute deviation is at most the standard deviation. A variable with values in
`[aᵢ, bᵢ]` has variance at most `((bᵢ - aᵢ) / 2)²`, and the variances of pairwise independent
variables add up. The laws of the variables and the intervals can be different.

## Main results

* `ProbabilityTheory.integral_abs_sum_sub_le_sqrt_of_pairwise_indepFun`: the bound for pairwise
  independent variables.
* `ProbabilityTheory.integral_abs_sum_sub_le_sqrt_of_mem_Icc`: the bound for functions of the
  coordinates of a product space.
-/

public section

open MeasureTheory Function

namespace ProbabilityTheory

/-- **The mean absolute deviation of a sum of bounded variables.** The variables `X i` for `i ∈ s`
are pairwise independent, and `X i` has values in `[a i, b i]`. The mean absolute deviation of their
sum is at most `√(∑ i ∈ s, ((b i - a i) / 2) ^ 2)`. -/
theorem integral_abs_sum_sub_le_sqrt_of_pairwise_indepFun {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {s : Finset ι} {a b : ι → ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) P) (h : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (a i) (b i))
    (hi : Set.Pairwise ↑s fun i j => X i ⟂ᵢ[P] X j) :
    ∫ ω, |∑ i ∈ s, X i ω - ∑ i ∈ s, ∫ ω', X i ω' ∂P| ∂P ≤ √(∑ i ∈ s, ((b i - a i) / 2) ^ 2) := by
  have h2 (i) (his : i ∈ s) : MemLp (X i) 2 P :=
    memLp_of_bounded (h i his) (hX i his).aestronglyMeasurable 2
  have e : (fun ω => ∑ i ∈ s, X i ω) = ∑ i ∈ s, X i := by ext ω; simp
  rw [← integral_finsetSum _ fun i his => (h2 i his).integrable one_le_two]
  refine (TauCeti.integral_abs_sub_integral_le_sqrt_variance (memLp_finsetSum _ h2)).trans
    (Real.sqrt_le_sqrt ?_)
  rw [e, IndepFun.variance_sum h2 hi]
  exact Finset.sum_le_sum fun i his => variance_le_sq_of_bounded (h i his) (hX i his)

/-- **The mean absolute deviation of a sum of functions of independent coordinates.** The function
`f i` of the coordinate `i` has values in `[a i, b i]`. -/
theorem integral_abs_sum_sub_le_sqrt_of_mem_Icc {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)]
    {f : ∀ i, α i → ℝ} (hf : ∀ i, AEMeasurable (f i) (μ i)) {a b : ι → ℝ}
    (h : ∀ i, ∀ᵐ x ∂μ i, f i x ∈ Set.Icc (a i) (b i)) :
    ∫ x, |∑ i, f i (x i) - ∑ i, ∫ y, f i y ∂μ i| ∂(Measure.pi μ) ≤
      √(∑ i, ((b i - a i) / 2) ^ 2) := by
  have hm (i : ι) := measurePreserving_eval μ i
  have key := integral_abs_sum_sub_le_sqrt_of_pairwise_indepFun (P := Measure.pi μ)
    (X := fun i x => f i (x i)) (s := Finset.univ) (a := a) (b := b)
    (fun i _ => (hf i).comp_quasiMeasurePreserving (hm i).quasiMeasurePreserving)
    (fun i _ => (hm i).quasiMeasurePreserving.ae (h i))
    fun i _ j _ hij => (iIndepFun_pi hf).indepFun hij
  simpa only [integral_comp_eval (μ := μ) (hf _).aestronglyMeasurable] using key

end ProbabilityTheory
