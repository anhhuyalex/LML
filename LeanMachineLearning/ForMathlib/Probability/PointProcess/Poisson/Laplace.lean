/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Independence.LaplaceTransform
public import LeanMachineLearning.ForMathlib.Probability.PointProcess.Poisson.Basic
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.CompoundLaplace

/-!
# The Laplace functional of a Poisson process

Let `M` be the counting measure of a Poisson process with intensity `Λ = ∑ₙ rₙ νₙ`, built from
independent blocks. For `x ∈ [0, ∞]` the number `exp(-x)` is `EReal.exp (-(x : EReal))`, and
`exp(-∞) = 0`. The Laplace functional is `E exp(-∑ f(x)) = exp(-∫ (1 - exp(-f)) dΛ)`, for every
measurable `f` with values in `[0, ∞]`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section A.10.
* [J. F. C. Kingman, *Poisson Processes*, 1993], Section 3.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ProbabilityTheory

variable {ι S : Type*} [Countable ι] [MeasurableSpace S]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ν : ι → Measure S} [∀ n, IsProbabilityMeasure (ν n)] {r : ι → ℝ≥0}
  {B : ι → Ω → ℕ × (ℕ → S)}

/-- **Laplace functional of a Poisson process.** Let `M` be the counting measure of a Poisson
process with intensity `Λ = ∑ₙ rₙ νₙ`. For every measurable `f` with values in `[0, ∞]`,
`E exp(-∑ f(x)) = exp(-∫ (1 - exp(-f)) dΛ)`, where the sum `∑ f(x) = ∫ f dM` is over the points of
the process. Both sides may be zero. -/
theorem lintegral_exp_neg_lintegral_poissonCountingMeasure (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, EReal.exp (-((∫⁻ s, f s ∂poissonCountingMeasure (fun n => (B n ω).1)
        (fun n l => (B n ω).2 l) : ℝ≥0∞) : EReal)) ∂P =
      EReal.exp (-((∫⁻ s, (1 - EReal.exp (-(f s : EReal)))
        ∂(Measure.sum fun n => (r n : ℝ≥0∞) • ν n) : ℝ≥0∞) : EReal)) := by
  have hT := measurable_sum_range_block hf
  simp_rw [lintegral_poissonCountingMeasure_eq_tsum_sum _ _ hf, lintegral_sum_measure]
  refine (hB.comp _ fun _ => hT).lintegral_exp_neg_tsum
    (fun n => hT.comp_aemeasurable (hlaw n).aemeasurable) fun n => ?_
  exact ((hlaw n).lintegral_comp (EReal.measurable_exp_neg_coe_comp hT).aemeasurable).trans
    (lintegral_exp_neg_sum_poisson_infinitePi (ν n) (r n) hf)

end ProbabilityTheory
