/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Laplace -- shake: keep

/-!
# The Laplace functional of a Poisson process

Let `M` be the counting measure of a Poisson process with intensity `Λ = ∑ₙ rₙ νₙ`, built from
independent blocks. For `x ∈ [0, ∞]` the number `exp(-x)` is `EReal.exp (-(x : EReal))`, and
`exp(-∞) = 0`. The Laplace functional is `E exp(-∑ f(x)) = exp(-∫ (1 - exp(-f)) dΛ)`, for every
measurable `f` with values in `[0, ∞]`.

The counting measure is a Poisson random measure in the sense of Tau Ceti: the counts of disjoint
sets are independent Poisson variables. The formula is then Tau Ceti's
`TauCeti.Probability.IsPoissonRandomMeasure.laplaceFunctional_eq_expNeg`.

## Main results

* `ProbabilityTheory.isPoissonRandomMeasure_poissonCountingMeasure`: the block construction gives a
  Poisson random measure.
* `ProbabilityTheory.lintegral_exp_neg_lintegral_poissonCountingMeasure`: its Laplace functional.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section A.10.
* [J. F. C. Kingman, *Poisson Processes*, 1993], Section 3.2.
-/

@[expose] public section

open MeasureTheory TauCeti.Probability
open scoped NNReal ENNReal

namespace ProbabilityTheory

variable {ι S : Type*} [Countable ι] [MeasurableSpace S]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ν : ι → Measure S} [∀ n, IsProbabilityMeasure (ν n)] {r : ι → ℝ≥0}
  {B : ι → Ω → ℕ × (ℕ → S)}

/-- The counting measure of independent measurable blocks is a Poisson random measure with intensity
`∑ₙ rₙ νₙ`. -/
theorem isPoissonRandomMeasure_poissonCountingMeasure (hB : iIndepFun B P)
    (hBm : ∀ n, Measurable (B n))
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P) :
    IsPoissonRandomMeasure P
      (fun ω => poissonCountingMeasure (fun n => (B n ω).1) fun n l => (B n ω).2 l)
      (Measure.sum fun n => (r n : ℝ≥0∞) • ν n) := by
  refine isPoissonRandomMeasure_iff.2 ⟨measurable_poissonCountingMeasure_comp hBm,
    fun n A hA hd => ?_, fun A hA hΛ => ?_⟩
  · obtain ⟨h1, h2⟩ := iIndepFun_hasLaw_poissonCountingMeasure_apply ν r hB hlaw rfl
      (fun _ => rfl) (fun i => (hA i).1) hd
    exact ⟨h2, fun i => by simpa only [(hA i).2.ne, ite_false] using h1 i⟩
  · have h := (iIndepFun_hasLaw_poissonCountingMeasure_apply (κ := Unit) ν r hB hlaw rfl
      (fun _ => rfl) (fun _ => hA) Subsingleton.pairwise).1 ()
    rw [ite_eq_left hΛ] at h
    exact h.ae_eq_of_dirac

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
  obtain ⟨C, hCm, hC, hClaw, hBC⟩ := exists_measurable_poissonBlocks_ae_eq hB hlaw
  have h := (isPoissonRandomMeasure_poissonCountingMeasure hC hCm
    hClaw).laplaceFunctional_eq_expNeg hf
  simp only [Measure.laplaceFunctional_def, ENNReal.coe_expNeg] at h
  rw [← h]
  exact lintegral_congr_ae (hBC.mono fun ω hω => by simp only [hω])

end ProbabilityTheory
