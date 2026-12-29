/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.SumCountable
import LeanMachineLearning.ForMathlib.Probability.Independence.LaplaceTransform
public import TauCeti.Probability.Distributions.Poisson.CountableSum
import TauCeti.Probability.Distributions.Poisson.Laplace
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.LaplaceTransformENNReal

/-!
# The law of a countable sum of independent Poisson variables

Let `X i ~ Po(r i)` be independent, for `i` in a countable index type. The sum `∑ X i`, with values
in `[0, ∞]`, has the law `Po(∑ r i)` if `∑ r i < ∞` and is almost surely infinite otherwise. The
first case is `ProbabilityTheory.iIndepFun.hasLaw_tsum_natCast_poissonMeasure` in Tau Ceti. In the
second case `E exp(-∑ X i) = exp(-(∑ r i) (1 - exp(-1))) = 0`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-- **Countable sums of independent Poisson variables.** If `X i ~ Po(r i)` are independent and
`R = ∑ r i`, then `∑ X i` has the law `Po(R)` if `R < ∞`, and `∑ X i = ∞` almost surely if
`R = ∞`. -/
theorem iIndepFun.hasLaw_tsum_natCast_poissonMeasure_of_tsum_eq {Ω ι : Type*} [MeasurableSpace Ω]
    [Countable ι] {P : Measure Ω} {X : ι → Ω → ℕ} {r : ι → ℝ≥0} (hX : iIndepFun X P)
    (hLaw : ∀ i, HasLaw (X i) Po(r i) P) {R : ℝ≥0∞} (hR : ∑' i, (r i : ℝ≥0∞) = R) :
    HasLaw (fun ω => ∑' i, (X i ω : ℝ≥0∞))
      (if R = ∞ then Measure.dirac ∞ else Po(R.toNNReal).map (Nat.cast : ℕ → ℝ≥0∞)) P := by
  have := hX.isProbabilityMeasure
  split_ifs with h
  · have hcast : Measurable (Nat.cast : ℕ → ℝ≥0∞) := measurable_of_countable _
    have hSm : AEMeasurable (fun ω => ∑' i, (X i ω : ℝ≥0∞)) P :=
      AEMeasurable.tsum fun i => hcast.comp_aemeasurable (hLaw i).aemeasurable
    have hne : 1 - EReal.exp (-((1 : ℝ≥0∞) : EReal)) ≠ 0 := by
      rw [← ENNReal.coe_expNeg]
      exact (tsub_pos_of_lt (ENNReal.expNeg_lt_one one_ne_zero)).ne'
    have hL := (hX.comp (fun _ => (Nat.cast : ℕ → ℝ≥0∞)) fun _ => hcast).lintegral_exp_neg_tsum
      (fun i => hcast.comp_aemeasurable (hLaw i).aemeasurable)
      (c := fun i => r i * (1 - EReal.exp (-((1 : ℝ≥0∞) : EReal)))) fun i => by
        rw [← ENNReal.coe_expNeg, ← ENNReal.coe_expNeg,
          ← TauCeti.Probability.lintegral_expNeg_mul_natCast_poissonMeasure]
        simpa only [Function.comp_apply, one_mul, ← ENNReal.coe_expNeg] using
          (hLaw i).lintegral_comp (f := fun m : ℕ => (ENNReal.expNeg m : ℝ≥0∞))
            (measurable_of_countable _).aemeasurable
    rw [ENNReal.tsum_mul_right, hR, h, ENNReal.top_mul hne] at hL
    refine hasLaw_dirac_of_ae_eq ?_
    have hS0 := (lintegral_eq_zero_iff'
      (EReal.continuous_exp_neg_coe.measurable.comp_aemeasurable hSm)).1 (by simpa using hL)
    filter_upwards [hS0] with ω hω
    simpa using hω
  · have hr : Summable r := ENNReal.tsum_coe_ne_top_iff_summable.1 (hR ▸ h)
    rw [← hR, ← ENNReal.coe_tsum hr, ENNReal.toNNReal_coe]
    exact hX.hasLaw_tsum_natCast_poissonMeasure hLaw hr

end ProbabilityTheory
