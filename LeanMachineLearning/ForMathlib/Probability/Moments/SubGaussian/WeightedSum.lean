/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
public import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.Square

/-!
# Square-exponential moment of a weighted sum of bounded centred variables

For independent real random variables `X i` with values in `[-1, 1]` and mean zero, and real
weights `a i` with `∑ a i ^ 2 ≤ c`, `exp ((∑ X i a i)² / (4 c))` is integrable with mean at most
`√2` (`integrable_exp_sq_sum_mul_div_and_integral_le`). This is the form of Talagrand's (A.24)
used for one magnetization coordinate in Lemma 4.5.7 (signs `X i`, spins `a i`, `c = N`); it was
first written there (`SpinGlasses/Talagrand/Hopfield/MaxMagnetization.lean`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [Fintype ι]

/-- **Square-exponential moment of a weighted sum.** For independent `X i` with values in
`[-1, 1]` and mean zero, and weights with `∑ a i ^ 2 ≤ c`, the function
`exp ((∑ X i a i)² / (4 c))` is integrable and its mean is at most `√2`. (For `c = 0` all weights
vanish and the integrand is `1`.) The proof specializes the square-exponential bound adapted
from TauCeti in `HasSubgaussianMGF.integrable_exp_sq_div_and_integral_le`. -/
theorem integrable_exp_sq_sum_mul_div_and_integral_le [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hind : iIndepFun X P) (hm : ∀ i, AEMeasurable (X i) P)
    (hb : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (-1 : ℝ) 1) (h0 : ∀ i, ∫ ω, X i ω ∂P = 0)
    (a : ι → ℝ) {c : ℝ} (ha : ∑ i, a i ^ 2 ≤ c) :
    Integrable (fun ω => Real.exp ((∑ i, X i ω * a i) ^ 2 / (4 * c))) P ∧
    ∫ ω, Real.exp ((∑ i, X i ω * a i) ^ 2 / (4 * c)) ∂P ≤ √2 := by
  have hc₀ := (Finset.sum_nonneg (fun i _ => sq_nonneg (a i))).trans ha
  rcases hc₀.eq_or_lt with hc | hc
  · subst c
    norm_num
  have h := hasSubgaussianMGF_sum_const_mul_of_mem_Icc_of_integral_eq_zero hind
    (s := Finset.univ) a (fun i _ => hm i) (fun i _ => hb i) (fun i _ => h0 i)
  have hproxy : (∑ i, (a i ^ 2).toNNReal) ≤ c.toNNReal := by
    rw [← NNReal.coe_le_coe, NNReal.coe_sum, Real.coe_toNNReal _ hc.le]
    simpa only [Real.coe_toNNReal _ (sq_nonneg _)] using ha
  have hi := (h.mono hproxy).integrable_exp_sq_div_and_integral_le (by positivity)
  simpa only [mul_comm (a _), Real.coe_toNNReal _ hc.le] using hi

end ProbabilityTheory
