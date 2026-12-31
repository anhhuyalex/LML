/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import TauCeti.Probability.Distributions.Gumbel.Basic
public import TauCeti.Probability.Moments.SubGamma
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.GammaUpperBounds
import TauCeti.Probability.Distributions.Gumbel.Transforms

/-!
# The Gumbel distribution is sub-gamma

The Gumbel law with location `m` and scale `σ` has the mean `m + σ γ` with the Euler–Mascheroni
constant `γ`, and the variance `π² σ² / 6` (Tau Ceti). Its moment generating function is a value of
the Gamma function, and `Real.log_Gamma_one_sub_le` gives the sub-gamma bound.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 2.28.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace TauCeti.Probability

/-- **The Gumbel distribution is sub-gamma**: with the scale `σ`, the centered variable has the
variance factor `π² σ² / 6`, which is the variance, and the scale factor `σ`. -/
theorem hasSubgammaMGF_sub_gumbelMeasure {m : ℝ} {σ : ℝ≥0} (hσ : 0 < σ) :
    HasSubgammaMGF (fun x : ℝ ↦ x - (m + σ * eulerMascheroniConstant))
      (Real.toNNReal (π ^ 2 / 6) * σ ^ 2) σ (gumbelMeasure m σ) := by
  have hσ' : (0 : ℝ) < σ := hσ
  have hlt {t : ℝ} (ht : σ * t < 1) : t < 1 / σ := by rwa [lt_div_iff₀ hσ', mul_comm]
  have he (t x : ℝ) : exp (t * (x - (m + σ * eulerMascheroniConstant))) =
      exp (-(t * (m + σ * eulerMascheroniConstant))) * exp (t * x) := by
    rw [← exp_add]
    ring_nf
  refine ⟨fun t _ ht1 ↦ ?_, fun t ht ht1 ↦ ?_⟩
  · simp only [he]
    exact ((integrable_exp_mul_id_gumbelMeasure_iff hσ').2 (hlt ht1)).const_mul _
  · have h1 := mgf_id_gumbelMeasure (m := m) hσ' (hlt ht1)
    simp only [mgf, id] at h1
    have h2 := log_Gamma_one_sub_le (mul_nonneg hσ'.le ht) ht1
    simp only [mgf, he]
    rw [integral_const_mul, h1, ← exp_log (Gamma_pos_of_pos (sub_pos.2 ht1)), ← exp_add,
      ← exp_add]
    refine exp_le_exp.2 ?_
    rw [NNReal.coe_mul, NNReal.coe_pow, coe_toNNReal _ (by positivity)]
    have h3 : π ^ 2 / 6 * (σ * t) ^ 2 / (2 * (1 - σ * t)) =
      π ^ 2 / 6 * σ ^ 2 * t ^ 2 / (2 * (1 - σ * t)) := by ring
    linarith

end TauCeti.Probability
