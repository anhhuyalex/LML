/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.CheegerConstant
public import TauCeti.Probability.Distributions.Laplace.Basic

/-!
# The Cheeger constant of the Laplace distribution

On each side of its centre the density of the Laplace distribution with scale `b` is `1 / b` times
the measure of the half-line that points away from the centre. So the quotient of the density and
`min (F, 1 - F)` is `1 / b` at every point, and this is the Cheeger constant.

## Main results

* `ProbabilityTheory.cheegerConstant_laplaceMeasure`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 10.2.
-/

public section

open MeasureTheory Set TauCeti.Probability

namespace ProbabilityTheory

variable {m b : ℝ}

/-- The smaller one of the two tails of the Laplace distribution is `b` times the density. -/
private lemma min_laplaceMeasure_eq (hb : 0 < b) (x : ℝ) :
    min (laplaceMeasure m b (Iic x)) (laplaceMeasure m b (Ioi x)) =
      ENNReal.ofReal b * laplacePDF m b x := by
  have := isProbabilityMeasure_laplaceMeasure hb m
  have hb2 : ENNReal.ofReal b * laplacePDF m b x =
      ENNReal.ofReal (Real.exp (-|x - m| / b) / 2) := by
    rw [laplacePDF_eq_ofReal, ← ENNReal.ofReal_mul hb.le, laplacePDFReal_of_pos hb]
    congr 1
    field
  rw [hb2, ← ofReal_measureReal, ← ofReal_measureReal (s := Ioi x), ← ENNReal.ofReal_min]
  congr 1
  have he : Real.exp (-|x - m| / b) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (abs_nonneg _)) hb.le)
  rcases le_total x m with h | h
  · rw [abs_of_nonpos (sub_nonpos.2 h), neg_neg] at he ⊢
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
      measureReal_Iic_laplaceMeasure_of_le hb h, min_eq_left (by linarith only [he])]
  · rw [abs_of_nonneg (sub_nonneg.2 h)] at he ⊢
    rw [← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi,
      measureReal_Ioi_laplaceMeasure hb h, min_eq_right (by linarith only [he])]

/-- **The Cheeger constant of the Laplace distribution** with scale `b` is `1 / b` (Boucheron,
Lugosi and Massart, Exercise 10.2, there for `b = 1`). -/
theorem cheegerConstant_laplaceMeasure (hb : 0 < b) (m : ℝ) :
    cheegerConstant (laplaceMeasure m b) = (ENNReal.ofReal b)⁻¹ := by
  have := isProbabilityMeasure_laplaceMeasure hb m
  have h0 (x : ℝ) : laplacePDF m b x ≠ 0 := by
    rw [laplacePDF_eq_ofReal]
    exact (ENNReal.ofReal_pos.2 (laplacePDFReal_pos hb m x)).ne'
  have ht (x : ℝ) : laplacePDF m b x ≠ ⊤ := by
    rw [laplacePDF_eq_ofReal]
    exact ENNReal.ofReal_ne_top
  have hbt : ENNReal.ofReal b ≠ 0 := (ENNReal.ofReal_pos.2 hb).ne'
  refine eq_of_forall_le_iff fun κ => ?_
  rw [le_cheegerConstant_iff_ae_le_rnDeriv, ENNReal.le_inv_iff_mul_le]
  have hiff : (∀ᵐ x, κ * min (laplaceMeasure m b (Iic x)) (laplaceMeasure m b (Ioi x)) ≤
      (laplaceMeasure m b).rnDeriv volume x) ↔ ∀ᵐ _ : ℝ, κ * ENNReal.ofReal b ≤ 1 := by
    refine Filter.eventually_congr ((rnDeriv_laplaceMeasure m b).mono fun x hx => ?_)
    rw [hx, min_laplaceMeasure_eq hb, ← mul_assoc]
    nth_rw 2 [← one_mul (laplacePDF m b x)]
    exact ENNReal.mul_le_mul_iff_left (h0 x) (ht x)
  rw [hiff, Filter.eventually_const]

end ProbabilityTheory
