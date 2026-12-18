/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Radially nonincreasing functions

Two nonnegative-direction facts about functions which are nonincreasing in the norm: their
convolution is maximal at the origin (the Hardy–Littlewood inequality for a translate), and hence
the mean of such a function under a centred Gaussian only decreases when the Gaussian is shifted.

## Main results

* `MeasureTheory.integral_mul_comp_sub_le_integral_mul`: `∫ f y * g (y - x) ≤ ∫ f y * g y` for `f`
  and `g` nonincreasing in the norm;
* `ProbabilityTheory.integral_comp_add_gaussianReal_le`: `𝔼 w (G + x) ≤ 𝔼 w G` for a centred
  Gaussian `G`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace MeasureTheory

/-- **A symmetric nonincreasing function correlates best with an unshifted one**: if `f` and `g`
are nonincreasing functions of the norm, then `∫ f y * g (y - x) ≤ ∫ f y * g y` for every `x`. -/
theorem integral_mul_comp_sub_le_integral_mul {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [MeasurableAdd E] [MeasurableNeg E] {μ : Measure E}
    [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {f g : E → ℝ} (hf : ∀ y z, ‖y‖ ≤ ‖z‖ → f z ≤ f y)
    (hg : ∀ y z, ‖y‖ ≤ ‖z‖ → g z ≤ g y) (x : E) (h1 : Integrable (fun y => f y * g y) μ)
    (h2 : Integrable (fun y => f y * g (y - x)) μ) :
    ∫ y, f y * g (y - x) ∂μ ≤ ∫ y, f y * g y ∂μ := by
  have heven : ∀ y, g (-y) = g y := fun y =>
    le_antisymm (hg _ _ (norm_neg y).ge) (hg _ _ (norm_neg y).le)
  set D := fun y => f y * g y - f y * g (y - x) with hD
  have hDi : Integrable D μ := h1.sub h2
  have hmp := Measure.measurePreserving_sub_left μ x
  have hemb : MeasurableEmbedding fun y : E => x - y :=
    (MeasurableEquiv.subLeft x).measurableEmbedding
  have hDi' : Integrable (fun y => D (x - y)) μ := (hmp.integrable_comp_emb hemb).2 hDi
  have hsum : 0 ≤ ∫ y, (D y + D (x - y)) ∂μ := by
    refine integral_nonneg fun y => ?_
    have e1 : g (x - y - x) = g y := by rw [sub_sub_cancel_left, heven]
    have e2 : g (x - y) = g (y - x) := by rw [← neg_sub, heven]
    have key : D y + D (x - y) = (f y - f (x - y)) * (g y - g (y - x)) := by
      simp only [hD, e1, e2]
      ring
    rw [Pi.zero_apply, key]
    have hn : ‖x - y‖ = ‖y - x‖ := norm_sub_rev x y
    rcases le_total ‖y‖ ‖x - y‖ with h | h
    · exact mul_nonneg (sub_nonneg.2 (hf _ _ h)) (sub_nonneg.2 (hg _ _ (h.trans_eq hn)))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hf _ _ h))
        (sub_nonpos.2 (hg _ _ (hn.symm.trans_le h)))
  rw [integral_add hDi hDi', hmp.integral_comp hemb D] at hsum
  have h0 : ∫ y, D y ∂μ = ∫ y, f y * g y ∂μ - ∫ y, f y * g (y - x) ∂μ := integral_sub h1 h2
  linarith

end MeasureTheory

namespace ProbabilityTheory

/-- The density of a centred Gaussian is nonincreasing in the absolute value. -/
theorem gaussianPDFReal_zero_le_of_abs_le (v : ℝ≥0) {y z : ℝ} (h : |y| ≤ |z|) :
    gaussianPDFReal 0 v z ≤ gaussianPDFReal 0 v y := by
  simp only [gaussianPDFReal, sub_zero]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (div_le_div_of_nonneg_right
    (neg_le_neg (sq_le_sq.2 h)) (by positivity))) (by positivity)

/-- **Shifting a centred Gaussian lowers the mean of a symmetric nonincreasing function**
(Anderson's inequality on the line). -/
theorem integral_comp_add_gaussianReal_le (v : ℝ≥0) {w : ℝ → ℝ}
    (hw : ∀ y z, |y| ≤ |z| → w z ≤ w y) (hwm : Measurable w) {C : ℝ} (hC : ∀ y, |w y| ≤ C)
    (x : ℝ) : ∫ h, w (h + x) ∂gaussianReal 0 v ≤ ∫ h, w h ∂gaussianReal 0 v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simpa using hw 0 x (by simp)
  simp only [integral_gaussianReal_eq_integral_smul hv, smul_eq_mul]
  have hshift : ∫ h, gaussianPDFReal 0 v h * w (h + x) =
      ∫ y, w y * gaussianPDFReal 0 v (y - x) := by
    rw [← integral_add_right_eq_self (fun y => w y * gaussianPDFReal 0 v (y - x)) x]
    simp only [add_sub_cancel_right, mul_comm (w _)]
  have hint : ∀ p : ℝ → ℝ, Integrable p → Integrable fun y => w y * p y := fun p hp =>
    hp.bdd_mul (c := C) hwm.aestronglyMeasurable (ae_of_all _ fun y => (Real.norm_eq_abs _).trans_le
      (hC y))
  rw [hshift]
  simp only [mul_comm (gaussianPDFReal 0 v _)]
  exact integral_mul_comp_sub_le_integral_mul hw
    (fun y z h => gaussianPDFReal_zero_le_of_abs_le v h) x
    (hint _ (integrable_gaussianPDFReal _ _))
    (hint _ ((integrable_gaussianPDFReal 0 v).comp_sub_right x))

end ProbabilityTheory
