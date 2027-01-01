/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Folding an integral onto the positive half-line

Let `μ` be a measure on the line that is symmetric about `0` and has no atom there. The integral of
`f` is then the integral of `f x + f (-x)` over the positive half-line.

## Main results

* `MeasureTheory.integral_eq_setIntegral_Ioi_add_neg`: the formula for any integrable function.
* `integral_eq_two_mul_setIntegral_Ioi_of_even`: the case of an even function.
-/

public section

open MeasureTheory Set

/-- **Folding at `0`.** For a symmetric measure without an atom at `0`, the integral of `f` is the
integral of `f x + f (-x)` over the positive half-line. -/
theorem MeasureTheory.integral_eq_setIntegral_Ioi_add_neg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure ℝ} [μ.IsNegInvariant] (h0 : μ {0} = 0) {f : ℝ → E}
    (hf : Integrable f μ) : ∫ x, f x ∂μ = ∫ x in Ioi 0, (f x + f (-x)) ∂μ := by
  have h1 : ∫ x in Ioi 0, f (-x) ∂μ = ∫ x in Iic 0, f x ∂μ := by
    rw [setIntegral_congr_set (Iio_ae_eq_Iic' h0).symm,
      ← (Measure.measurePreserving_neg μ).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding f (Iio 0)]
    simp only [neg_preimage, Set.neg_Iio, neg_zero]
  have h2 := integral_add_compl measurableSet_Iic hf (s := Iic 0)
  rw [compl_Iic] at h2
  rw [integral_add hf.integrableOn hf.comp_neg.integrableOn, h1, add_comm, h2]

/-- The integral of an even function for a symmetric measure without an atom at `0` is twice the
integral over the positive half-line. -/
theorem integral_eq_two_mul_setIntegral_Ioi_of_even {μ : Measure ℝ} [μ.IsNegInvariant]
    (h0 : μ {0} = 0) {f : ℝ → ℝ} (hf : f.Even) (hi : Integrable f μ) :
    ∫ x, f x ∂μ = 2 * ∫ x in Ioi 0, f x ∂μ := by
  simp only [integral_eq_setIntegral_Ioi_add_neg h0 hi, hf _, ← two_mul, integral_const_mul]
