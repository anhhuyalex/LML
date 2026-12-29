/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
import LeanMachineLearning.ForMathlib.Probability.IidCoordinates
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Moments.Variance

/-!
# The mean absolute deviation of a sum of bounded independent variables

The mean absolute deviation is at most the standard deviation. For the sum of `n` independent
variables with values in `[a, b]` and the same law, the variance is at most `n (b - a)² / 4`.

## Main results

* `ProbabilityTheory.integral_abs_sum_sub_le_sqrt_of_mem_Icc`: the bound `√n (b - a) / 2`.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

/-- **The mean absolute deviation of a sum of bounded independent variables.** If `f` has values in
`[a, b]`, then the mean of `|∑ i, f (x i) - n ∫ f|` is at most `√n (b - a) / 2`. -/
theorem integral_abs_sum_sub_le_sqrt_of_mem_Icc {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] [Fintype ι] {f : α → ℝ} (hf : AEMeasurable f μ)
    {a b : ℝ} (h : ∀ᵐ x ∂μ, f x ∈ Set.Icc a b) :
    ∫ x : ι → α, |∑ i, f (x i) - Fintype.card ι * ∫ y, f y ∂μ| ∂(Measure.pi fun _ => μ) ≤
      √(Fintype.card ι) * ((b - a) / 2) := by
  have hab : a ≤ b := h.exists.elim fun x hx => hx.1.trans hx.2
  have hf2 : MemLp f 2 μ := memLp_of_bounded h hf.aestronglyMeasurable 2
  have h2 (i : ι) : MemLp (fun x : ι → α => f (x i)) 2 (Measure.pi fun _ => μ) :=
    hf2.comp_measurePreserving (measurePreserving_eval (fun _ : ι => μ) i)
  have hm : ∫ x : ι → α, ∑ i, f (x i) ∂(Measure.pi fun _ => μ) = Fintype.card ι * ∫ y, f y ∂μ := by
    rw [integral_finsetSum _ fun i _ => (h2 i).integrable one_le_two]
    simp only [integral_comp_eval (μ := fun _ : ι => μ) hf.aestronglyMeasurable, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  have hv := variance_sum_pi (μ := fun _ : ι => μ) (X := fun _ => f) fun _ => hf2
  rw [← hm]
  refine (TauCeti.integral_abs_sub_integral_le_sqrt_variance (memLp_finsetSum _ fun i _ =>
    h2 i)).trans ?_
  rw [← Real.sqrt_sq (div_nonneg (sub_nonneg.2 hab) zero_le_two),
    ← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  have e : (fun x : ι → α => ∑ i, f (x i)) = ∑ i, fun x : ι → α => f (x i) := by
    ext x; simp
  rw [e, hv]
  exact (Finset.sum_le_sum fun i _ => variance_le_sq_of_bounded h hf).trans_eq (by simp)

end ProbabilityTheory
