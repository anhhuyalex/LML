/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiSumSplit
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SeparableChannel

/-!
# Zero-strength coordinates and feature congruence for separable channels

Integrating over independent noise with a common law preserves the log-partition function
when an entire zero-strength block is dropped. The hidden signal can be fixed independently
of the reference measure.

## Main results

* `ProbabilityTheory.integral_separableLogZ_elim_zero_left` and
  `ProbabilityTheory.integral_separableLogZ_elim_zero_right` integrate out zero-strength blocks.
* `ProbabilityTheory.separableLogZ_congr_ae` replaces features that agree on the hidden signal
  and almost everywhere in the reference measure.
-/

@[expose] public section

open MeasureTheory Filter

namespace ProbabilityTheory

variable {α K K₁ K₂ : Type*} [MeasurableSpace α] [Fintype K] [Fintype K₁] [Fintype K₂]
  {ν : Measure α}

/-- Coordinates with strength `0` on the left block do not enter the log-partition function. -/
theorem separableLogZ_elim_zero_left (a : K₂ → ℝ) (u₁ : K₁ → α → ℝ) (u₂ : K₂ → α → ℝ) (ξ : α)
    (z : K₁ ⊕ K₂ → ℝ) :
    separableLogZ ν (Sum.elim (fun _ => 0) a) (Sum.elim u₁ u₂) ξ z =
      separableLogZ ν a u₂ ξ fun k => z (Sum.inr k) := by
  simp [separableLogZ_def, gaussianSignalEnergy_def, separableSignal_def, Fintype.sum_sum_type]

/-- Coordinates with strength `0` on the right block do not enter the log-partition function. -/
theorem separableLogZ_elim_zero_right (a : K₁ → ℝ) (u₁ : K₁ → α → ℝ) (u₂ : K₂ → α → ℝ) (ξ : α)
    (z : K₁ ⊕ K₂ → ℝ) :
    separableLogZ ν (Sum.elim a fun _ => 0) (Sum.elim u₁ u₂) ξ z =
      separableLogZ ν a u₁ ξ fun k => z (Sum.inl k) := by
  simp [separableLogZ_def, gaussianSignalEnergy_def, separableSignal_def, Fintype.sum_sum_type]

variable [IsFiniteMeasure ν] {P : Measure ℝ} [IsProbabilityMeasure P]

/-- Zero-strength coordinates in the left block integrate out of the expected log-partition
function at a fixed signal. -/
theorem integral_separableLogZ_elim_zero_left {u₂ : K₂ → α → ℝ}
    (hu₂ : ∀ k, Measurable (u₂ k)) (a : K₂ → ℝ) (u₁ : K₁ → α → ℝ) (ξ : α) :
    (∫ z, separableLogZ ν (Sum.elim (fun _ => 0) a) (Sum.elim u₁ u₂) ξ z
      ∂Measure.pi (fun _ : K₁ ⊕ K₂ => P)) =
    ∫ z, separableLogZ ν a u₂ ξ z ∂Measure.pi (fun _ : K₂ => P) := by
  simp only [separableLogZ_elim_zero_left]
  exact (measurePreserving_pi_sum_inr (κ₁ := K₁) (κ₂ := K₂)
    P).integral_comp_of_aestronglyMeasurable
    (g := separableLogZ ν a u₂ ξ)
    ((measurable_separableLogZ hu₂ a).comp measurable_prodMk_left).aestronglyMeasurable

/-- Zero-strength coordinates in the right block integrate out of the expected log-partition
function at a fixed signal. -/
theorem integral_separableLogZ_elim_zero_right {u₁ : K₁ → α → ℝ}
    (hu₁ : ∀ k, Measurable (u₁ k)) (a : K₁ → ℝ) (u₂ : K₂ → α → ℝ) (ξ : α) :
    (∫ z, separableLogZ ν (Sum.elim a fun _ => 0) (Sum.elim u₁ u₂) ξ z
      ∂Measure.pi (fun _ : K₁ ⊕ K₂ => P)) =
    ∫ z, separableLogZ ν a u₁ ξ z ∂Measure.pi (fun _ : K₁ => P) := by
  simp only [separableLogZ_elim_zero_right]
  exact (measurePreserving_pi_sum_inl (κ₁ := K₁) (κ₂ := K₂)
    P).integral_comp_of_aestronglyMeasurable
    (g := separableLogZ ν a u₁ ξ)
    ((measurable_separableLogZ hu₁ a).comp measurable_prodMk_left).aestronglyMeasurable

omit [IsFiniteMeasure ν] [IsProbabilityMeasure P] in
/-- The log-partition function depends on the features at the hidden signal and their
almost-everywhere values in the reference measure. -/
theorem separableLogZ_congr_ae {u u' : K → α → ℝ} {ξ : α}
    (hξ : ∀ k, u k ξ = u' k ξ) (h : ∀ᵐ x ∂ν, ∀ k, u k x = u' k x) (a z : K → ℝ) :
    separableLogZ ν a u ξ z = separableLogZ ν a u' ξ z := by
  simp only [separableLogZ_def, gaussianSignalEnergy_def, separableSignal_def, hξ]
  refine congrArg Real.log (integral_congr_ae ?_)
  filter_upwards [h] with x hx
  simp only [hx]

end ProbabilityTheory
