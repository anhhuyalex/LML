/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiSumSplit
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableChannel
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SignalChannel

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
  simp [separableLogZ_def, Fintype.sum_sum_type]

/-- Coordinates with strength `0` on the right block do not enter the log-partition function. -/
theorem separableLogZ_elim_zero_right (a : K₁ → ℝ) (u₁ : K₁ → α → ℝ) (u₂ : K₂ → α → ℝ) (ξ : α)
    (z : K₁ ⊕ K₂ → ℝ) :
    separableLogZ ν (Sum.elim a fun _ => 0) (Sum.elim u₁ u₂) ξ z =
      separableLogZ ν a u₁ ξ fun k => z (Sum.inl k) := by
  simp [separableLogZ_def, Fintype.sum_sum_type]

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
    fun _ => P).integral_comp_of_aestronglyMeasurable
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
    fun _ => P).integral_comp_of_aestronglyMeasurable
    (g := separableLogZ ν a u₁ ξ)
    ((measurable_separableLogZ hu₁ a).comp measurable_prodMk_left).aestronglyMeasurable

omit [IsFiniteMeasure ν] [IsProbabilityMeasure P] in
/-- The log-partition function depends on the features at the hidden signal and their
almost-everywhere values in the reference measure. -/
theorem separableLogZ_congr_ae {u u' : K → α → ℝ} {ξ : α}
    (hξ : ∀ k, u k ξ = u' k ξ) (h : ∀ᵐ x ∂ν, ∀ k, u k x = u' k x) (a z : K → ℝ) :
    separableLogZ ν a u ξ z = separableLogZ ν a u' ξ z := by
  simp only [separableLogZ_def, hξ]
  refine congrArg Real.log (integral_congr_ae ?_)
  filter_upwards [h] with x hx
  simp only [hx]

omit [IsFiniteMeasure ν] [IsProbabilityMeasure P] in
/-- The log-partition function depends on the hidden signal only through `a k * u k ξ`. -/
theorem separableLogZ_congr_signal {u : K → α → ℝ} {a : K → ℝ} {ξ ξ' : α}
    (h : ∀ k, a k * u k ξ = a k * u k ξ') (z : K → ℝ) :
    separableLogZ ν a u ξ z = separableLogZ ν a u ξ' z := by
  simp only [separableLogZ_def, h]

/-- **The log-partition function is nondecreasing in the reference measure.** -/
theorem separableLogZ_mono_measure {ν' : Measure α} [NeZero ν'] (hν : ν' ≤ ν) {u : K → α → ℝ}
    (hu : ∀ k, Measurable (u k)) {B A : ℝ} (hub : ∀ k x, |u k x| ≤ B) (a : K → ℝ)
    (ha : ∀ k, |a k| ≤ A) (ξ : α) (z : K → ℝ) :
    separableLogZ ν' a u ξ z ≤ separableLogZ ν a u ξ z := by
  have := isFiniteMeasure_of_le ν hν
  have hm : Measurable (fun x₁ => ∑ j, (((a j * u j ξ) + z j) * (a j * u j x₁) -
      (a j * u j x₁) ^ 2 / 2)) :=
    (measurable_gaussianSignalEnergy (measurable_separableSignal hu a)).comp
      (measurable_const.prodMk measurable_id)
  have hb := fun x => (abs_le.1 (abs_separableEnergy_le hub a ha ξ z x)).2
  rw [separableLogZ_def, separableLogZ_def]
  exact Real.log_le_log (integral_exp_pos_of_ae_le hm.aemeasurable (ae_of_all _ hb))
    (integral_mono_measure hν (ae_of_all _ fun x => (Real.exp_pos _).le)
      (integrable_exp_of_ae_le hm.aemeasurable (ae_of_all _ hb)))

/-- **Restricting the reference measure can only decrease the expected log-partition function.** -/
theorem integral_separableLogZ_restrict_le [NeZero ν] {S : Set α}
    {u : K → α → ℝ} (hu : ∀ k, Measurable (u k)) {B A : ℝ} (hub : ∀ k x, |u k x| ≤ B)
    (a : K → ℝ) (ha : ∀ k, |a k| ≤ A) (ξ : α) [NeZero (ν.restrict S)] :
    ∫ z, separableLogZ (ν.restrict S) a u ξ z ∂Measure.pi (fun _ : K => gaussianReal 0 1) ≤
      ∫ z, separableLogZ ν a u ξ z ∂Measure.pi fun _ : K => gaussianReal 0 1 :=
  integral_mono (integrable_separableLogZ hu hub a ha ξ) (integrable_separableLogZ hu hub a ha ξ)
    fun z => separableLogZ_mono_measure Measure.restrict_le_self hu hub a ha ξ z

end ProbabilityTheory
