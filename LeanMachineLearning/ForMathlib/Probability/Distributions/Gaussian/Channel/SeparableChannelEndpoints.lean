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
* `ProbabilityTheory.separableLogZ_congr_ae` and `ProbabilityTheory.separableMean_congr_ae` replace
  features that agree on the hidden signal and almost everywhere in the reference measure.
* `ProbabilityTheory.separableFreeEntropy_congr_ae`: features that agree almost everywhere give the
  same free entropy.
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

section FreeEntropy

variable {α K K₁ K₂ : Type*} [MeasurableSpace α] [Fintype K] [Fintype K₁] [Fintype K₂]
  {ν : Measure α} [IsProbabilityMeasure ν]

/-- **Zero-strength coordinates drop out of the free entropy** (left block). -/
theorem separableFreeEntropy_elim_zero_left {u₂ : K₂ → α → ℝ} (hu₂ : ∀ k, Measurable (u₂ k))
    (a : K₂ → ℝ) (u₁ : K₁ → α → ℝ) :
    separableFreeEntropy ν (Sum.elim (fun _ => 0) a) (Sum.elim u₁ u₂) =
      separableFreeEntropy ν a u₂ := by
  simp only [separableFreeEntropy_def]
  exact integral_congr_ae (.of_forall (integral_separableLogZ_elim_zero_left hu₂ a u₁))

/-- **Zero-strength coordinates drop out of the free entropy** (right block). -/
theorem separableFreeEntropy_elim_zero_right {u₁ : K₁ → α → ℝ} (hu₁ : ∀ k, Measurable (u₁ k))
    (a : K₁ → ℝ) (u₂ : K₂ → α → ℝ) :
    separableFreeEntropy ν (Sum.elim a fun _ => 0) (Sum.elim u₁ u₂) =
      separableFreeEntropy ν a u₁ := by
  simp only [separableFreeEntropy_def]
  exact integral_congr_ae (.of_forall (integral_separableLogZ_elim_zero_right hu₁ a u₂))

omit [IsProbabilityMeasure ν] in
/-- **Features that agree almost everywhere give the same free entropy.** -/
theorem separableFreeEntropy_congr_ae {u u' : K → α → ℝ}
    (h : ∀ᵐ x ∂ν, ∀ k, u k x = u' k x) (a : K → ℝ) :
    separableFreeEntropy ν a u = separableFreeEntropy ν a u' := by
  refine integral_congr_ae ?_
  filter_upwards [h] with ξ hξ
  exact integral_congr_ae (.of_forall (separableLogZ_congr_ae hξ h a))

omit [IsProbabilityMeasure ν] in
/-- The posterior depends on the features at the hidden signal and their almost-everywhere values in
the reference measure. -/
theorem separablePosterior_congr_ae {u u' : K → α → ℝ} {ξ : α} (hξ : ∀ k, u k ξ = u' k ξ)
    (h : ∀ᵐ x ∂ν, ∀ k, u k x = u' k x) (a z : K → ℝ) :
    separablePosterior ν a u ξ z = separablePosterior ν a u' ξ z := by
  simp only [separablePosterior_def, hξ]
  refine tilted_congr ?_
  filter_upwards [h] with x hx
  simp only [hx]

omit [IsProbabilityMeasure ν] in
/-- The posterior means depend on the features at the hidden signal and their almost-everywhere
values in the reference measure. -/
theorem separableMean_congr_ae {u u' : K → α → ℝ} {ξ : α} (hξ : ∀ k, u k ξ = u' k ξ)
    (h : ∀ᵐ x ∂ν, ∀ k, u k x = u' k x) (a z : K → ℝ) :
    separableMean ν a u ξ z = separableMean ν a u' ξ z := by
  funext k
  rw [separableMean_def, separableMean_def, separablePosterior_congr_ae hξ h,
    separablePosterior_def]
  exact integral_congr_ae ((tilted_absolutelyContinuous _ _).ae_le (h.mono fun x hx => hx k))

end FreeEntropy

end ProbabilityTheory
