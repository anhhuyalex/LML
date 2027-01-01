/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableChannel
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiSumSplit

/-!
# The free entropy of a separable channel: transport and independent parts

The free entropy of a separable Gaussian channel does not change under a measure-preserving map of
the signal space. For a signal with two independent parts, each observed through its own channel, it
is the sum of the two free entropies.

## Main results

* `ProbabilityTheory.separableFreeEntropy_congr_mul`
* `ProbabilityTheory.separableLogZ_comp_of_measurePreserving`
* `ProbabilityTheory.separableFreeEntropy_comp_of_measurePreserving`
* `ProbabilityTheory.separableFreeEntropy_prod`
-/

@[expose] public section

open MeasureTheory Real Set

namespace ProbabilityTheory

variable {α β K K₁ K₂ : Type*} [MeasurableSpace α] [MeasurableSpace β] [Fintype K] [Fintype K₁]
  [Fintype K₂]

omit [MeasurableSpace β] [Fintype K₁] [Fintype K₂] in
/-- The free entropy depends on the strengths and the features only through their products. -/
theorem separableFreeEntropy_congr_mul (μ : Measure α) {a a' : K → ℝ} {u u' : K → α → ℝ}
    (h : ∀ k x, a k * u k x = a' k * u' k x) :
    separableFreeEntropy μ a u = separableFreeEntropy μ a' u' := by
  simp only [separableFreeEntropy_def, separableLogZ_def, h]

/-- **Transport of the log-partition function** along a measure-preserving map of the signal
space. -/
theorem separableLogZ_comp_of_measurePreserving {μ : Measure α} {ν : Measure β} {T : α → β}
    (hT : MeasurePreserving T μ ν) {u : K → β → ℝ} (hu : ∀ k, Measurable (u k)) (a : K → ℝ) (x : α)
    (z : K → ℝ) :
    separableLogZ μ a (fun k x => u k (T x)) x z = separableLogZ ν a u (T x) z := by
  simp only [separableLogZ_def]
  refine congrArg Real.log (hT.integral_comp_of_aestronglyMeasurable (g := fun y =>
    exp (∑ j, ((a j * u j (T x) + z j) * (a j * u j y) - (a j * u j y) ^ 2 / 2))) ?_)
  exact (by fun_prop : Measurable _).aestronglyMeasurable

/-- **Transport of the free entropy** along a measure-preserving map of the signal space. -/
theorem separableFreeEntropy_comp_of_measurePreserving {μ : Measure α} {ν : Measure β}
    [IsFiniteMeasure ν] {T : α → β} (hT : MeasurePreserving T μ ν) {u : K → β → ℝ}
    (hu : ∀ k, Measurable (u k)) (a : K → ℝ) :
    separableFreeEntropy μ a (fun k x => u k (T x)) = separableFreeEntropy ν a u := by
  simp only [separableFreeEntropy_def, separableLogZ_comp_of_measurePreserving hT hu]
  exact hT.integral_comp_of_aestronglyMeasurable (g := fun y => ∫ z, separableLogZ ν a u y z
    ∂Measure.pi fun _ : K => gaussianReal 0 1)
    (measurable_integral_separableLogZ hu a).aestronglyMeasurable

variable {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {u₁ : K₁ → α → ℝ} {u₂ : K₂ → β → ℝ} {B : ℝ}

omit [IsProbabilityMeasure μ] in
/-- The Gibbs weight of a channel with bounded features is integrable. -/
private theorem integrable_exp_separableEnergy [IsFiniteMeasure μ] (hu₁ : ∀ k, Measurable (u₁ k))
    (hub₁ : ∀ k x, |u₁ k x| ≤ B) (a : K₁ → ℝ) (ξ : α) (z : K₁ → ℝ) : Integrable
      (fun x => exp (∑ j, ((a j * u₁ j ξ + z j) * (a j * u₁ j x) - (a j * u₁ j x) ^ 2 / 2))) μ := by
  refine .of_bound (by fun_prop : Measurable _).aestronglyMeasurable
    (exp (∑ k, ((‖a‖ * B + |z k|) * (‖a‖ * B) + (‖a‖ * B) ^ 2 / 2))) (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_exp.2 ((le_abs_self _).trans
    (abs_separableEnergy_le hub₁ a (norm_le_pi_norm a) ξ z x))

/-- The log-partition function of two independent channels is the sum of the two log-partition
functions. -/
theorem separableLogZ_prod (hu₁ : ∀ k, Measurable (u₁ k)) (hu₂ : ∀ k, Measurable (u₂ k))
    (hub₁ : ∀ k x, |u₁ k x| ≤ B) (hub₂ : ∀ k x, |u₂ k x| ≤ B) (a₁ : K₁ → ℝ) (a₂ : K₂ → ℝ)
    (ξ : α × β) (z : K₁ ⊕ K₂ → ℝ) :
    separableLogZ (μ.prod ν) (Sum.elim a₁ a₂)
        (Sum.elim (fun k x => u₁ k x.1) fun k x => u₂ k x.2) ξ z =
      separableLogZ μ a₁ u₁ ξ.1 (fun k => z (.inl k)) +
        separableLogZ ν a₂ u₂ ξ.2 fun k => z (.inr k) := by
  simp only [separableLogZ_def, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, exp_add]
  rw [integral_prod_mul (fun x => exp (∑ j, ((a₁ j * u₁ j ξ.1 + z (.inl j)) * (a₁ j * u₁ j x) -
      (a₁ j * u₁ j x) ^ 2 / 2))) fun y => exp (∑ j, ((a₂ j * u₂ j ξ.2 + z (.inr j)) *
      (a₂ j * u₂ j y) - (a₂ j * u₂ j y) ^ 2 / 2)), Real.log_mul
    (integral_exp_pos (integrable_exp_separableEnergy hu₁ hub₁ a₁ ξ.1 _)).ne'
    (integral_exp_pos (integrable_exp_separableEnergy hu₂ hub₂ a₂ ξ.2 _)).ne']

/-- **The free entropy of two independent channels is the sum of the two free entropies.** -/
theorem separableFreeEntropy_prod (hu₁ : ∀ k, Measurable (u₁ k)) (hu₂ : ∀ k, Measurable (u₂ k))
    (hub₁ : ∀ k x, |u₁ k x| ≤ B) (hub₂ : ∀ k x, |u₂ k x| ≤ B) (a₁ : K₁ → ℝ) (a₂ : K₂ → ℝ) :
    separableFreeEntropy (μ.prod ν) (Sum.elim a₁ a₂)
        (Sum.elim (fun k x => u₁ k x.1) fun k x => u₂ k x.2) =
      separableFreeEntropy μ a₁ u₁ + separableFreeEntropy ν a₂ u₂ := by
  have h₁ (ξ : α) := integrable_separableLogZ (ν := μ) hu₁ hub₁ a₁ (norm_le_pi_norm a₁) ξ
  have h₂ (ξ : β) := integrable_separableLogZ (ν := ν) hu₂ hub₂ a₂ (norm_le_pi_norm a₂) ξ
  have hl := measurePreserving_pi_sum_inl (κ₁ := K₁) (κ₂ := K₂) fun _ => gaussianReal 0 1
  have hr := measurePreserving_pi_sum_inr (κ₁ := K₁) (κ₂ := K₂) fun _ => gaussianReal 0 1
  have hz (ξ : α × β) : ∫ z, separableLogZ (μ.prod ν) (Sum.elim a₁ a₂)
      (Sum.elim (fun k x => u₁ k x.1) fun k x => u₂ k x.2) ξ z
        ∂Measure.pi (fun _ : K₁ ⊕ K₂ => gaussianReal 0 1) =
      (∫ z, separableLogZ μ a₁ u₁ ξ.1 z ∂Measure.pi fun _ : K₁ => gaussianReal 0 1) +
        ∫ z, separableLogZ ν a₂ u₂ ξ.2 z ∂Measure.pi fun _ : K₂ => gaussianReal 0 1 := by
    simp only [separableLogZ_prod hu₁ hu₂ hub₁ hub₂]
    refine (integral_add (hl.integrable_comp_of_integrable (h₁ ξ.1))
      (hr.integrable_comp_of_integrable (h₂ ξ.2))).trans ?_
    exact congrArg₂ _ (hl.integral_comp_of_aestronglyMeasurable (h₁ ξ.1).aestronglyMeasurable)
      (hr.integral_comp_of_aestronglyMeasurable (h₂ ξ.2).aestronglyMeasurable)
  have i₁ := integrable_integral_separableLogZ (ν := μ) (ρ := μ) hu₁ hub₁ a₁ (norm_le_pi_norm a₁)
  have i₂ := integrable_integral_separableLogZ (ν := ν) (ρ := ν) hu₂ hub₂ a₂ (norm_le_pi_norm a₂)
  simp only [separableFreeEntropy_def, hz]
  rw [integral_add (i₁.comp_fst ν) (i₂.comp_snd μ), integral_fun_fst
    (fun ξ => ∫ z, separableLogZ μ a₁ u₁ ξ z ∂Measure.pi fun _ : K₁ => gaussianReal 0 1),
    integral_fun_snd
    (fun ξ => ∫ z, separableLogZ ν a₂ u₂ ξ z ∂Measure.pi fun _ : K₂ => gaussianReal 0 1)]
  simp

end ProbabilityTheory
