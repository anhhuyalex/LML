/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableChannel
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiSumSplit
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparablePosteriorMoments

/-!
# The free entropy of a separable channel: transport and independent parts

The free entropy of a separable Gaussian channel does not change under a measure-preserving map of
the signal space. For a signal with two independent parts, each observed through its own channel, it
is the sum of the two free entropies, and the same holds for finitely many independent signals. The
features only need to be square-integrable.

## Main results

* `ProbabilityTheory.separableFreeEntropy_congr_mul`
* `ProbabilityTheory.separableLogZ_comp_of_measurePreserving`
* `ProbabilityTheory.separableFreeEntropy_comp_of_measurePreserving`
* `ProbabilityTheory.separableFreeEntropy_prod`
* `ProbabilityTheory.separableFreeEntropy_pi`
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
  {u₁ : K₁ → α → ℝ} {u₂ : K₂ → β → ℝ}

/-- The log-partition function of two independent channels is the sum of the two log-partition
functions. -/
theorem separableLogZ_prod (hu₁ : ∀ k, Measurable (u₁ k)) (hu₂ : ∀ k, Measurable (u₂ k))
    (a₁ : K₁ → ℝ) (a₂ : K₂ → ℝ) (ξ : α × β) (z : K₁ ⊕ K₂ → ℝ) :
    separableLogZ (μ.prod ν) (Sum.elim a₁ a₂)
        (Sum.elim (fun k x => u₁ k x.1) fun k x => u₂ k x.2) ξ z =
      separableLogZ μ a₁ u₁ ξ.1 (fun k => z (.inl k)) +
        separableLogZ ν a₂ u₂ ξ.2 fun k => z (.inr k) := by
  simp only [separableLogZ_def, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, exp_add]
  rw [integral_prod_mul (fun x => exp (∑ j, ((a₁ j * u₁ j ξ.1 + z (.inl j)) * (a₁ j * u₁ j x) -
      (a₁ j * u₁ j x) ^ 2 / 2))) fun y => exp (∑ j, ((a₂ j * u₂ j ξ.2 + z (.inr j)) *
      (a₂ j * u₂ j y) - (a₂ j * u₂ j y) ^ 2 / 2)), Real.log_mul
    (integral_exp_pos (integrable_exp_sum_mul_sub_sq_div_two (by fun_prop) _)).ne'
    (integral_exp_pos (integrable_exp_sum_mul_sub_sq_div_two (by fun_prop) _)).ne']

/-- The free entropy of a channel with square-integrable features as an integral over the signal and
the noise together. -/
theorem separableFreeEntropy_eq_integral_prod {u : K → α → ℝ} (hu : ∀ k, Measurable (u k))
    (h2 : ∀ k, MemLp (u k) 2 μ) (a : K → ℝ) :
    separableFreeEntropy μ a u = ∫ p : α × (K → ℝ), separableLogZ μ a u p.1 p.2
      ∂μ.prod (Measure.pi fun _ => gaussianReal 0 1) := by
  rw [separableFreeEntropy_def, integral_prod _ (integrable_separableLogZ_of_memLp_two hu h2 a)]

/-- **The free entropy of two independent channels is the sum of the two free entropies.** The
features are square-integrable. -/
theorem separableFreeEntropy_prod (hu₁ : ∀ k, Measurable (u₁ k)) (hu₂ : ∀ k, Measurable (u₂ k))
    (h₁ : ∀ k, MemLp (u₁ k) 2 μ) (h₂ : ∀ k, MemLp (u₂ k) 2 ν) (a₁ : K₁ → ℝ) (a₂ : K₂ → ℝ) :
    separableFreeEntropy (μ.prod ν) (Sum.elim a₁ a₂)
        (Sum.elim (fun k x => u₁ k x.1) fun k x => u₂ k x.2) =
      separableFreeEntropy μ a₁ u₁ + separableFreeEntropy ν a₂ u₂ := by
  have i₁ := integrable_separableLogZ_of_memLp_two hu₁ h₁ a₁
  have i₂ := integrable_separableLogZ_of_memLp_two hu₂ h₂ a₂
  have hl := (measurePreserving_fst (μ := μ) (ν := ν)).prod
    (measurePreserving_pi_sum_inl (κ₁ := K₁) (κ₂ := K₂) fun _ => gaussianReal 0 1)
  have hr := (measurePreserving_snd (μ := μ) (ν := ν)).prod
    (measurePreserving_pi_sum_inr (κ₁ := K₁) (κ₂ := K₂) fun _ => gaussianReal 0 1)
  have hu : ∀ k, Measurable
      (Sum.elim (fun k (x : α × β) => u₁ k x.1) (fun k (x : α × β) => u₂ k x.2) k) :=
    Sum.rec (fun k => (hu₁ k).comp measurable_fst) fun k => (hu₂ k).comp measurable_snd
  rw [separableFreeEntropy_eq_integral_prod hu
      (Sum.rec (fun k => (h₁ k).comp_fst ν) fun k => (h₂ k).comp_snd μ),
    separableFreeEntropy_eq_integral_prod hu₁ h₁, separableFreeEntropy_eq_integral_prod hu₂ h₂]
  rw [← hl.integral_comp_of_aestronglyMeasurable i₁.aestronglyMeasurable,
    ← hr.integral_comp_of_aestronglyMeasurable i₂.aestronglyMeasurable]
  simp only [separableLogZ_prod hu₁ hu₂]
  exact integral_add (hl.integrable_comp_of_integrable i₁) (hr.integrable_comp_of_integrable i₂)

/-- **The free entropy of finitely many independent signals**, each observed once: the signal `x i`
has the law `m i`, and its observation is `a i * u i (x i) + z i` with a square-integrable function
`u i`. The free entropy is the sum of the free entropies of the channels with one observation. -/
theorem separableFreeEntropy_pi {X : K → Type*} [∀ i, MeasurableSpace (X i)]
    {m : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (m i)] {u : ∀ i, X i → ℝ}
    (hu : ∀ i, Measurable (u i)) (h2 : ∀ i, MemLp (u i) 2 (m i)) (a : K → ℝ) :
    separableFreeEntropy (Measure.pi m) a (fun i x => u i (x i)) =
      ∑ i, separableFreeEntropy (m i) (fun _ : Unit => a i) fun _ => u i := by
  have hT (i : K) : MeasurePreserving
      (fun p : (∀ i, X i) × (K → ℝ) => (p.1 i, fun _ : Unit => p.2 i))
      ((Measure.pi m).prod (Measure.pi fun _ : K => gaussianReal 0 1))
      ((m i).prod (Measure.pi fun _ : Unit => gaussianReal 0 1)) :=
    (measurePreserving_eval m i).prod (((measurePreserving_funUnique (gaussianReal 0 1)
      Unit).symm).comp (measurePreserving_eval (fun _ : K => gaussianReal 0 1) i))
  have hi (i : K) := integrable_separableLogZ_of_memLp_two (fun _ : Unit => hu i) (fun _ => h2 i)
    fun _ => a i
  have hZ (p : (∀ i, X i) × (K → ℝ)) :
      separableLogZ (Measure.pi m) a (fun i x => u i (x i)) p.1 p.2 =
        ∑ i, separableLogZ (m i) (fun _ : Unit => a i) (fun _ => u i) (p.1 i) fun _ => p.2 i := by
    simp only [separableLogZ_def, exp_sum, Finset.univ_unique, Finset.prod_singleton]
    rw [integral_fintype_prod_eq_prod fun i x => exp ((a i * u i (p.1 i) + p.2 i) * (a i * u i x) -
      (a i * u i x) ^ 2 / 2), Real.log_prod fun i _ => ?_]
    simpa using (integral_exp_pos (integrable_exp_sum_mul_sub_sq_div_two (ν := m i)
      (w := fun _ : Unit => fun x => a i * u i x) (by fun_prop)
      fun _ => a i * u i (p.1 i) + p.2 i)).ne'
  rw [separableFreeEntropy_eq_integral_prod (u := fun i (x : ∀ i, X i) => u i (x i))
    (fun i => (hu i).comp (measurable_pi_apply i))
    fun i => (h2 i).comp_measurePreserving (measurePreserving_eval m i)]
  simp only [hZ]
  refine (integral_finsetSum _ fun i _ => (hT i).integrable_comp_of_integrable (hi i)).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  rw [separableFreeEntropy_eq_integral_prod (fun _ => hu i) fun _ => h2 i]
  exact (hT i).integral_comp_of_aestronglyMeasurable (hi i).aestronglyMeasurable

end ProbabilityTheory
