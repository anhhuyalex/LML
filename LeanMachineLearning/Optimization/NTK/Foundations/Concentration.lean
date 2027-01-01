/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp -- shake: keep
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedHolder

/-!
# Generic Gaussian and probability-measure lemmas

Network-independent facts used by the NTK initialization development:

* the square function is in `L²` for a real Gaussian measure `gaussianReal m v`;
* complement/union-bound algebra for `μ.real` on a probability measure
  (`measureReal_inter_ge_of_ge`, `measureReal_compl_inter_le`,
  `one_sub_le_measureReal_of_measureReal_compl_le`).

They were extracted from `NTK.Initialization.Setup`, which re-exports this module.
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory

namespace NTK

/-- The square function is square-integrable (in `MemLp 2`) with respect to every real Gaussian
measure. -/
lemma memLp_sq_gaussianReal_two {m : ℝ} {v : NNReal} :
    MemLp (fun x : ℝ => x ^ 2) 2 (gaussianReal m v) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  simpa only [← pow_mul] using TauCeti.integrable_pow_gaussianReal m v 4

/-- **Generic, reusable union-bound-for-complements.** Two events each of probability `≥ 1 - δ`
on the same probability measure intersect in an event of probability `≥ 1 - δ₁ - δ₂`. Used by
kernel-freeze (`NTK.Training.TwoLayer.KernelFreeze`) to combine the Jacobian-norm event with the
entrywise-readout event, but stated with no reference to the NTK setup so it can be reused for
any future combination of independent high-probability events. Only `B` needs to be measurable:
`A ⊆ (A ∩ B) ∪ Bᶜ` and subadditivity of the outer measure give `μ A ≤ μ (A ∩ B) + μ Bᶜ`. -/
theorem measureReal_inter_ge_of_ge {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {A B : Set α} (hB : MeasurableSet B)
    {δ₁ δ₂ : ℝ} (hA' : μ.real A ≥ 1 - δ₁) (hB' : μ.real B ≥ 1 - δ₂) :
    μ.real (A ∩ B) ≥ 1 - δ₁ - δ₂ := by
  have h1 : μ.real A ≤ μ.real (A ∩ B) + μ.real Bᶜ :=
    (measureReal_mono fun x hx => by
      by_cases hxB : x ∈ B
      exacts [Or.inl ⟨hx, hxB⟩, Or.inr hxB]).trans (measureReal_union_le _ _)
  have h2 : μ.real Bᶜ = 1 - μ.real B := probReal_compl_eq_one_sub hB
  linarith

/-- The complement of an intersection has measure at most the sum of the complements' measures.
No measurability is needed. -/
theorem measureReal_compl_inter_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (A B : Set α) :
    μ.real (A ∩ B)ᶜ ≤ μ.real Aᶜ + μ.real Bᶜ := by
  rw [Set.compl_inter]
  exact measureReal_union_le _ _

/-- The complement of `(E ∩ Uᶜ) ∩ U'ᶜ` has measure at most `μ Eᶜ + μ U + μ U'`. -/
theorem measureReal_compl_inter_compl_inter_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (E U U' : Set α) :
    μ.real ((E ∩ Uᶜ) ∩ U'ᶜ)ᶜ ≤ μ.real Eᶜ + μ.real U + μ.real U' := by
  have h1 := measureReal_compl_inter_le μ (E ∩ Uᶜ) U'ᶜ
  have h2 := measureReal_compl_inter_le μ E Uᶜ
  rw [compl_compl] at h1 h2
  linarith

/-- On a probability measure, `1 - μ Sᶜ ≤ μ S` for an arbitrary (possibly non-measurable) `S`. -/
theorem one_sub_le_measureReal_of_measureReal_compl_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {S : Set α} {c : ℝ} (h : μ.real Sᶜ ≤ c) :
    1 - c ≤ μ.real S := by
  have h1 := measureReal_union_le (μ := μ) S Sᶜ
  rw [Set.union_compl_self] at h1
  have h2 : μ.real Set.univ = 1 := by simp
  linarith

end NTK

end
