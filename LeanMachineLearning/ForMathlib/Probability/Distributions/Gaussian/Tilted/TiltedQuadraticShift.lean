/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.LogConcaveMarginal
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcave.GaussianConcaveTilt
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.QuadraticTilt
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedPi

/-!
# Moving a quadratic from the energy to the Gaussian reference measure

For `1 / (2 w') = 1 / (2 w) - c`, the product of `𝒩(0, w)` tilted by `U` is the product of
`𝒩(0, w')` tilted by `U - c ∑ x_j²` (`pi_gaussianReal_tilted_eq`, and for an iterated product
over sites and replicas `pi_pi_gaussianReal_tilted_eq`; from `pi_gaussianReal_zero_eq_volume_tilted`
and `tilted_tilted_eq_tilted_tilted_of_ne_zero`). A semiconcave energy
(`U - c ‖x‖²` concave) is thereby handled by the concave-tilt theorems at the variance `w'`
(Talagrand's proof of Lemma 6.7.7, the concavity of (6.186)).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MeasureTheory

/-- Tilting a tilted probability measure adds the energies, without any integrability assumption:
if `μ.tilted f` is a probability measure then `exp f` is integrable. -/
theorem tilted_tilted_of_isProbabilityMeasure {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (h : IsProbabilityMeasure (μ.tilted f)) (g : α → ℝ) :
    (μ.tilted f).tilted g = μ.tilted (f + g) := by
  refine tilted_tilted ?_ g
  by_contra hi
  have h1 : (μ.tilted f) Set.univ = 1 := measure_univ
  rw [tilted_of_not_integrable hi] at h1
  simp at h1

end MeasureTheory

namespace MeasureTheory

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Tilting a product of copies of `ν.tilted A` by `U` is tilting the product of copies of `ν` by
`∑_i A (σ i) + U σ`. -/
theorem pi_tilted_tilted_eq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {A : α → ℝ} (hA : IsProbabilityMeasure (ν.tilted A))
    (U : (ι → α) → ℝ) :
    (Measure.pi fun _ : ι => ν.tilted A).tilted U =
      (Measure.pi fun _ : ι => ν).tilted fun σ => ∑ i, A (σ i) + U σ := by
  rw [pi_tilted_eq_tilted_pi, tilted_tilted_of_isProbabilityMeasure]
  · rfl
  · rw [← pi_tilted_eq_tilted_pi]
    infer_instance

/-- **Moving a quadratic from the energy to the Gaussian reference measure.** For `w, w' ≠ 0` with
`1 / (2 w') = 1 / (2 w) - c`, tilting the product of `𝒩(0, w)` by `U` is tilting the product of
`𝒩(0, w')` by `U - c ∑ x_j²`. -/
theorem pi_gaussianReal_tilted_eq {w w' : ℝ≥0} (hw : w ≠ 0) (hw' : w' ≠ 0) {c : ℝ}
    (hc : 1 / (2 * (w' : ℝ)) = 1 / (2 * (w : ℝ)) - c) (U : (ι → ℝ) → ℝ) :
    (Measure.pi fun _ : ι => gaussianReal 0 w).tilted U =
      (Measure.pi fun _ : ι => gaussianReal 0 w').tilted fun x => U x - c * ∑ j, x j ^ 2 := by
  have hne : ∀ {v : ℝ≥0}, v ≠ 0 → (volume : Measure (ι → ℝ)).tilted
      (fun x => -(∑ j, x j ^ 2) / (2 * v)) ≠ 0 := fun {v} hv h => by
    have := pi_gaussianReal_zero_eq_volume_tilted (J := ι) hv
    rw [h] at this
    exact (IsProbabilityMeasure.ne_zero _) this
  rw [pi_gaussianReal_zero_eq_volume_tilted hw, pi_gaussianReal_zero_eq_volume_tilted hw',
    tilted_tilted_eq_tilted_tilted_of_ne_zero (hne hw) (hne hw')]
  congr 1
  funext x
  have hw0 : (w : ℝ) ≠ 0 := by exact_mod_cast hw
  have hw0' : (w' : ℝ) ≠ 0 := by exact_mod_cast hw'
  have : 1 / (2 * (w' : ℝ)) * ∑ j, x j ^ 2 = (1 / (2 * (w : ℝ)) - c) * ∑ j, x j ^ 2 := by rw [hc]
  field_simp at this ⊢
  linarith

/-- The same for an iterated product over sites and replicas. -/
theorem pi_pi_gaussianReal_tilted_eq {w w' : ℝ≥0} (hw : w ≠ 0) (hw' : w' ≠ 0) {c : ℝ}
    (hc : 1 / (2 * (w' : ℝ)) = 1 / (2 * (w : ℝ)) - c) (U : (ι → κ → ℝ) → ℝ) :
    (Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 w).tilted U =
      (Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 w').tilted
        fun x => U x - c * ∑ i, ∑ l, x i l ^ 2 := by
  have h0 := pi_gaussianReal_tilted_eq (ι := κ) hw hw' hc (0 : (κ → ℝ) → ℝ)
  rw [tilted_zero] at h0
  rw [h0, pi_tilted_tilted_eq (ν := Measure.pi fun _ : κ => gaussianReal 0 w')
    (by rw [← h0]; infer_instance)]
  congr 1
  funext x
  simp only [Pi.zero_apply, zero_sub, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

end MeasureTheory
