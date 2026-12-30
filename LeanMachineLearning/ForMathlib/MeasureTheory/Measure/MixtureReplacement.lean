/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.Probability.RussoFormula
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Replacing all factors of a product measure at the same time

Let `μ` and `ν` be two families of probability measures. The integral of `f` against the product of
the `μ i` is compared with its integral against the product of the `ν i` along the products of the
mixtures `θ ν i + (1 - θ) μ i`, for `θ` from `0` to `1`. By Russo's formula the derivative in `θ` is
a sum over the coordinates. In each term only one factor is changed, and the other factors are the
mixtures with the same `θ`.

This is better than the replacement of the factors one at a time
(`MeasureTheory.norm_integral_pi_sub_integral_pi_le_sum`) if there is a good bound for the sum of
the changes under one product measure, but not for the single changes under different product
measures.

## Main results

* `MeasureTheory.norm_integral_pi_sub_integral_pi_le_of_mixture`: if the sum over the coordinates of
  the changes is at most `T` for every `θ`, then the two integrals differ by at most `T`.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Lemma 8.5 (Russo's
  formula).
-/

public section

open Function Set

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- **Replacement along a mixture.** Let `f` be integrable against all products of factors `μ i` and
`ν i`. For `θ ∈ [0, 1)` let `ρ` be the family of the mixtures `θ ν i + (1 - θ) μ i`, and replace in
the product of the `ρ i` the factor `i` by `ν i` and by `μ i`. If the sum over `i` of the distances
between these two integrals of `f` is at most `T` for every `θ`, then the integrals of `f` against
the product of the `μ i` and the product of the `ν i` differ by at most `T`. -/
theorem norm_integral_pi_sub_integral_pi_le_of_mixture {μ ν : ∀ i, Measure (X i)}
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] {f : (∀ i, X i) → E} {T : ℝ}
    (hf : ∀ q : ι → Bool, Integrable f (Measure.pi fun i => if q i then ν i else μ i))
    (h : ∀ θ ∈ Ico (0 : ℝ) 1, ∀ ρ : ∀ i, Measure (X i),
      (∀ i, ρ i = θ.toNNReal • ν i + (1 - θ).toNNReal • μ i) →
        ∑ i, ‖(∫ x, f x ∂Measure.pi (update ρ i (ν i))) -
          ∫ x, f x ∂Measure.pi (update ρ i (μ i))‖ ≤ T) :
    ‖(∫ x, f x ∂Measure.pi ν) - ∫ x, f x ∂Measure.pi μ‖ ≤ T := by
  have hd (θ : ℝ) := hasDerivWithinAt_integral_pi_convexCombination (ν₀ := μ) (ν₁ := ν) (f := f)
    (p := fun t _ => t) (p' := fun _ => 1) (s := Icc 0 1) (x := θ) (fun t ht _ => ht)
    (fun _ => hasDerivWithinAt_id _ _) hf
  simpa using norm_image_sub_le_of_norm_deriv_le_segment_01' (fun θ _ => hd θ) fun θ hθ => by
    simp only [one_smul]
    exact (norm_sum_le _ _).trans (h θ hθ _ fun _ => rfl)

end MeasureTheory
