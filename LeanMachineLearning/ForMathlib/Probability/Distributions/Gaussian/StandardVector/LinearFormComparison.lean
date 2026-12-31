/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ProcessComparison
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.IndependentLinearForms
public import LeanMachineLearning.ForMathlib.Probability.Moments.ExpectedSup
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.RandomField.CanonicalDist

/-!
# Comparison of linear forms of a standard Gaussian vector

The canonical distance of the Gaussian process `t ↦ ∑ i, u t i * g i` is the Euclidean distance of
the coefficient vectors. By the Sudakov–Fernique inequality its expected supremum does not increase
if the coefficients are changed by maps that do not increase these distances, for example by
1-Lipschitz functions of the coordinates.

## Main results

* `ProbabilityTheory.canonicalDist_dotProduct_pi_gaussianReal`: the canonical distance.
* `ProbabilityTheory.expectedSup_dotProduct_pi_gaussianReal_le`: the comparison of suprema.
* `ProbabilityTheory.expectedSup_dotProduct_pi_gaussianReal_comp_le`: the contraction principle for
  1-Lipschitz functions of the coordinates.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.4(a).
-/

public section

open MeasureTheory TauCeti
open scoped Matrix

namespace ProbabilityTheory

variable {T ν : Type*} [Fintype ν]

/-- **The canonical distance of linear forms of a standard Gaussian vector** is the Euclidean
distance of the coefficients. -/
theorem canonicalDist_dotProduct_pi_gaussianReal (u : T → ν → ℝ) (s t : T) :
    canonicalDist (fun t (x : ν → ℝ) => u t ⬝ᵥ x) (Measure.pi fun _ => gaussianReal 0 1) s t =
      √(∑ i, (u s i - u t i) ^ 2) := by
  rw [canonicalDist_def]
  simp only [← sub_dotProduct, sq]
  rw [integral_dotProduct_mul_dotProduct_pi_gaussianReal]
  rfl

/-- **Comparison of linear forms of a standard Gaussian vector**: if the Euclidean distances of the
coefficients `u` are at most those of `v` on `A`, then
`𝔼 sup_{t ∈ A} ∑ i, u t i * g i ≤ 𝔼 sup_{t ∈ A} ∑ i, v t i * g i`. -/
theorem expectedSup_dotProduct_pi_gaussianReal_le {u v : T → ν → ℝ} {A : Set T}
    (h : ∀ s ∈ A, ∀ t ∈ A, ∑ i, (u s i - u t i) ^ 2 ≤ ∑ i, (v s i - v t i) ^ 2) :
    expectedSup (fun t (x : ν → ℝ) => u t ⬝ᵥ x) (Measure.pi fun _ => gaussianReal 0 1) A ≤
      expectedSup (fun t (x : ν → ℝ) => v t ⬝ᵥ x) (Measure.pi fun _ => gaussianReal 0 1) A :=
  (isGaussianProcess_dotProduct_pi_gaussianReal u).expectedSup_le_of_canonicalDist_le
    (isGaussianProcess_dotProduct_pi_gaussianReal v)
    (fun t => integral_dotProduct_pi_gaussianReal (u t))
    (fun t => integral_dotProduct_pi_gaussianReal (v t)) fun s hs t ht => by
      simpa only [canonicalDist_dotProduct_pi_gaussianReal] using Real.sqrt_le_sqrt (h s hs t ht)

/-- **The contraction principle for Gaussian processes**: for 1-Lipschitz functions `φ i`,
`𝔼 sup_{t ∈ A} ∑ i, φ i (t i) * g i ≤ 𝔼 sup_{t ∈ A} ∑ i, t i * g i`. The case `φ i = |·|` is
Problem 7.4(a) of van Handel's notes. -/
theorem expectedSup_dotProduct_pi_gaussianReal_comp_le {φ : ν → ℝ → ℝ}
    (hφ : ∀ i, LipschitzWith 1 (φ i)) (A : Set (ν → ℝ)) :
    expectedSup (fun (t x : ν → ℝ) => (fun i => φ i (t i)) ⬝ᵥ x)
        (Measure.pi fun _ => gaussianReal 0 1) A ≤
      expectedSup (fun t x : ν → ℝ => t ⬝ᵥ x) (Measure.pi fun _ => gaussianReal 0 1) A :=
  expectedSup_dotProduct_pi_gaussianReal_le fun s _ t _ => Finset.sum_le_sum fun i _ =>
    sq_le_sq.2 (by simpa [Real.dist_eq] using (hφ i).dist_le_mul (s i) (t i))

end ProbabilityTheory
