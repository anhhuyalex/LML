/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExponentialRate
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.SpinGlasses.Talagrand.Gardner.RandomPatternSphere

import LeanMachineLearning.SpinGlasses.Talagrand.Gardner.SphereUpperBound
public import LeanMachineLearning.SpinGlasses.Talagrand.Gardner.SphereFormula
public import LeanMachineLearning.SpinGlasses.Talagrand.Gardner.SphereVolume
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.DisorderNotation
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments

/-!
# The Gardner formula on the sphere: the lower bound

Let `g k`, `k < M`, be independent standard Gaussian vectors in `ℝ^N` with `M ≤ α₀ N`, where `α₀`
is less than the critical density of the threshold `τ ≥ 0`. This file shows that the Gardner
volume, the proportion of the unit sphere with `τ k ≤ ⟪g k, u⟫` for all `k`, is at least
`exp (N (gardnerFormula (M / N) τ - ε))`, outside an event of probability `K exp (-N / K)`. With
the upper bound this proves Theorem 8.4.1 of Talagrand's book, the Gardner formula on the sphere.

The lower bound is a special case of the theorem for independent sub-Gaussian entries in
`RandomPatternSphere`.

## Main results

* `SpinGlasses.exists_measureReal_gardnerVolume_lt_exp_le`: the lower bound.
* `SpinGlasses.exists_measureReal_gardnerVolume_notMem_Ico_le`: the Gardner formula, both bounds.

## References

* M. Shcherbina, B. Tirozzi, *Rigorous solution of the Gardner problem*, Comm. Math. Phys. 234
  (2003), 383-422, Theorem 3.
* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Springer, 2011, Theorem 8.4.1.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Real RealInnerProductSpace SpinGlasses.DisorderNotation

namespace SpinGlasses

/-- **The lower bound of the Gardner formula on the sphere** (Shcherbina and Tirozzi, Theorem 3;
the lower half of Talagrand, (8.76)). Let `0 ≤ τ`, let `α₀` be less than the critical density, and
let `ε > 0`. If `M ≤ α₀ N` and all thresholds are at most `τ`, then the probability that the
Gardner volume of `M` independent standard Gaussian vectors in `ℝ^N` is less than
`exp (N (gardnerFormula (M / N) τ - ε))` is at most `K exp (-N / K)`, where `K` depends only on
`τ, α₀, ε`. -/
theorem exists_measureReal_gardnerVolume_lt_exp_le {τ α₀ ε : ℝ} (hτ : 0 ≤ τ)
    (hα₀ : α₀ < gardnerCriticalDensity τ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ N M : ℕ, (M : ℝ) ≤ α₀ * N → ∀ τ' : Fin M → ℝ, (∀ k, τ' k ≤ τ) →
      (Measure.pi fun _ : Fin M => stdGaussian (ℝ^N)).real
          {g | gardnerVolume τ' g < Real.exp (N * (gardnerFormula (M / N) τ - ε))} ≤
        K * Real.exp (-N / K) := by
  obtain ⟨K, hK, h⟩ := exists_measureReal_gardnerVolume_le_exp_of_hasSubgaussianMGF 1 hτ hα₀ hε
  refine ⟨K, hK, fun N M hM τ' hτ' => ?_⟩
  rw [← (measurePreserving_toLp_pi_gaussianReal N M).measureReal_preimage
    (measurableSet_lt (measurable_gardnerVolume τ') measurable_const).nullMeasurableSet]
  exact (h N M hM (fun _ _ => gaussianReal 0 1) (fun _ _ => hasSubgaussianMGF_id_gaussianReal 1)
    (fun _ _ => integral_sq_gaussianReal_zero_one) τ').1 hτ'

/-- **The Gardner formula on the sphere** (Shcherbina and Tirozzi, Theorem 3; Talagrand, Theorem
8.4.1, (8.76)). Let `0 ≤ τ`, let `α₀` be less than the critical density of `τ`, and let `ε > 0`.
For `M ≤ α₀ N` independent standard Gaussian vectors in `ℝ^N`, the Gardner volume `V` with the
threshold `τ` is positive, and `log V / N` differs from `gardnerFormula (M / N) τ` by at most `ε`,
outside an event of probability at most `K exp (-N / K)`. The constant `K` depends only on
`τ, α₀, ε`. The statement avoids the logarithm of zero by bounding `V` itself. -/
theorem exists_measureReal_gardnerVolume_notMem_Ico_le {τ α₀ ε : ℝ} (hτ : 0 ≤ τ)
    (hα₀ : α₀ < gardnerCriticalDensity τ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ N M : ℕ, (M : ℝ) ≤ α₀ * N →
      (Measure.pi fun _ : Fin M => stdGaussian (ℝ^N)).real
          {g | gardnerVolume (fun _ => τ) g ∉
            Ico (Real.exp (N * (gardnerFormula (M / N) τ - ε)))
              (Real.exp (N * (gardnerFormula (M / N) τ + ε)))} ≤
        K * Real.exp (-N / K) := by
  obtain ⟨K₁, hK₁, h₁⟩ := exists_measureReal_gardnerVolume_lt_exp_le hτ hα₀ hε
  obtain ⟨K₂, hK₂, h₂⟩ := exists_measureReal_exp_le_gardnerVolume_le hτ hα₀ hε
  refine ⟨K₁ + K₂, by positivity, fun N M hM => ?_⟩
  refine (measureReal_mono (s₂ := _ ∪ _) fun g hg => ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (h₁ N M hM (fun _ => τ) fun _ => le_rfl)
      (h₂ N M hM (fun _ => τ) fun _ => le_rfl)).trans
        (Real.mul_exp_neg_div_add_mul_exp_neg_div_le hK₁ hK₂ N.cast_nonneg)))
  simpa only [mem_union, mem_ofPred_eq, mem_Ico, not_and_or, not_le, not_lt] using hg

end SpinGlasses
