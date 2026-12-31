/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.SpinGlasses.Talagrand.Gardner.RandomPatternSphere

public import LeanMachineLearning.SpinGlasses.Talagrand.Gardner.SphereFormula
public import LeanMachineLearning.SpinGlasses.Talagrand.Gardner.SphereVolume
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.DisorderNotation
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# The upper bound of the Gardner formula on the sphere

Let `g 1, …, g M` be independent standard Gaussian vectors in `ℝ^N`, let `τ ≥ 0`, and let `V` be
the Gardner volume, the uniform measure of the unit vectors `u` with `⟪g k, u⟫ ≥ τ k` for all `k`,
where `τ k ≥ τ`. If `M / N` stays below the critical density, then
`V < exp (N (gardnerFormula (M / N) τ + ε))` outside an event of exponentially small probability.
If `M / N` is at least the critical density, then `V < exp (-a N)` for every `a`, again outside an
event of exponentially small probability.

The statements do not contain the logarithm of `V`, because `V` can be zero with positive
probability.

Both bounds are special cases of the theorems for independent sub-Gaussian entries in
`RandomPatternSphere`, because a standard Gaussian variable is sub-Gaussian with variance proxy `1`.

## Main results

* `SpinGlasses.exists_measureReal_exp_le_gardnerVolume_le`: below the critical density.
* `SpinGlasses.exists_measureReal_exp_neg_le_gardnerVolume_le`: from the critical density on.

## References

* M. Shcherbina, B. Tirozzi, *Rigorous solution of the Gardner problem*, Comm. Math. Phys. 234
  (2003), 383-422, Theorem 3.
* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Springer, 2011, Theorem 8.4.1,
  (8.76) and (8.78).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Real RealInnerProductSpace SpinGlasses.DisorderNotation

namespace SpinGlasses

/-- Independent standard Gaussian vectors, from independent standard Gaussian entries. -/
theorem measurePreserving_toLp_pi_gaussianReal (N M : ℕ) :
    MeasurePreserving (fun (x : Fin M → Fin N → ℝ) (k : Fin M) => WithLp.toLp 2 (x k))
      (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1)
      (Measure.pi fun _ : Fin M => stdGaussian (ℝ^N)) :=
  measurePreserving_pi (fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1)
    (fun _ => stdGaussian (ℝ^N)) (f := fun _ => WithLp.toLp 2)
    fun _ => TauCeti.Probability.measurePreserving_toLp_pi_gaussianReal

/-- **The upper bound of the Gardner formula on the sphere** (Shcherbina and Tirozzi, Theorem 3;
the upper half of Talagrand, (8.76)). Let `0 ≤ τ`, let `α₀` be less than the critical density, and
let `ε > 0`. If `M ≤ α₀ N` and all thresholds are at least `τ`, then the probability that the
Gardner volume of `M` independent standard Gaussian vectors in `ℝ^N` is at least
`exp (N (gardnerFormula (M / N) τ + ε))` is at most `K exp (-N / K)`, where `K` depends only on
`τ, α₀, ε`. -/
theorem exists_measureReal_exp_le_gardnerVolume_le {τ α₀ ε : ℝ} (hτ : 0 ≤ τ)
    (hα₀ : α₀ < gardnerCriticalDensity τ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ N M : ℕ, (M : ℝ) ≤ α₀ * N → ∀ τ' : Fin M → ℝ, (∀ k, τ ≤ τ' k) →
      (Measure.pi fun _ : Fin M => stdGaussian (ℝ^N)).real
          {g | Real.exp (N * (gardnerFormula (M / N) τ + ε)) ≤ gardnerVolume τ' g} ≤
        K * Real.exp (-N / K) := by
  obtain ⟨K, hK, h⟩ := exists_measureReal_gardnerVolume_le_exp_of_hasSubgaussianMGF 1 hτ hα₀ hε
  refine ⟨K, hK, fun N M hM τ' hτ' => ?_⟩
  rw [← (measurePreserving_toLp_pi_gaussianReal N M).measureReal_preimage
    (measurableSet_le measurable_const (measurable_gardnerVolume τ')).nullMeasurableSet]
  exact (h N M hM (fun _ _ => gaussianReal 0 1) (fun _ _ => hasSubgaussianMGF_id_gaussianReal 1)
    (fun _ _ => integral_sq_gaussianReal_zero_one) τ').2 hτ'

/-- **From the critical density on, the Gardner volume is smaller than every exponential**
(Talagrand, (8.78)). Let `0 ≤ τ` and let `a` be a real number. If `M ≥ α(τ) N`, where `α(τ)` is the
critical density, and all thresholds are at least `τ`, then the probability that the Gardner volume
of `M` independent standard Gaussian vectors in `ℝ^N` is at least `exp (-a N)` is at most
`K exp (-N / K)`, where `K` depends only on `τ` and `a`. -/
theorem exists_measureReal_exp_neg_le_gardnerVolume_le {τ : ℝ} (hτ : 0 ≤ τ) (a : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ N M : ℕ, gardnerCriticalDensity τ * N ≤ M →
      ∀ τ' : Fin M → ℝ, (∀ k, τ ≤ τ' k) →
      (Measure.pi fun _ : Fin M => stdGaussian (ℝ^N)).real
          {g | Real.exp (-a * N) ≤ gardnerVolume τ' g} ≤
        K * Real.exp (-N / K) := by
  obtain ⟨K, hK, h⟩ :=
    exists_measureReal_exp_neg_le_gardnerVolume_le_exp_of_hasSubgaussianMGF 1 a hτ
  refine ⟨K, hK, fun N M hM τ' hτ' => ?_⟩
  rw [← (measurePreserving_toLp_pi_gaussianReal N M).measureReal_preimage
    (measurableSet_le measurable_const (measurable_gardnerVolume τ')).nullMeasurableSet]
  exact h N M hM (fun _ _ => gaussianReal 0 1) (fun _ _ => hasSubgaussianMGF_id_gaussianReal 1)
    (fun _ _ => integral_sq_gaussianReal_zero_one) τ' hτ'

end SpinGlasses
