/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianLogIntegralExpConcentration
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianPiLinearForm
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IndependentCoordinates
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SignalChannel
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BoundedTilted

/-!
# Concentration for Gaussian signal channels

For additive independent standard Gaussian noise, centered log-partition functions
have sub-Gaussian bounds from the squared norm of the signal map.

## Main results

* `ProbabilityTheory.hasSubgaussianMGF_log_integral_exp_add_dotProduct_pi_gaussianReal` treats
  finite linear features with an integrable exponential bias.
* `ProbabilityTheory.hasSubgaussianMGF_log_integral_exp_gaussianSignalEnergy` applies the bound
  to the Gaussian signal log likelihood at a fixed deterministic observation plus noise.
-/

@[expose] public section

open MeasureTheory Finset Matrix
open scoped NNReal

namespace ProbabilityTheory

/-- A Gaussian log-partition function of finite linear features concentrates with a parameter
given by a uniform bound on the squared norms of the features. -/
theorem hasSubgaussianMGF_log_integral_exp_add_dotProduct_pi_gaussianReal
    {S K : Type*} [MeasurableSpace S] [Fintype K] {G : Measure S} [NeZero G]
    {a : S → K → ℝ} (ha : ∀ k, Measurable (a · k)) {v : ℝ}
    (hv : ∀ s, a s ⬝ᵥ a s ≤ v) {h : S → ℝ}
    (hi : Integrable (fun s => Real.exp (h s)) G) :
    HasSubgaussianMGF (fun z => Real.log (∫ s, Real.exp (h s + a s ⬝ᵥ z) ∂G) -
      ∫ z', Real.log (∫ s, Real.exp (h s + a s ⬝ᵥ z') ∂G)
        ∂Measure.pi (fun _ : K => gaussianReal 0 1)) (2 * v.toNNReal)
      (Measure.pi fun _ : K => gaussianReal 0 1) := by
  have hg : IsGaussianProcess (fun s (z : K → ℝ) => a s ⬝ᵥ z)
      (Measure.pi fun _ : K => gaussianReal 0 1) := by
    simpa only [Measure.infinitePi_eq_pi, dotProduct, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      using (isGaussianProcess_pi_gaussianReal (α := K)).sum_clm_comp
        (fun s k => ContinuousLinearMap.lsmul ℝ ℝ (a s k)) (fun _ k => k)
  apply hasSubgaussianMGF_log_integral_exp_add hg _ _ hi
  · exact Finset.measurable_sum _ fun k _ =>
      ((ha k).comp measurable_fst).mul ((measurable_pi_apply k).comp measurable_snd)
  · intro s
    simp_rw [pow_two, integral_dotProduct_mul_dotProduct_pi_gaussianReal]
    exact hv s

/-- The Gaussian signal log-partition function at a deterministic observation plus independent
standard Gaussian noise concentrates uniformly in the deterministic observation. -/
theorem hasSubgaussianMGF_log_integral_exp_gaussianSignalEnergy
    {S K : Type*} [MeasurableSpace S] [Fintype K] {G : Measure S} [IsFiniteMeasure G] [NeZero G]
    {a : S → K → ℝ} (ha : Measurable a) {v : ℝ} (hv : ∀ s, a s ⬝ᵥ a s ≤ v) (y : K → ℝ) :
    HasSubgaussianMGF
      (fun z => Real.log (∫ s, Real.exp (gaussianSignalEnergy a (y + z) s) ∂G) -
        ∫ z', Real.log (∫ s, Real.exp (gaussianSignalEnergy a (y + z') s) ∂G)
          ∂Measure.pi (fun _ : K => gaussianReal 0 1)) (2 * v.toNNReal)
      (Measure.pi fun _ : K => gaussianReal 0 1) := by
  have hm : Measurable (gaussianSignalEnergy a y) :=
    (measurable_gaussianSignalEnergy ha).comp (measurable_const.prodMk measurable_id)
  have hi : Integrable (fun s => Real.exp (gaussianSignalEnergy a y s)) G :=
    integrable_exp_of_ae_le hm.aemeasurable (ae_of_all _ (gaussianSignalEnergy_le a y))
  have hsplit (s : S) (z : K → ℝ) :
      gaussianSignalEnergy a y s + a s ⬝ᵥ z = gaussianSignalEnergy a (y + z) s := by
    simp only [gaussianSignalEnergy_def, dotProduct, ← Finset.sum_add_distrib, Pi.add_apply]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simpa only [hsplit] using hasSubgaussianMGF_log_integral_exp_add_dotProduct_pi_gaussianReal
    (a := a) (fun k => (measurable_pi_apply k).comp ha) hv hi

end ProbabilityTheory
