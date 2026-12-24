/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.Basic
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableChannel
public import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# The mutual information of a separable Gaussian channel

Let `u k` (`k ∈ K`) be features with second moments. The observation of all features in independent
Gaussian noise is the additive Gaussian channel whose input is the law of the vector
`(u k x)_k`. So its channel free entropy is the free entropy of the separable channel, and its
mutual information is `lam * (∑ k, E (u k)²) / 2` minus this free entropy.

## Main results

* `ProbabilityTheory.gaussianChannelFreeEntropy_map_toLp`: the two free entropies agree.
* `ProbabilityTheory.gaussianChannelMutualInfo_map_toLp`: the mutual information.
-/

@[expose] public section

open MeasureTheory Real

namespace ProbabilityTheory

variable {α K : Type*} [MeasurableSpace α] [Fintype K] {ν : Measure α} {u : K → α → ℝ}

omit [Fintype K] in
private theorem measurable_toLp_features (hu : ∀ k, Measurable (u k)) :
    Measurable fun x => WithLp.toLp 2 fun k => u k x :=
  (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval hu)

/-- The channel partition function at the observation `u(ξ) + z / √lam`. -/
private theorem log_gaussianChannelZ_map_toLp (hu : ∀ k, Measurable (u k)) {lam : ℝ}
    (hlam : 0 < lam) (ξ : α) (z : K → ℝ) :
    Real.log (gaussianChannelZ (ν.map fun x => WithLp.toLp 2 fun k => u k x) lam
      (WithLp.toLp 2 (fun k => u k ξ) + (√lam)⁻¹ • WithLp.toLp 2 z)) =
      separableLogZ ν (fun _ => √lam) u ξ z := by
  rw [gaussianChannelZ_def, separableLogZ_def,
    integral_map (measurable_toLp_features hu).aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop))]
  refine congrArg _ (integral_congr_ae (ae_of_all _ fun x => congrArg exp ?_))
  have hs : √lam ≠ 0 := (sqrt_pos.2 hlam).ne'
  have h2 : lam = √lam ^ 2 := (sq_sqrt hlam.le).symm
  rw [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [RCLike.inner_apply, conj_trivial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  conv_lhs => rw [h2, sqrt_sq (sqrt_nonneg _)]
  field_simp

/-- **A separable channel as a Gaussian channel.** The free entropy of the Gaussian channel whose
input is the vector of the features is the free entropy of the separable channel. -/
theorem gaussianChannelFreeEntropy_map_toLp [DecidableEq K] [IsProbabilityMeasure ν]
    (hu : ∀ k, Measurable (u k))
    (h2 : ∀ k, MemLp (u k) 2 ν) {lam : ℝ} (hlam : 0 < lam) :
    gaussianChannelFreeEntropy (ν.map fun x => WithLp.toLp 2 fun k => u k x) lam =
      separableFreeEntropy ν (fun _ => √lam) u := by
  have hsm := measurable_toLp_features hu
  have : IsProbabilityMeasure (ν.map fun x => WithLp.toLp 2 fun k => u k x) :=
    (Measure.isProbabilityMeasure_map_iff hsm.aemeasurable).2 inferInstance
  have hγ : multivariateGaussian 0 (lam⁻¹ • (1 : Matrix K K ℝ)) =
      (stdGaussian (EuclideanSpace ℝ K)).map fun z => (√lam)⁻¹ • z := by
    have h := TauCeti.Probability.map_add_smul_multivariateGaussian (ι := K) 0
      Matrix.PosSemidef.one 0 (√lam)⁻¹
    simpa [multivariateGaussian_zero_one, inv_pow, sq_sqrt hlam.le] using h.symm
  have hint := integrable_log_gaussianChannelZ (ν.map fun x => WithLp.toLp 2 fun k => u k x)
    (inv_pos.2 hlam) ((memLp_map_measure_iff aestronglyMeasurable_id hsm.aemeasurable).2
      (MemLp.of_eval_piLp h2))
  rw [inv_inv] at hint
  have hZ : Measurable (gaussianChannelZ (ν.map fun x => WithLp.toLp 2 fun k => u k x) lam) := by
    simpa only [inv_inv] using measurable_gaussianChannelZ
      (ν.map fun x => WithLp.toLp 2 fun k => u k x) (inv_pos.2 hlam)
  rw [gaussianChannelFreeEntropy_def, integral_conv hint, integral_map hsm.aemeasurable,
    separableFreeEntropy_def]
  · refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    simp only []
    rw [hγ, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop)]
    · exact integral_congr_ae (ae_of_all _ fun z => log_gaussianChannelZ_map_toLp hu hlam ξ z)
    · exact (Real.measurable_log.comp (hZ.comp (by fun_prop))).aestronglyMeasurable
  · exact (StronglyMeasurable.integral_prod_right (f := fun a b => log (gaussianChannelZ
      (ν.map fun x => WithLp.toLp 2 fun k => u k x) lam (a + b)))
      (Measurable.stronglyMeasurable (by fun_prop))).aestronglyMeasurable

/-- The mean squared norm of the vector of the features. -/
theorem integral_norm_sq_map_toLp (hu : ∀ k, Measurable (u k)) (h2 : ∀ k, MemLp (u k) 2 ν) :
    ∫ y, ‖y‖ ^ 2 ∂ν.map (fun x => WithLp.toLp 2 fun k => u k x) = ∑ k, ∫ x, u k x ^ 2 ∂ν := by
  rw [integral_map (measurable_toLp_features hu).aemeasurable (by fun_prop),
    ← integral_finsetSum _ fun k _ => (h2 k).integrable_sq]
  exact integral_congr_ae (ae_of_all _ fun x => EuclideanSpace.real_norm_sq_eq _)

/-- **The mutual information of a separable channel** in terms of its free entropy. -/
theorem gaussianChannelMutualInfo_map_toLp [DecidableEq K] [IsProbabilityMeasure ν]
    (hu : ∀ k, Measurable (u k))
    (h2 : ∀ k, MemLp (u k) 2 ν) {lam : ℝ} (hlam : 0 < lam) :
    gaussianChannelMutualInfo (ν.map fun x => WithLp.toLp 2 fun k => u k x) lam =
      lam * (∑ k, ∫ x, u k x ^ 2 ∂ν) / 2 - separableFreeEntropy ν (fun _ => √lam) u := by
  rw [gaussianChannelMutualInfo_def, gaussianChannelFreeEntropy_map_toLp hu h2 hlam,
    integral_norm_sq_map_toLp hu h2]

end ProbabilityTheory
