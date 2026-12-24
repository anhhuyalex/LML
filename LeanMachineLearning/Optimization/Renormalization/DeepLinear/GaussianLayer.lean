/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.Basic
public import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# One Gaussian layer of a deep linear network

The output neurons of one layer with Gaussian weights and biases are independent, and the outputs on
a batch are jointly Gaussian. For a linear combination `∑ a, u a * z a` of the outputs on a batch
this gives independent centred Gaussian variables with an explicit variance.

## Main results

* `NeuralNetwork.map_preactivation_batch_layerGaussianInit`: the joint law of the outputs on a
  batch.
* `NeuralNetwork.map_preactivation_layerGaussianInit`: the law of the output on one input.
* `NeuralNetwork.map_sum_mul_preactivation_layerGaussianInit`: the law of a linear combination of
  the outputs on a batch.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal

namespace NeuralNetwork

@[fun_prop]
theorem measurable_preactivation_ofParams {ι κ : Type*} [Fintype ι]
    (x : ι → ℝ) :
    Measurable fun q : LayerParams ι κ => (DenseLayer.ofParams q).preactivation x := by
  refine measurable_pi_iff.2 fun j => ?_
  simp only [DenseLayer.preactivation_apply, DenseLayer.ofParams_def]
  fun_prop

/-- The Gaussian law of the parameters of one layer as a product of real Gaussian laws. -/
theorem layerGaussianInit_eq_prod_pi {ι κ : Type*} [Fintype ι] [Fintype κ] (p : InitHyperparams) :
    layerGaussianInit p ι κ = (Measure.pi fun _ : κ => Measure.pi fun _ : ι =>
      gaussianReal 0 (scaledWeightVariance p ι)).prod
        (Measure.pi fun _ : κ => gaussianReal 0 p.biasVariance) := rfl

variable {A ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **The joint law of the outputs of one layer on a batch:** the output neurons are independent,
and for each of them the outputs on the batch are Gaussian with covariance
`C_b + C_W gram(x)`. -/
theorem map_preactivation_batch_layerGaussianInit [Fintype A] [DecidableEq A] (p : InitHyperparams)
    (x : A → ι → ℝ) :
    (layerGaussianInit p ι κ).map (fun q j =>
        WithLp.toLp 2 fun a => (DenseLayer.ofParams q).preactivation (x a) j) =
      Measure.pi fun _ : κ => multivariateGaussian 0 fun a b =>
        (p.biasVariance : ℝ) + p.weightVariance * normalizedGram x a b := by
  rw [← layerCovariance_eq_bias_add_weight_mul_normalizedGram]
  exact map_evalBatch_layerGaussianInit p x

/-- Linear forms `β j b j + ⟨w j, y j⟩` in the bias and the weights of every output neuron are
independent Gaussian variables of variance `C_b (β j)² + C_W ‖y j‖² / |ι|`. -/
theorem map_bias_add_weight_layerGaussianInit (p : InitHyperparams) (β : κ → ℝ) (y : κ → ι → ℝ) :
    (layerGaussianInit p ι κ).map (fun q j => β j * q.2 j + ∑ i, q.1 j i * y j i) =
      Measure.pi fun j => gaussianReal 0 (p.biasVariance * ‖β j‖₊ ^ 2 +
        p.weightVariance * ((∑ i, ‖y j i‖₊ ^ 2) / Fintype.card ι)) := by
  have hrow (β : ℝ) (y : ι → ℝ) :
      ((Measure.pi fun _ : ι => gaussianReal 0 (scaledWeightVariance p ι)).prod
        (gaussianReal 0 p.biasVariance)).map (fun r => β * r.2 + ∑ i, r.1 i * y i) =
      gaussianReal 0 (p.biasVariance * ‖β‖₊ ^ 2 +
        p.weightVariance * ((∑ i, ‖y i‖₊ ^ 2) / Fintype.card ι)) := by
    have h1 := map_dotProduct_pi_gaussianReal y (fun _ => 0) fun _ => scaledWeightVariance p ι
    have h2 : (gaussianReal 0 p.biasVariance).map (β * ·) =
        gaussianReal 0 (p.biasVariance * ‖β‖₊ ^ 2) := by
      rw [gaussianReal_map_const_mul, mul_zero, mul_comm]
      congr 2
      ext
      simp
    have h3 : (fun r : (ι → ℝ) × ℝ => β * r.2 + ∑ i, r.1 i * y i) =
        (fun z : ℝ × ℝ => z.1 + z.2) ∘ Prod.map (fun w => y ⬝ᵥ w) (β * ·) := by
      ext r
      simp [dotProduct, mul_comm, add_comm]
    rw [h3, ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_prod_map _ _ (by fun_prop)
      (by fun_prop), h1, h2]
    refine gaussianReal_conv_gaussianReal.trans ?_
    congr 1
    · simp [dotProduct]
    · rw [add_comm, ← Finset.mul_sum, scaledWeightVariance]
      ring
  have hpi := (measurePreserving_arrowProdEquivProdArrow (ι → ℝ) ℝ κ
    (fun _ => Measure.pi fun _ : ι => gaussianReal 0 (scaledWeightVariance p ι))
    fun _ => gaussianReal 0 p.biasVariance).map_eq
  rw [layerGaussianInit_eq_prod_pi, ← hpi,
    Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [← hrow]
  exact Measure.pi_map_pi (f := fun j (r : (ι → ℝ) × ℝ) => β j * r.2 + ∑ i, r.1 i * y j i)
    fun _ => by fun_prop

/-- A linear form in all biases and all weights of one layer is a centred Gaussian variable. -/
theorem map_sum_bias_add_weight_layerGaussianInit (p : InitHyperparams) (β : κ → ℝ)
    (y : κ → ι → ℝ) :
    (layerGaussianInit p ι κ).map (fun q => ∑ j, (β j * q.2 j + ∑ i, q.1 j i * y j i)) =
      gaussianReal 0 (∑ j, (p.biasVariance * ‖β j‖₊ ^ 2 +
        p.weightVariance * ((∑ i, ‖y j i‖₊ ^ 2) / Fintype.card ι))) := by
  have h := map_dotProduct_pi_gaussianReal (fun _ : κ => (1 : ℝ)) (fun _ => 0) fun j =>
    p.biasVariance * ‖β j‖₊ ^ 2 + p.weightVariance * ((∑ i, ‖y j i‖₊ ^ 2) / Fintype.card ι)
  rw [← map_bias_add_weight_layerGaussianInit, Measure.map_map (by fun_prop) (by fun_prop)] at h
  simpa [Function.comp_def, dotProduct] using h

/-- **The law of the output of one layer:** the output neurons are independent Gaussian variables of
variance `C_b + C_W ‖x‖² / |ι|`. -/
theorem map_preactivation_layerGaussianInit (p : InitHyperparams) (x : ι → ℝ) :
    (layerGaussianInit p ι κ).map (fun q => (DenseLayer.ofParams q).preactivation x) =
      Measure.pi fun _ => gaussianReal 0 (p.biasVariance +
        p.weightVariance * ((∑ i, ‖x i‖₊ ^ 2) / Fintype.card ι)) := by
  have h := map_bias_add_weight_layerGaussianInit (κ := κ) p (fun _ => 1) fun _ => x
  simp only [one_mul, nnNorm_one, one_pow, mul_one] at h
  rw [← h]
  congr 1
  ext q j
  simp [DenseLayer.ofParams_def]

omit [Fintype κ] in
/-- A linear combination of the outputs on a batch is a linear form in the bias and the weights. -/
theorem sum_mul_preactivation [Fintype A] (u : A → ℝ) (x : A → ι → ℝ) (q : LayerParams ι κ)
    (j : κ) : ∑ a, u a * (DenseLayer.ofParams q).preactivation (x a) j =
      (∑ a, u a) * q.2 j + ∑ i, q.1 j i * ∑ a, u a * x a i := by
  simp only [DenseLayer.preactivation_apply, DenseLayer.ofParams_def, mul_add,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring

/-- A linear combination of the outputs of one layer on a batch has independent Gaussian
coordinates of variance `C_b (∑ u a)² + C_W ‖∑ u a x a‖² / |ι|`. -/
theorem map_sum_mul_preactivation_layerGaussianInit [Fintype A] (p : InitHyperparams)
    (x : A → ι → ℝ) (u : A → ℝ) :
    (layerGaussianInit p ι κ).map
        (fun q j => ∑ a, u a * (DenseLayer.ofParams q).preactivation (x a) j) =
      Measure.pi fun _ => gaussianReal 0 (p.biasVariance * ‖∑ a, u a‖₊ ^ 2 +
        p.weightVariance * ((∑ i, ‖∑ a, u a * x a i‖₊ ^ 2) / Fintype.card ι)) := by
  rw [← map_bias_add_weight_layerGaussianInit p (fun _ => ∑ a, u a) fun _ i => ∑ a, u a * x a i]
  congr 1
  ext q j
  exact sum_mul_preactivation u x q j

end NeuralNetwork

end

end
