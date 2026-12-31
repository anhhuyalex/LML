/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiNeg
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.MapProdFiberLaw
import LeanMachineLearning.Optimization.Renormalization.DeepLinear.GaussianLayer
public import TauCeti.Probability.Distributions.Gaussian.Symmetry
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.Basic

/-!
# Symmetries of the output of a deep linear network

The law of the outputs on a batch does not change when all outputs change their sign, because the
weights and biases of the last layer are symmetric. It depends on the inputs only through their
normalized Gram matrix. Both statements hold with biases and at every width.

## Main results

* `NeuralNetwork.MLPShape.map_neg_eval_linear_gaussianInit`: invariance under a change of sign.
* `NeuralNetwork.MLPShape.integral_eval_linear_eq_zero_of_odd`: odd functions of the outputs have
  integral zero.
* `NeuralNetwork.MLPShape.map_eval_linear_congr_normalizedGram`: batches with the same
  normalized Gram matrix give the same output law, also for different input dimensions.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal

namespace NeuralNetwork

/-- The Gaussian law of the parameters of one layer is symmetric. -/
theorem map_neg_layerGaussianInit {ι κ : Type*} [Fintype ι] [Fintype κ] (p : InitHyperparams) :
    (layerGaussianInit p ι κ).map (fun q => -q) = layerGaussianInit p ι κ := by
  rw [layerGaussianInit_def]
  have h := Measure.map_prod_map (Measure.pi fun _ : κ => Measure.pi fun _ : ι =>
    gaussianReal 0 (scaledWeightVariance p ι)) (Measure.pi fun _ : κ => gaussianReal 0
      p.biasVariance) (f := fun W => -W) (g := fun b => -b) measurable_neg measurable_neg
  have h1 := (measurePreserving_pi _ _ fun _ : κ => Measure.measurePreserving_neg
    (Measure.pi fun _ : ι => gaussianReal 0 (scaledWeightVariance p ι))).map_eq
  have h2 := Measure.map_neg_eq_self (Measure.pi fun _ : κ => gaussianReal 0 p.biasVariance)
  exact h.symm.trans (congrArg₂ Measure.prod h1 h2)

/-- The law of the outputs of one layer on a batch as a function of the batch index and the
neuron. -/
theorem map_preactivation_layerGaussianInit_eq_map_multivariateGaussian {A ι κ : Type*} [Fintype A]
    [DecidableEq A] [Fintype ι] [Fintype κ] (p : InitHyperparams) (x : A → ι → ℝ) :
    (layerGaussianInit p ι κ).map (fun q a => (DenseLayer.ofParams q).preactivation (x a)) =
      (Measure.pi fun _ : κ => multivariateGaussian 0 fun a b : A =>
        (p.biasVariance : ℝ) + p.weightVariance * normalizedGram x a b).map fun z a j => z j a := by
  rw [← map_preactivation_batch_layerGaussianInit, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- The law of the outputs of one layer on a batch depends on the inputs only through their
normalized Gram matrix. -/
theorem map_preactivation_congr_normalizedGram {A ι ι' κ : Type*} [Finite A] [Fintype ι]
    [Fintype ι'] [Fintype κ] (p : InitHyperparams) (x : A → ι → ℝ) (x' : A → ι' → ℝ)
    (h : normalizedGram x = normalizedGram x') :
    (layerGaussianInit p ι κ).map (fun q a => (DenseLayer.ofParams q).preactivation (x a)) =
      (layerGaussianInit p ι' κ).map fun q a => (DenseLayer.ofParams q).preactivation (x' a) := by
  classical
  have := Fintype.ofFinite A
  rw [map_preactivation_layerGaussianInit_eq_map_multivariateGaussian,
    map_preactivation_layerGaussianInit_eq_map_multivariateGaussian, h]

namespace MLPShape

variable {A : Type*} {m n : ℕ}

/-- **The law of the outputs on a batch is symmetric.** -/
theorem map_neg_eval_linear_gaussianInit (S : MLPShape m n) (p : ℕ → InitHyperparams)
    (D : A → Fin m → ℝ) :
    (S.gaussianInit (S.layerwiseHyperparams p)).map (fun θ a => -S.eval id θ (D a)) =
      (S.gaussianInit (S.layerwiseHyperparams p)).map fun θ a => S.eval id θ (D a) := by
  induction S generalizing p with
  | @output m n =>
    rw [map_eval_linear_gaussianInit_output p D fun y a => -y a,
      map_eval_linear_gaussianInit_output p D fun y => y]
    conv_rhs => rw [← map_neg_layerGaussianInit, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    ext q a j
    simp [DenseLayer.ofParams_def, DenseLayer.preactivation_apply, Finset.sum_neg_distrib]
    ring
  | @hidden m n k tail ih =>
    have heval : Measurable fun θ : LayerParams (Fin m) (Fin k) × tail.Params => fun a : A =>
        tail.eval id θ.2 ((DenseLayer.ofParams θ.1).preactivation (D a)) := by
      refine measurable_pi_iff.2 fun a => (tail.measurable_eval measurable_id).comp
        (measurable_snd.prodMk ((measurable_preactivation_ofParams (D a)).comp measurable_fst))
    have hneg : Measurable fun θ : LayerParams (Fin m) (Fin k) × tail.Params => fun a : A =>
        -tail.eval id θ.2 ((DenseLayer.ofParams θ.1).preactivation (D a)) := heval.neg
    rw [map_eval_linear_gaussianInit_hidden tail p D fun y a => -y a,
      map_eval_linear_gaussianInit_hidden tail p D fun y => y,
      Measure.map_prod_eq_bind_map _ _ heval, Measure.map_prod_eq_bind_map _ _ hneg]
    simp only [ih]

/-- An odd function of the outputs on a batch has integral zero. -/
theorem integral_eval_linear_eq_zero_of_odd (S : MLPShape m n)
    (p : ℕ → InitHyperparams) (D : A → Fin m → ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : (A → Fin n → ℝ) → E} (hF : StronglyMeasurable F)
    (hodd : ∀ z, F (-z) = -F z) :
    ∫ θ, F (fun a => S.eval id θ (D a)) ∂S.gaussianInit (S.layerwiseHyperparams p) = 0 := by
  have heval : Measurable fun θ : S.Params => fun a : A => S.eval id θ (D a) :=
    measurable_pi_iff.2 fun a =>
      (S.measurable_eval measurable_id).comp (measurable_id.prodMk measurable_const)
  have h1 := integral_map heval.aemeasurable (μ := S.gaussianInit (S.layerwiseHyperparams p))
    hF.aestronglyMeasurable
  have h2 := integral_map heval.neg.aemeasurable (μ := S.gaussianInit (S.layerwiseHyperparams p))
    hF.aestronglyMeasurable
  have h3 := S.map_neg_eval_linear_gaussianInit p D
  rw [← h1]
  have h4 : ∫ θ, F (-fun a => S.eval id θ (D a))
      ∂S.gaussianInit (S.layerwiseHyperparams p) = _ :=
    h2.symm.trans ((congrArg (∫ z, F z ∂·) h3).trans h1)
  simp only [hodd, integral_neg] at h4
  rw [h1]
  have h5 : (2 : ℝ) • ∫ θ, F (fun a => S.eval id θ (D a))
      ∂S.gaussianInit (S.layerwiseHyperparams p) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h4]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h5).resolve_left two_ne_zero

/-- **The output law depends on the inputs only through their normalized Gram matrix.** The input
dimensions of the two networks may differ. -/
theorem map_eval_linear_hidden_congr_normalizedGram [Finite A] {m' k : ℕ} (tail : MLPShape k n)
    (p : ℕ → InitHyperparams) (D : A → Fin m → ℝ) (D' : A → Fin m' → ℝ)
    (h : normalizedGram D = normalizedGram D') :
    ((hidden tail).gaussianInit ((hidden tail).layerwiseHyperparams p)).map
        (fun θ a => (hidden tail).eval id θ (D a)) =
      ((hidden tail).gaussianInit ((hidden tail).layerwiseHyperparams p)).map
        fun θ a => (hidden tail).eval id θ (D' a) := by
  have hG : Measurable fun z : (A → Fin k → ℝ) × tail.Params => fun a =>
      tail.eval id z.2 (z.1 a) :=
    measurable_pi_iff.2 fun a => (tail.measurable_eval measurable_id).comp
      (measurable_snd.prodMk ((measurable_pi_apply a).comp measurable_fst))
  have key {l : ℕ} (D : A → Fin l → ℝ) : ((layerGaussianInit (p 0) (Fin l) (Fin k)).prod
      (tail.gaussianInit (tail.layerwiseHyperparams fun l => p (l + 1)))).map
        (fun q a => tail.eval id q.2 ((DenseLayer.ofParams q.1).preactivation (D a))) =
      (((layerGaussianInit (p 0) (Fin l) (Fin k)).map fun q a =>
        (DenseLayer.ofParams q).preactivation (D a)).prod
          (tail.gaussianInit (tail.layerwiseHyperparams fun l => p (l + 1)))).map
            fun z a => tail.eval id z.2 (z.1 a) := by
    have h1 := Measure.map_prod_map (layerGaussianInit (p 0) (Fin l) (Fin k))
      (tail.gaussianInit (tail.layerwiseHyperparams fun l => p (l + 1)))
      (f := fun q a => (DenseLayer.ofParams q).preactivation (D a)) (by fun_prop) measurable_id
    rw [Measure.map_id] at h1
    rw [h1, Measure.map_map hG (by fun_prop)]
    rfl
  have hD := map_eval_linear_gaussianInit_hidden tail p D fun y => y
  have hD' := map_eval_linear_gaussianInit_hidden tail p D' fun y => y
  rw [key] at hD hD'
  rw [hD, hD', map_preactivation_congr_normalizedGram (p 0) D D' h]

/-- The output law of a fixed network depends on the inputs only through their normalized Gram
matrix. -/
theorem map_eval_linear_congr_normalizedGram [Finite A] (S : MLPShape m n)
    (p : ℕ → InitHyperparams) (D D' : A → Fin m → ℝ) (h : normalizedGram D = normalizedGram D') :
    (S.gaussianInit (S.layerwiseHyperparams p)).map (fun θ a => S.eval id θ (D a)) =
      (S.gaussianInit (S.layerwiseHyperparams p)).map fun θ a => S.eval id θ (D' a) := by
  cases S with
  | output =>
    rw [map_eval_linear_gaussianInit_output p D fun y => y,
      map_eval_linear_gaussianInit_output p D' fun y => y,
      map_preactivation_congr_normalizedGram (p 0) D D' h]
  | hidden tail => exact map_eval_linear_hidden_congr_normalizedGram tail p D D' h

end MLPShape

end NeuralNetwork

end

end
