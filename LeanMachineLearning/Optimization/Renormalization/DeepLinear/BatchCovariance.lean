/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.Optimization.Renormalization.DeepLinear.Moments
import LeanMachineLearning.Optimization.Renormalization.DeepLinear.OutputSymmetry
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.ScaleMixture
import LeanMachineLearning.Optimization.Renormalization.DeepLinear.GaussianLayer
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.WickFormula

/-!
# The covariance of the outputs of a deep linear network on a batch

The covariance of two outputs follows the recursion `Σ_{l+1} = C_b + C_W Σ_l`, which starts from the
normalized Gram matrix of the inputs. It is the same at all positive hidden widths. The solution of
the recursion is `layerVariance p (normalizedGram D a b) 1`, where all factors of the hidden layers
are replaced by one.

## Main results

* `NeuralNetwork.layerVariance_one`: the recursion is affine in its initial value.
* `NeuralNetwork.integral_mul_preactivation`: the second moments of the outputs of one layer.
* `NeuralNetwork.MLPShape.covariance_eval_linear`: the covariance of two outputs.
* `NeuralNetwork.MLPShape.covariance_eval_linear_of_biasVariance_eq_zero`: the value
  `(∏ l, C_W l) normalizedGram D a b` without biases.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal

namespace NeuralNetwork

/-- The covariance recursion is affine in its initial value. -/
theorem layerVariance_one (p : ℕ → InitHyperparams) (q : ℝ) (l : ℕ) :
    layerVariance p q 1 l = layerVariance p 0 1 l +
      (∏ i ∈ Finset.range (l + 1), ((p i).weightVariance : ℝ)) * q := by
  induction l with
  | zero => simp [layerVariance_zero]
  | succ l ih =>
    rw [layerVariance_succ, layerVariance_succ, ih, Finset.prod_range_succ _ (l + 1)]
    simp only [Pi.one_apply]
    ring

/-- The first step of the covariance recursion. -/
theorem layerVariance_one_succ (p : ℕ → InitHyperparams) (q : ℝ) (l : ℕ) :
    layerVariance p q 1 (l + 1) = layerVariance (fun i => p (i + 1))
      ((p 0).biasVariance + (p 0).weightVariance * q) 1 l := by
  have h := layerVariance_succ_eq_layerVariance p q 1 l
  rw [layerVariance_zero, Pi.one_apply, mul_one] at h
  exact h

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Every output of one layer has moments of order two. -/
theorem memLp_two_preactivation (p : InitHyperparams) (x : ι → ℝ) (j : κ) :
    MemLp (fun q => (DenseLayer.ofParams q).preactivation x j) 2 (layerGaussianInit p ι κ) := by
  have h := map_preactivation_layerGaussianInit (κ := κ) p x
  have hm : MemLp (fun z : κ → ℝ => z j) 2 ((layerGaussianInit p ι κ).map fun q =>
      (DenseLayer.ofParams q).preactivation x) := by
    rw [h]
    exact (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval _ j)
  exact (memLp_map_measure_iff (g := fun z : κ → ℝ => z j)
    (measurable_pi_apply j).aestronglyMeasurable
    (measurable_preactivation_ofParams x).aemeasurable).1 hm

/-- The second moment of a linear form in the biases and the weights of one layer. -/
theorem integral_sq_sum_bias_add_weight (p : InitHyperparams) (β : κ → ℝ) (y : κ → ι → ℝ) :
    ∫ q, (∑ j, (β j * q.2 j + ∑ i, q.1 j i * y j i)) ^ 2 ∂layerGaussianInit p ι κ =
      ∑ j, (p.biasVariance * β j ^ 2 + p.weightVariance * ((∑ i, y j i ^ 2) / Fintype.card ι)) := by
  have h := integral_pow_gaussianReal_even (∑ j, (p.biasVariance * ‖β j‖₊ ^ 2 +
    p.weightVariance * ((∑ i, ‖y j i‖₊ ^ 2) / Fintype.card ι))) 1
  rw [← map_sum_bias_add_weight_layerGaussianInit, integral_map (by fun_prop) (by fun_prop)] at h
  refine h.trans ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- **The second moments of the outputs of one layer on two inputs.** -/
theorem integral_mul_preactivation [DecidableEq κ] (p : InitHyperparams) (x y : ι → ℝ) (i j : κ) :
    ∫ q, (DenseLayer.ofParams q).preactivation x i * (DenseLayer.ofParams q).preactivation y j
        ∂layerGaussianInit p ι κ =
      if i = j then p.biasVariance + p.weightVariance * ((∑ i, x i * y i) / Fintype.card ι)
        else 0 := by
  have key (c : ℝ) (q : LayerParams ι κ) : (DenseLayer.ofParams q).preactivation x i +
      c * (DenseLayer.ofParams q).preactivation y j =
      ∑ l, (((if i = l then 1 else 0) + c * if j = l then 1 else 0) * q.2 l +
        ∑ k, q.1 l k * ((if i = l then x k else 0) + c * if j = l then y k else 0)) := by
    have hl (l : κ) : ((if i = l then 1 else 0) + c * if j = l then 1 else 0) * q.2 l +
        ∑ k, q.1 l k * ((if i = l then x k else 0) + c * if j = l then y k else 0) =
        (if i = l then (DenseLayer.ofParams q).preactivation x l else 0) +
          c * if j = l then (DenseLayer.ofParams q).preactivation y l else 0 := by
      by_cases h1 : i = l <;> by_cases h2 : j = l <;>
        simp [h1, h2, DenseLayer.preactivation_apply, DenseLayer.ofParams_def, mul_add,
          Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
      ring
    rw [Finset.sum_congr rfl fun l _ => hl l]
    simp [Finset.sum_add_distrib, -DenseLayer.preactivation_apply]
  have hx := memLp_two_preactivation (κ := κ) p x i
  have hy := memLp_two_preactivation (κ := κ) p y j
  have hint (c : ℝ) : Integrable (fun q => ((DenseLayer.ofParams q).preactivation x i +
      c * (DenseLayer.ofParams q).preactivation y j) ^ 2) (layerGaussianInit p ι κ) :=
    (hx.add (hy.const_mul c)).integrable_sq
  have h (q : LayerParams ι κ) : (DenseLayer.ofParams q).preactivation x i *
      (DenseLayer.ofParams q).preactivation y j =
      (((DenseLayer.ofParams q).preactivation x i +
        1 * (DenseLayer.ofParams q).preactivation y j) ^ 2 -
      ((DenseLayer.ofParams q).preactivation x i +
        (-1) * (DenseLayer.ofParams q).preactivation y j) ^ 2) / 4 := by ring
  simp only [h]
  have hsq : ∑ k, (x k + 1 * y k) ^ 2 = ∑ k, (x k + -1 * y k) ^ 2 + 4 * ∑ k, x k * y k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [integral_div, integral_sub (hint 1) (hint (-1))]
  simp only [key]
  rw [integral_sq_sum_bias_add_weight, integral_sq_sum_bias_add_weight, ← Finset.sum_sub_distrib,
    Finset.sum_div]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, Finset.sum_eq_single i]
    · simp only [ite_true]
      rw [hsq]
      ring
    · intro l _ hl
      simp [hl.symm]
    · simp
  · rw [ite_eq_right hij]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases h1 : i = l
    · have h2 : j ≠ l := fun h2 => hij (h1.trans h2.symm)
      simp [h1, h2]
    · simp [h1]

/-- The normalized Gram matrix of the outputs of one layer is integrable. -/
theorem integrable_normalizedGram_preactivation {A : Type*} (p : InitHyperparams)
    (x : A → ι → ℝ) (a b : A) :
    Integrable (fun q : LayerParams ι κ =>
      normalizedGram (fun a => (DenseLayer.ofParams q).preactivation (x a)) a b)
      (layerGaussianInit p ι κ) := by
  simp only [normalizedGram_apply]
  exact (integrable_finsetSum _ fun j _ => (memLp_two_preactivation p (x a) j).integrable_mul
    (memLp_two_preactivation p (x b) j)).div_const _

/-- The mean of the normalized Gram matrix of the outputs of one layer. -/
theorem integral_normalizedGram_preactivation {A : Type*} [Nonempty κ] (p : InitHyperparams)
    (x : A → ι → ℝ) (a b : A) :
    ∫ q, normalizedGram (fun a => (DenseLayer.ofParams q).preactivation (x a)) a b
        ∂layerGaussianInit p ι κ =
      p.biasVariance + p.weightVariance * normalizedGram x a b := by
  classical
  have hint (j : κ) : Integrable (fun q : LayerParams ι κ =>
      (DenseLayer.ofParams q).preactivation (x a) j * (DenseLayer.ofParams q).preactivation (x b) j)
      (layerGaussianInit p ι κ) :=
    (memLp_two_preactivation p (x a) j).integrable_mul (memLp_two_preactivation p (x b) j)
  simp only [normalizedGram_apply]
  rw [integral_div, integral_finsetSum _ fun j _ => hint j]
  have hcard : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [integral_mul_preactivation, ite_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hcard

namespace MLPShape

variable {m n : ℕ}

/-- Products of two outputs are integrable. -/
theorem integrable_mul_eval_linear (S : MLPShape m n) (p : ℕ → InitHyperparams)
    (x y : Fin m → ℝ) (i j : Fin n) :
    Integrable (fun θ => S.eval id θ x i * S.eval id θ y j)
      (S.gaussianInit (S.layerwiseHyperparams p)) := by
  have hmem (x : Fin m → ℝ) (i : Fin n) : MemLp (fun θ => S.eval id θ x i) 2
      (S.gaussianInit (S.layerwiseHyperparams p)) := by
    have heval : Measurable fun θ => S.eval id θ x i := (measurable_pi_apply i).comp
      ((S.measurable_eval measurable_id).comp (measurable_id.prodMk measurable_const))
    refine (memLp_two_iff_integrable_sq heval.aestronglyMeasurable).2 ?_
    simpa using S.integrable_prod_eval_linear p x fun _ : Fin 2 => i
  exact (hmem x i).integrable_mul (hmem y j)

/-- **The second moments of the outputs on two inputs.** -/
theorem integral_mul_eval_linear_batch (S : MLPShape m n) (p : ℕ → InitHyperparams)
    (hS : ∀ k ∈ S.hiddenWidths, 0 < k) {A : Type*} (D : A → Fin m → ℝ) (a b : A) (i j : Fin n) :
    ∫ θ, S.eval id θ (D a) i * S.eval id θ (D b) j ∂S.gaussianInit (S.layerwiseHyperparams p) =
      if i = j then layerVariance p (normalizedGram D a b) 1 S.hiddenWidths.length else 0 := by
  induction S generalizing p with
  | @output m n =>
    exact (integral_mul_preactivation (p 0) (D a) (D b) i j).trans (by
      simp [layerVariance_zero, normalizedGram_apply])
  | @hidden m n k tail ih =>
    have hk : 0 < k := hS k (by simp)
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    have hint := (hidden tail).integrable_mul_eval_linear p (D a) (D b) i j
    refine (integral_prod (μ := layerGaussianInit (p 0) (Fin m) (Fin k))
      (ν := tail.gaussianInit (tail.layerwiseHyperparams fun l => p (l + 1))) _ hint).trans ?_
    refine (integral_congr_ae (ae_of_all _ fun q => ih (fun l => p (l + 1))
      (fun k hk => hS k (List.mem_cons_of_mem _ hk))
      (fun a => (DenseLayer.ofParams q).preactivation (D a)) i j)).trans ?_
    by_cases hij : i = j
    · simp only [hij, ite_true, hiddenWidths_hidden, List.length_cons]
      refine (integral_congr_ae (ae_of_all _ fun q => layerVariance_one _ _ _)).trans ?_
      rw [integral_add (integrable_const _)
        ((integrable_normalizedGram_preactivation (p 0) D a b).const_mul _), integral_const_mul,
        integral_normalizedGram_preactivation]
      simp only [integral_const, probReal_univ, one_smul]
      rw [← layerVariance_one, layerVariance_one_succ]
    · simp [hij]

/-- **The covariance of two outputs of a deep linear network** solves the recursion
`Σ_{l+1} = C_b + C_W Σ_l`, which starts from the normalized Gram matrix of the inputs. Different
output neurons are uncorrelated. -/
theorem covariance_eval_linear (S : MLPShape m n) (p : ℕ → InitHyperparams)
    (hS : ∀ k ∈ S.hiddenWidths, 0 < k) {A : Type*} (D : A → Fin m → ℝ) (a b : A) (i j : Fin n) :
    cov[fun θ => S.eval id θ (D a) i, fun θ => S.eval id θ (D b) j;
        S.gaussianInit (S.layerwiseHyperparams p)] =
      if i = j then layerVariance p (normalizedGram D a b) 1 S.hiddenWidths.length else 0 := by
  have h0 (x : Fin m → ℝ) (i : Fin n) :
      ∫ θ, S.eval id θ x i ∂S.gaussianInit (S.layerwiseHyperparams p) = 0 :=
    S.integral_eval_linear_eq_zero_of_odd p (fun _ : Unit => x) (F := fun z => z () i)
      (Continuous.stronglyMeasurable (by fun_prop)) fun z => rfl
  simp only [covariance, h0, sub_zero]
  exact S.integral_mul_eval_linear_batch p hS D a b i j

/-- **The covariance without biases** is the product of the weight variances times the normalized
Gram matrix of the inputs. -/
theorem covariance_eval_linear_of_biasVariance_eq_zero (S : MLPShape m n)
    (p : ℕ → InitHyperparams) (hp : ∀ l < S.depth, (p l).biasVariance = 0)
    (hS : ∀ k ∈ S.hiddenWidths, 0 < k) {A : Type*} (D : A → Fin m → ℝ) (a b : A) (i j : Fin n) :
    cov[fun θ => S.eval id θ (D a) i, fun θ => S.eval id θ (D b) j;
        S.gaussianInit (S.layerwiseHyperparams p)] =
      if i = j then (∏ l ∈ Finset.range S.depth, ((p l).weightVariance : ℝ)) *
        normalizedGram D a b else 0 := by
  have hd := S.depth_eq_length_hiddenWidths_add_one
  rw [S.covariance_eval_linear p hS, layerVariance_eq_prod _ _ _ fun i hi => hp i (by omega), hd]
  simp

end MLPShape

end NeuralNetwork

end

end
