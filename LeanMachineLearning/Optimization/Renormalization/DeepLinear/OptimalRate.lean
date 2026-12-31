/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.Optimization.Renormalization.DeepLinear.GaussianApproximation
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.OneAddRpowRate
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.Basic
import LeanMachineLearning.Optimization.Renormalization.DeepLinear.GaussianLayer

/-!
# The order `1 / n` of the Gaussian approximation is optimal

For one hidden layer of width `w` and no biases, the characteristic function of the output on one
input is `(1 + U / w) ^ (-w / 2)`, where `U` is the variance of the linear form. Its distance from
the Gaussian value `exp (-U / 2)` is `U² / 4 * exp (-U / 2) / w` to first order. So the rate in
`NeuralNetwork.MLPShape.integral_cos_eval_linear_sub_mem_Icc` cannot be improved, and the constant
`U² / 4` there is sharp for small `U`.

## Main results

* `NeuralNetwork.MLPShape.integral_cos_eval_linear_one_hidden`: the characteristic function.
* `NeuralNetwork.MLPShape.tendsto_mul_integral_cos_eval_linear_sub`: the first-order distance.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory TauCeti.Probability Filter
open scoped Topology

namespace NeuralNetwork.MLPShape

variable {m n k : ℕ}

/-- **The characteristic function for one hidden layer** of width `k`, on one input and without
biases. -/
theorem integral_cos_eval_linear_one_hidden (hk : 0 < k) (p : ℕ → InitHyperparams)
    (h0 : (p 0).biasVariance = 0) (h1 : (p 1).biasVariance = 0) (x : Fin m → ℝ) (t : Fin n → ℝ) :
    ∫ θ, Real.cos (∑ j, t j * (hidden (k := k) output : MLPShape m n).eval id θ x j)
        ∂(hidden (k := k) output : MLPShape m n).gaussianInit
          ((hidden (k := k) output : MLPShape m n).layerwiseHyperparams p) =
      (1 + (p 0).weightVariance * (p 1).weightVariance * ((∑ i, x i ^ 2) / m) * (∑ j, t j ^ 2) / k)
        ^ (-((k : ℝ) / 2)) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  set U : ℝ := (p 0).weightVariance * (p 1).weightVariance * ((∑ i, x i ^ 2) / m) * ∑ j, t j ^ 2
    with hU
  have hU0 : 0 ≤ U := by positivity
  have h := integral_cos_eval_linear_hidden (output : MLPShape k n) p (fun _ : Unit => x)
    fun _ => t
  simp only [Finset.univ_unique, Finset.sum_singleton] at h
  rw [h]
  have hlaw := map_meanSq_preactivation_layerGaussianInit (κ := Fin k) (p 0) x
  have h2 (q : LayerParams (Fin m) (Fin k)) :
      ∫ θ, Real.cos (∑ j, t j * (output : MLPShape k n).eval id θ
          ((DenseLayer.ofParams q).preactivation x) j)
        ∂(output : MLPShape k n).gaussianInit
          ((output : MLPShape k n).layerwiseHyperparams fun l => p (l + 1)) =
      Real.exp (-((p 1).weightVariance * (∑ j, t j ^ 2) / 2 *
        ((∑ j, (DenseLayer.ofParams q).preactivation x j ^ 2) / Fintype.card (Fin k)))) := by
    have h3 := integral_cos_eval_linear_output (fun l => p (l + 1))
      (fun _ : Unit => (DenseLayer.ofParams q).preactivation x) fun _ => t
    simp only [Finset.univ_unique, Finset.sum_singleton] at h3
    rw [h3, linearFormVariance_def]
    simp only [Finset.univ_unique, Finset.sum_singleton, layerVariance_zero, normalizedGram_self,
      zero_add, h1, NNReal.coe_zero]
    rw [← Finset.sum_mul]
    simp only [← sq]
    ring_nf
  have hmeas : Measurable fun q : LayerParams (Fin m) (Fin k) =>
      (∑ j, (DenseLayer.ofParams q).preactivation x j ^ 2) / (Fintype.card (Fin k) : ℝ) :=
    (Finset.measurable_sum _ fun j _ => ((measurable_pi_apply j).comp
      (measurable_preactivation_ofParams x)).pow_const 2).div_const _
  simp only [h2]
  rw [← integral_map (φ := fun q : LayerParams (Fin m) (Fin k) =>
      (∑ j, (DenseLayer.ofParams q).preactivation x j ^ 2) / (Fintype.card (Fin k) : ℝ))
      (f := fun y => Real.exp (-((p 1).weightVariance * (∑ j, t j ^ 2) / 2 * y)))
      hmeas.aemeasurable (by fun_prop), hlaw, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  have hmgf := mgf_id_chiSquaredMeasure hk'.le (t := -(U / (2 * k)))
    ((neg_nonpos.2 (by positivity)).trans_lt (by norm_num))
  rw [mgf] at hmgf
  simp only [h0, NNReal.coe_zero, zero_add, Fintype.card_fin]
  convert hmgf using 2
  · ext y
    simp only [id_eq, hU]
    congr 1
    field_simp
  · field_simp
    ring

/-- **The rate `1 / k` is optimal.** For one hidden layer of width `k → ∞`, the characteristic
function differs from the Gaussian one by `U² / 4 * exp (-U / 2) / k` to first order. -/
theorem tendsto_mul_integral_cos_eval_linear_sub (p : ℕ → InitHyperparams)
    (h0 : (p 0).biasVariance = 0) (h1 : (p 1).biasVariance = 0) (x : Fin m → ℝ) (t : Fin n → ℝ)
    {U : ℝ} (hU : U = (p 0).weightVariance * (p 1).weightVariance * ((∑ i, x i ^ 2) / m) *
      ∑ j, t j ^ 2) :
    Tendsto (fun k : ℕ => (k : ℝ) *
      (∫ θ, Real.cos (∑ j, t j * (hidden (k := k) output : MLPShape m n).eval id θ x j)
        ∂(hidden (k := k) output : MLPShape m n).gaussianInit
          ((hidden (k := k) output : MLPShape m n).layerwiseHyperparams p) -
        Real.exp (-(U / 2)))) atTop (𝓝 (U ^ 2 / 4 * Real.exp (-(U / 2)))) := by
  refine (Real.tendsto_mul_one_add_div_rpow_sub_exp (hU ▸ by positivity)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [integral_cos_eval_linear_one_hidden hk p h0 h1, hU]

end NeuralNetwork.MLPShape

end

end
