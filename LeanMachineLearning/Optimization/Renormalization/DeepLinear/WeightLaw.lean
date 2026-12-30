/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.Optimization.Renormalization.DeepLinear.GaussianLayer
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.WickFormula
public import LeanMachineLearning.Optimization.Renormalization.ParameterizedMLP
import LeanMachineLearning.Optimization.Renormalization.DeepLinear.Basic

/-!
# The moments of a deep linear network depend on the law of the weights

At finite width the formulas for the moments of a deep linear network need Gaussian weights. This
file contains the smallest example: one hidden layer of width one, one input, one output and no
biases. If the weights are independent with law `ν`, then the fourth moment of the output is
`(∫ w ^ 4 dν) ^ 2 x ^ 4`. Standard Gaussian weights give `9 x ^ 4` and random signs give `x ^ 4`,
although both laws have mean zero and variance one.

## Main results

* `NeuralNetwork.MLPShape.integral_eval_linear_width_one_pow_four`: the fourth moment for a general
  law of the weights.
* `NeuralNetwork.MLPShape.integral_eval_linear_width_one_sign`: random signs.
* `NeuralNetwork.MLPShape.integral_eval_linear_width_one_gaussian`: Gaussian weights.
-/

public section

open MeasureTheory ProbabilityTheory

namespace NeuralNetwork.MLPShape

/-- **The fourth moment of the output of the network `x ↦ w₂ w₁ x`** with independent weights of law
`ν` and biases equal to zero. -/
theorem integral_eval_linear_width_one_pow_four (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (x : Fin 1 → ℝ) :
    ∫ θ, (hidden (k := 1) output : MLPShape 1 1).eval id θ x 0 ^ 4
        ∂(((Measure.pi fun _ : Fin 1 => Measure.pi fun _ : Fin 1 => ν).prod
          (Measure.pi fun _ : Fin 1 => Measure.dirac 0)).prod
            ((Measure.pi fun _ : Fin 1 => Measure.pi fun _ : Fin 1 => ν).prod
              (Measure.pi fun _ : Fin 1 => Measure.dirac 0))) =
      (∫ w, w ^ 4 ∂ν) ^ 2 * x 0 ^ 4 := by
  set P := (Measure.pi fun _ : Fin 1 => Measure.pi fun _ : Fin 1 => ν).prod
    (Measure.pi fun _ : Fin 1 => (Measure.dirac 0 : Measure ℝ)) with hP
  have hb : ∀ᵐ q ∂P, q.2 0 = 0 := by
    refine Measure.quasiMeasurePreserving_snd.ae (p := fun b : Fin 1 → ℝ => b 0 = 0) ?_
    refine (measurePreserving_eval (fun _ : Fin 1 => (Measure.dirac 0 : Measure ℝ))
      0).quasiMeasurePreserving.ae (p := fun b => b = 0) ?_
    exact (ae_dirac_iff (measurableSet_singleton 0)).2 rfl
  have hw : MeasurePreserving (fun q : LayerParams (Fin 1) (Fin 1) => q.1 0 0) P ν :=
    (measurePreserving_eval (fun _ : Fin 1 => ν) 0).comp
      ((measurePreserving_eval (fun _ : Fin 1 => Measure.pi fun _ : Fin 1 => ν) 0).comp
        measurePreserving_fst)
  have h : ∀ᵐ θ ∂P.prod P, (hidden (k := 1) output : MLPShape 1 1).eval id θ x 0 ^ 4 =
      (θ.1.1 0 0 ^ 4 * x 0 ^ 4) * θ.2.1 0 0 ^ 4 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hb,
      Measure.quasiMeasurePreserving_snd.ae hb] with θ h1 h2
    have h3 : (hidden (k := 1) output : MLPShape 1 1).eval id θ x 0 =
        θ.2.2 0 + ∑ i, θ.2.1 0 i * (θ.1.2 i + ∑ j, θ.1.1 i j * x j) := by
      rw [eval_id_hidden]
      refine (DenseLayer.preactivation_apply _ _ _).trans ?_
      simp only [DenseLayer.preactivation_apply]
      rfl
    have h4 : θ.1.2 0 = 0 := h1
    have h5 : θ.2.2 0 = 0 := h2
    rw [h3]
    simp only [Fin.sum_univ_one, h4, h5]
    ring
  have hi : ∫ q, q.1 0 0 ^ 4 ∂P = ∫ w, w ^ 4 ∂ν :=
    hw.hasLaw.integral_comp (f := fun w => w ^ 4) (by fun_prop)
  refine (integral_congr_ae h).trans ((integral_prod_mul (fun q : LayerParams (Fin 1) (Fin 1) =>
    q.1 0 0 ^ 4 * x 0 ^ 4) fun q : LayerParams (Fin 1) (Fin 1) => q.1 0 0 ^ 4).trans ?_)
  rw [integral_mul_const, hi]
  ring

/-- **Random signs.** If the two weights are independent and equal to `1` or `-1` with probability
one half, then the fourth moment of the output is `x ^ 4`. -/
theorem integral_eval_linear_width_one_sign (x : Fin 1 → ℝ) (ν : Measure ℝ)
    [IsProbabilityMeasure ν]
    (hν : ν = (2⁻¹ : ENNReal) • Measure.dirac 1 + (2⁻¹ : ENNReal) • Measure.dirac (-1)) :
    ∫ θ, (hidden (k := 1) output : MLPShape 1 1).eval id θ x 0 ^ 4
        ∂(((Measure.pi fun _ : Fin 1 => Measure.pi fun _ : Fin 1 => ν).prod
          (Measure.pi fun _ : Fin 1 => Measure.dirac 0)).prod
            ((Measure.pi fun _ : Fin 1 => Measure.pi fun _ : Fin 1 => ν).prod
              (Measure.pi fun _ : Fin 1 => Measure.dirac 0))) = x 0 ^ 4 := by
  have h : ∀ᵐ w ∂ν, w ^ 4 = 1 := by
    rw [hν]
    refine ae_add_measure_iff.2 ⟨Measure.ae_smul_measure ?_ _, Measure.ae_smul_measure ?_ _⟩ <;>
      exact (ae_dirac_iff (measurableSet_eq_fun (by fun_prop) (by fun_prop))).2 (by norm_num)
  rw [integral_eval_linear_width_one_pow_four, integral_congr_ae h]
  simp

/-- **Gaussian weights.** If the two weights are independent standard Gaussian variables, then the
fourth moment of the output is `9 x ^ 4`. -/
theorem integral_eval_linear_width_one_gaussian (x : Fin 1 → ℝ) :
    ∫ θ, (hidden (k := 1) output : MLPShape 1 1).eval id θ x 0 ^ 4
        ∂(((Measure.pi fun _ : Fin 1 => Measure.pi fun _ : Fin 1 => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin 1 => Measure.dirac 0)).prod
            ((Measure.pi fun _ : Fin 1 => Measure.pi fun _ : Fin 1 => gaussianReal 0 1).prod
              (Measure.pi fun _ : Fin 1 => Measure.dirac 0))) = 9 * x 0 ^ 4 := by
  have h := integral_pow_gaussianReal_even 1 2
  norm_num [Nat.factorial] at h
  rw [integral_eval_linear_width_one_pow_four, h]
  norm_num

end NeuralNetwork.MLPShape
