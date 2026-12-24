/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Renormalization.Cumulant
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.Moments
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.OutputSymmetry

/-!
# Fluctuations of the output of a deep linear network

The output on one input is `√V • g` with a random variance `V`. The connected correlations of the
output are therefore cumulants of `V`: the joint fourth cumulant is the pairing tensor times the
variance of `V`, which is also the covariance of the squares of two different output coordinates.
All these statements hold with biases. Without biases the values are explicit.

## Main results

* `NeuralNetwork.MLPShape.jointCumulant_four_eval_linear`: the fourth cumulant.
* `NeuralNetwork.MLPShape.covariance_sq_eval_linear`: the covariance of two squared coordinates.
* `NeuralNetwork.variance_layerVariance`: the variance of `V` without biases.
* `NeuralNetwork.thirdCumulant_layerVariance`: the third cumulant of `V` without biases.
* `NeuralNetwork.MLPShape.integral_meanSq_eval_linear_pow`: the moments of the mean square.
* `NeuralNetwork.MLPShape.integral_meanSq_eval_linear_rpow`: its real moments without biases.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal

namespace NeuralNetwork

section LayerVariance

variable (w : ℕ → ℕ) (p : ℕ → InitHyperparams) (q : ℝ) (l : ℕ)

theorem memLp_two_layerVariance : MemLp (fun r => layerVariance p q r l) 2 (layerFactorLaw w) :=
  (memLp_two_iff_integrable_sq (Measurable.aestronglyMeasurable (by fun_prop))).2
    (integrable_layerVariance_pow w p q l 2)

/-- **The variance of the random variance `V` without biases** is
`(∏ i < l, (1 + 2 / n i) - 1) K ^ 2`, where `K` is the mean of `V`. -/
theorem variance_layerVariance (hp : ∀ i ≤ l, (p i).biasVariance = 0) (hw : ∀ i < l, 0 < w i) :
    Var[fun r => layerVariance p q r l; layerFactorLaw w] =
      (∏ i ∈ Finset.range l, (1 + 2 / (w i : ℝ)) - 1) *
        ((∏ i ∈ Finset.range (l + 1), ((p i).weightVariance : ℝ)) * q) ^ 2 := by
  have h1 := integral_layerVariance_pow w p q l 1 hp hw
  have h2 := integral_layerVariance_pow w p q l 2 hp hw
  simp only [pow_one, widthMomentFactor_one, Finset.prod_const_one, mul_one] at h1
  simp only [widthMomentFactor_two] at h2
  rw [variance_eq_sub (memLp_two_layerVariance w p q l), h1]
  simp only [Pi.pow_apply, h2]
  ring

/-- The third cumulant of the random variance `V` without biases. -/
theorem thirdCumulant_layerVariance (hp : ∀ i ≤ l, (p i).biasVariance = 0)
    (hw : ∀ i < l, 0 < w i) :
    ∫ r, layerVariance p q r l ^ 3 ∂layerFactorLaw w -
        3 * (∫ r, layerVariance p q r l ^ 2 ∂layerFactorLaw w) *
          ∫ r, layerVariance p q r l ∂layerFactorLaw w +
        2 * (∫ r, layerVariance p q r l ∂layerFactorLaw w) ^ 3 =
      (∏ i ∈ Finset.range l, ((1 + 2 / (w i : ℝ)) * (1 + 4 / (w i : ℝ))) -
        3 * ∏ i ∈ Finset.range l, (1 + 2 / (w i : ℝ)) + 2) *
        ((∏ i ∈ Finset.range (l + 1), ((p i).weightVariance : ℝ)) * q) ^ 3 := by
  have h1 := integral_layerVariance_pow w p q l 1 hp hw
  simp only [pow_one, widthMomentFactor_one, Finset.prod_const_one, mul_one] at h1
  rw [h1, integral_layerVariance_pow w p q l 2 hp hw, integral_layerVariance_pow w p q l 3 hp hw]
  simp only [widthMomentFactor_two, widthMomentFactor_three]
  ring

/-- Real moments of the random variance `V` without biases. -/
theorem integral_layerVariance_rpow (hp : ∀ i ≤ l, (p i).biasVariance = 0) (hq : 0 ≤ q) (s : ℝ)
    (hw : ∀ i < l, 0 < w i) (hs : ∀ i < l, -((w i : ℝ) / 2) < s) :
    ∫ r, layerVariance p q r l ^ s ∂layerFactorLaw w =
      ((∏ i ∈ Finset.range (l + 1), ((p i).weightVariance : ℝ)) * q) ^ s *
        ∏ i ∈ Finset.range l,
          ((2 / (w i : ℝ)) ^ s * Real.Gamma (w i / 2 + s) / Real.Gamma (w i / 2)) := by
  rw [← integral_prod_rpow_layerFactorLaw w s l hw hs, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_nonneg_layerFactorLaw w] with r hr
  rw [layerVariance_eq_prod _ _ l hp, Real.mul_rpow (by positivity)
    (Finset.prod_nonneg fun i _ => hr i), Real.finsetProd_rpow _ _ fun i _ => hr i]

end LayerVariance

section MeanSquare

variable {κ : Type*} [Fintype κ]

/-- The mean square of independent standard Gaussian variables is integrated by the law
`χ²_n / n`. -/
theorem integral_meanSq_pi_gaussianReal {F : ℝ → ℝ} (hF : Measurable F) :
    ∫ g, F ((∑ j, g j ^ 2) / Fintype.card κ) ∂Measure.pi (fun _ : κ => gaussianReal 0 1) =
      ∫ y, F (y / Fintype.card κ) ∂chiSquaredMeasure (Fintype.card κ) := by
  have h := map_sum_sq_div_card_pi_gaussianReal (ι := κ) 1
  simp only [NNReal.coe_one, one_mul] at h
  rw [← integral_map (φ := fun g : κ → ℝ => (∑ j, g j ^ 2 : ℝ) / Fintype.card κ)
    (Measurable.aemeasurable (by fun_prop)) hF.aestronglyMeasurable, h,
    integral_map (by fun_prop) hF.aestronglyMeasurable]

theorem integrable_meanSq_pow_pi_gaussianReal (k : ℕ) :
    Integrable (fun g : κ → ℝ => ((∑ j, g j ^ 2) / (Fintype.card κ : ℝ)) ^ k)
      (Measure.pi fun _ : κ => gaussianReal 0 1) := by
  have h := map_sum_sq_div_card_pi_gaussianReal (ι := κ) 1
  simp only [NNReal.coe_one, one_mul] at h
  refine (integrable_map_measure (f := fun g : κ → ℝ => (∑ j, g j ^ 2 : ℝ) / Fintype.card κ)
    (g := fun y : ℝ => y ^ k) (by fun_prop) (Measurable.aemeasurable (by fun_prop))).1 ?_
  rw [h]
  exact (integrable_map_measure (by fun_prop) (by fun_prop)).2
    (integrable_div_pow_chiSquaredMeasure (Nat.cast_nonneg _) k)

end MeanSquare

namespace MLPShape

variable {m n : ℕ} (S : MLPShape m n) (p : ℕ → InitHyperparams) (x : Fin m → ℝ)

/-- Every joint moment of odd order of the output vanishes. -/
theorem integral_prod_eval_linear_odd {k : ℕ} (hk : Odd k) (a : Fin k → Fin n) :
    ∫ θ, ∏ r, S.eval id θ x (a r) ∂S.gaussianInit (S.layerwiseHyperparams p) = 0 :=
  S.integral_eval_linear_eq_zero_of_odd p (fun _ : Unit => x) (F := fun z => ∏ r, z () (a r))
    (Continuous.stronglyMeasurable (by fun_prop)) fun z => by
      simp [Finset.prod_neg, hk.neg_one_pow]

section Bias

variable (w : ℕ → ℕ) (hw : ∀ (l : ℕ) (hl : l < S.hiddenWidths.length), S.hiddenWidths[l] = w l)

include hw

/-- Second moments of the output. -/
theorem integral_mul_eval_linear (i j : Fin n) :
    ∫ θ, S.eval id θ x i * S.eval id θ x j
        ∂S.gaussianInit (S.layerwiseHyperparams p) =
      (if i = j then 1 else 0) * ∫ r, layerVariance p ((∑ i, x i ^ 2) / m) r S.hiddenWidths.length
        ∂layerFactorLaw w := by
  have h := S.integral_prod_eval_linear_even p x w hw (k := 1) ![i, j]
  rw [pairingTensor_fin_two] at h
  simpa [Fin.prod_univ_two] using h

/-- Fourth moments of the output. -/
theorem integral_mul_mul_mul_eval_linear (a : Fin 4 → Fin n) :
    ∫ θ, S.eval id θ x (a 0) * S.eval id θ x (a 1) * S.eval id θ x (a 2) *
        S.eval id θ x (a 3) ∂S.gaussianInit (S.layerwiseHyperparams p) =
      pairingTensor (m := 2) a * ∫ r, layerVariance p ((∑ i, x i ^ 2) / m) r
        S.hiddenWidths.length ^ 2 ∂layerFactorLaw w := by
  have h := S.integral_prod_eval_linear_even p x w hw (k := 2) a
  rw [← h]
  exact integral_congr_ae (ae_of_all _ fun θ =>
    (Fin.prod_univ_four fun r => S.eval id θ x (a r)).symm)

/-- **The joint fourth cumulant of the output** is the pairing tensor times the variance of the
random variance `V`. -/
theorem jointCumulant_four_eval_linear (a : Fin 4 → Fin n) :
    Renormalization.jointCumulant (S.gaussianInit (S.layerwiseHyperparams p))
        (fun r θ => S.eval id θ x (a r)) =
      pairingTensor (m := 2) a * Var[fun r => layerVariance p ((∑ i, x i ^ 2) / m) r
        S.hiddenWidths.length; layerFactorLaw w] := by
  have hcenter (i : Fin 4) :
      ∫ θ, S.eval id θ x (a i) ∂S.gaussianInit (S.layerwiseHyperparams p) = 0 := by
    simpa using S.integral_prod_eval_linear_odd p x odd_one fun _ => a i
  rw [Renormalization.jointCumulant_four_of_centered _ hcenter,
    S.integral_mul_mul_mul_eval_linear p x w hw a,
    variance_eq_sub (memLp_two_layerVariance w p _ _)]
  simp only [S.integral_mul_eval_linear p x w hw, Pi.pow_apply]
  rw [pairingTensor_fin_four]
  ring

/-- **The squares of two different output coordinates are correlated**, and their covariance is the
variance of the random variance `V`. -/
theorem covariance_sq_eval_linear {j k : Fin n} (hjk : j ≠ k) :
    cov[fun θ => S.eval id θ x j ^ 2, fun θ => S.eval id θ x k ^ 2;
        S.gaussianInit (S.layerwiseHyperparams p)] =
      Var[fun r => layerVariance p ((∑ i, x i ^ 2) / m) r S.hiddenWidths.length;
        layerFactorLaw w] := by
  have hmeas (i : Fin n) : Measurable fun θ => S.eval id θ x i :=
    (measurable_pi_apply i).comp
      ((S.measurable_eval measurable_id).comp (measurable_id.prodMk measurable_const))
  have hsq (i : Fin n) : MemLp (fun θ => S.eval id θ x i ^ 2) 2
      (S.gaussianInit (S.layerwiseHyperparams p)) := by
    refine (memLp_two_iff_integrable_sq ((hmeas i).pow_const 2).aestronglyMeasurable).2 ?_
    refine (S.integrable_prod_eval_linear p x fun _ : Fin 4 => i).congr (ae_of_all _ fun θ => ?_)
    simp [← pow_mul]
  have h4 := S.integral_mul_mul_mul_eval_linear p x w hw ![j, j, k, k]
  have h2 (i : Fin n) := S.integral_mul_eval_linear p x w hw i i
  simp only [pairingTensor_fin_four, Matrix.cons_val, hjk] at h4
  rw [covariance_eq_sub (hsq j) (hsq k), variance_eq_sub (memLp_two_layerVariance w p _ _)]
  simp only [ite_true, ite_false, mul_one, mul_zero, add_zero, one_mul,
    Pi.mul_apply, Pi.pow_apply, sq, mul_assoc] at h4 h2 ⊢
  rw [h4, h2, h2]

/-- A function of the mean square of the output is integrated by the variance `V` and an
independent variable with law `χ²_n / n`. -/
theorem integral_meanSq_eval_linear {F : ℝ → ℝ} (hF : Measurable F) :
    ∫ θ, F ((∑ j, S.eval id θ x j ^ 2) / (n : ℝ))
        ∂S.gaussianInit (S.layerwiseHyperparams p) =
      ∫ z, F (layerVariance p ((∑ i, x i ^ 2) / m) z.1 S.hiddenWidths.length *
          ((∑ j, z.2 j ^ 2) / (n : ℝ)))
        ∂(layerFactorLaw w).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
  have heval : Measurable fun θ => S.eval id θ x :=
    (S.measurable_eval measurable_id).comp (measurable_id.prodMk measurable_const)
  have hm : Measurable fun z : Fin n → ℝ => F ((∑ j, z j ^ 2) / (n : ℝ)) := hF.comp (by fun_prop)
  rw [← integral_map (f := fun z : Fin n → ℝ => F ((∑ j, z j ^ 2) / (n : ℝ))) heval.aemeasurable
    hm.aestronglyMeasurable, S.map_eval_linear_gaussianInit p x w hw,
    integral_map (by fun_prop) hm.aestronglyMeasurable]
  refine integral_congr_ae ?_
  have h := Measure.quasiMeasurePreserving_fst (μ := layerFactorLaw w)
    (ν := Measure.pi fun _ : Fin n => gaussianReal 0 1)
  filter_upwards [h.ae (ae_nonneg_layerVariance w p (q := (∑ i, x i ^ 2) / m) (by positivity)
    S.hiddenWidths.length)] with z hz
  simp only [mul_pow, Real.sq_sqrt hz, ← Finset.mul_sum, mul_div_assoc]

/-- **The moments of the mean square of the output.** -/
theorem integral_meanSq_eval_linear_pow (hn : 0 < n) (k : ℕ) :
    ∫ θ, ((∑ j, S.eval id θ x j ^ 2) / (n : ℝ)) ^ k
        ∂S.gaussianInit (S.layerwiseHyperparams p) =
      (∫ r, layerVariance p ((∑ i, x i ^ 2) / m) r S.hiddenWidths.length ^ k ∂layerFactorLaw w) *
        widthMomentFactor k n := by
  rw [S.integral_meanSq_eval_linear p x w hw (F := fun y => y ^ k) (by fun_prop)]
  simp only [mul_pow]
  refine (integral_prod_mul (fun r => layerVariance p ((∑ i, x i ^ 2) / m) r
    S.hiddenWidths.length ^ k) fun g : Fin n → ℝ => ((∑ j, g j ^ 2) / (n : ℝ)) ^ k).trans ?_
  have h := integral_meanSq_pi_gaussianReal (κ := Fin n) (F := fun y => y ^ k) (by fun_prop)
  simp only [Fintype.card_fin] at h
  rw [h, integral_div_pow_chiSquaredMeasure (Nat.cast_pos.2 hn), widthMomentFactor_def]

/-- Real moments of the mean square of the output, for every order `s > -n / 2`. -/
theorem integral_meanSq_eval_linear_rpow (hn : 0 < n) {s : ℝ} (hs : -((n : ℝ) / 2) < s) :
    ∫ θ, ((∑ j, S.eval id θ x j ^ 2) / (n : ℝ)) ^ s
        ∂S.gaussianInit (S.layerwiseHyperparams p) =
      (∫ r, layerVariance p ((∑ i, x i ^ 2) / m) r S.hiddenWidths.length ^ s ∂layerFactorLaw w) *
        ((2 / (n : ℝ)) ^ s * Real.Gamma (n / 2 + s) / Real.Gamma (n / 2)) := by
  rw [S.integral_meanSq_eval_linear p x w hw (F := fun y => y ^ s) (by fun_prop)]
  have h1 := integral_prod_mul (μ := layerFactorLaw w)
    (ν := Measure.pi fun _ : Fin n => gaussianReal 0 1) (fun r => layerVariance p
      ((∑ i, x i ^ 2) / m) r S.hiddenWidths.length ^ s) fun g : Fin n → ℝ =>
        ((∑ j, g j ^ 2) / (n : ℝ)) ^ s
  have h2 := integral_meanSq_pi_gaussianReal (κ := Fin n) (F := fun y => y ^ s) (by fun_prop)
  simp only [Fintype.card_fin] at h2
  rw [← integral_div_rpow_chiSquaredMeasure (Nat.cast_pos.2 hn) hs, ← h2, ← h1]
  refine integral_congr_ae ?_
  have h := Measure.quasiMeasurePreserving_fst (μ := layerFactorLaw w)
    (ν := Measure.pi fun _ : Fin n => gaussianReal 0 1)
  filter_upwards [h.ae (ae_nonneg_layerVariance w p (q := (∑ i, x i ^ 2) / m) (by positivity)
    S.hiddenWidths.length)] with z hz
  exact Real.mul_rpow hz (by positivity)

omit hw in
/-- All moments of the mean square of the output are finite. -/
theorem integrable_meanSq_eval_linear_pow (k : ℕ) :
    Integrable (fun θ => ((∑ j, S.eval id θ x j ^ 2) / (n : ℝ)) ^ k)
      (S.gaussianInit (S.layerwiseHyperparams p)) := by
  have hmap := S.map_eval_linear_gaussianInit p x (fun l => S.hiddenWidths.getD l 0)
    fun l hl => (List.getD_eq_getElem _ _ hl).symm
  have heval : Measurable fun θ => S.eval id θ x :=
    (S.measurable_eval measurable_id).comp (measurable_id.prodMk measurable_const)
  refine (integrable_map_measure (g := fun z : Fin n → ℝ => ((∑ j, z j ^ 2) / (n : ℝ)) ^ k)
    (Continuous.aestronglyMeasurable (by fun_prop)) heval.aemeasurable).1 ?_
  rw [hmap, integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop)) (by fun_prop)]
  have h1 := integrable_meanSq_pow_pi_gaussianReal (κ := Fin n) k
  simp only [Fintype.card_fin] at h1
  refine ((integrable_layerVariance_pow (fun l => S.hiddenWidths.getD l 0) p
    ((∑ i, x i ^ 2) / m) S.hiddenWidths.length k).mul_prod h1).congr ?_
  have h := Measure.quasiMeasurePreserving_fst
    (μ := layerFactorLaw fun l => S.hiddenWidths.getD l 0)
    (ν := Measure.pi fun _ : Fin n => gaussianReal 0 1)
  filter_upwards [h.ae (ae_nonneg_layerVariance (fun l => S.hiddenWidths.getD l 0) p
    (q := (∑ i, x i ^ 2) / m) (by positivity) S.hiddenWidths.length)] with z hz
  simp only [Function.comp_apply, mul_pow, Real.sq_sqrt hz, ← Finset.mul_sum, mul_div_assoc]

end Bias

section NoBias

variable (hp : ∀ l < S.depth, (p l).biasVariance = 0) (hS : ∀ n ∈ S.hiddenWidths, 0 < n)

include hp hS

/-- The variance of the random variance `V` of the output layer in terms of the hidden widths. -/
theorem variance_layerVariance_hiddenWidths (q : ℝ) :
    Var[fun r => layerVariance p q r S.hiddenWidths.length;
        layerFactorLaw fun l => S.hiddenWidths.getD l 0] =
      ((S.hiddenWidths.map fun n : ℕ => 1 + 2 / (n : ℝ)).prod - 1) *
        ((∏ l ∈ Finset.range S.depth, ((p l).weightVariance : ℝ)) * q) ^ 2 := by
  have hd := S.depth_eq_length_hiddenWidths_add_one
  rw [variance_layerVariance _ _ _ _ (fun i hi => hp i (by omega)) fun i hi => by
    rw [List.getD_eq_getElem _ _ hi]
    exact hS _ (List.getElem_mem hi), prod_range_hiddenWidths S fun n => 1 + 2 / (n : ℝ), hd]

/-- **The joint fourth cumulant of the output without biases.** -/
theorem jointCumulant_four_eval_linear_of_biasVariance_eq_zero (a : Fin 4 → Fin n) :
    Renormalization.jointCumulant (S.gaussianInit (S.layerwiseHyperparams p))
        (fun r θ => S.eval id θ x (a r)) =
      pairingTensor (m := 2) a * (((S.hiddenWidths.map fun n : ℕ => 1 + 2 / (n : ℝ)).prod - 1) *
        ((∏ l ∈ Finset.range S.depth, ((p l).weightVariance : ℝ)) *
          ((∑ i, x i ^ 2) / m)) ^ 2) := by
  rw [S.jointCumulant_four_eval_linear p x _ fun l hl => (List.getD_eq_getElem _ _ hl).symm,
    S.variance_layerVariance_hiddenWidths p hp hS]

/-- The covariance of the squares of two different output coordinates without biases. -/
theorem covariance_sq_eval_linear_of_biasVariance_eq_zero {j k : Fin n} (hjk : j ≠ k) :
    cov[fun θ => S.eval id θ x j ^ 2, fun θ => S.eval id θ x k ^ 2;
        S.gaussianInit (S.layerwiseHyperparams p)] =
      ((S.hiddenWidths.map fun n : ℕ => 1 + 2 / (n : ℝ)).prod - 1) *
        ((∏ l ∈ Finset.range S.depth, ((p l).weightVariance : ℝ)) * ((∑ i, x i ^ 2) / m)) ^ 2 := by
  rw [S.covariance_sq_eval_linear p x _ (fun l hl => (List.getD_eq_getElem _ _ hl).symm) hjk,
    S.variance_layerVariance_hiddenWidths p hp hS]

/-- The moments of the mean square of the output without biases. -/
theorem integral_meanSq_eval_linear_pow_of_biasVariance_eq_zero (hn : 0 < n) (k : ℕ) :
    ∫ θ, ((∑ j, S.eval id θ x j ^ 2) / (n : ℝ)) ^ k
        ∂S.gaussianInit (S.layerwiseHyperparams p) =
      ((∏ l ∈ Finset.range S.depth, ((p l).weightVariance : ℝ)) * ((∑ i, x i ^ 2) / m)) ^ k *
        (S.hiddenWidths.map (widthMomentFactor k)).prod * widthMomentFactor k n := by
  have hd := S.depth_eq_length_hiddenWidths_add_one
  rw [S.integral_meanSq_eval_linear_pow p x _ (fun l hl => (List.getD_eq_getElem _ _ hl).symm) hn,
    integral_layerVariance_pow _ _ _ _ _ (fun i hi => hp i (by omega)) fun i hi => by
      rw [List.getD_eq_getElem _ _ hi]
      exact hS _ (List.getElem_mem hi), prod_range_hiddenWidths S (widthMomentFactor k), hd]

/-- **The variance of the mean square of the output without biases.** The output width gives one
more factor than the hidden widths. -/
theorem variance_meanSq_eval_linear (hn : 0 < n) :
    Var[fun θ => (∑ j, S.eval id θ x j ^ 2) / (n : ℝ);
        S.gaussianInit (S.layerwiseHyperparams p)] =
      ((S.hiddenWidths.map fun n : ℕ => 1 + 2 / (n : ℝ)).prod * (1 + 2 / (n : ℝ)) - 1) *
        ((∏ l ∈ Finset.range S.depth, ((p l).weightVariance : ℝ)) * ((∑ i, x i ^ 2) / m)) ^ 2 := by
  have h1 := S.integral_meanSq_eval_linear_pow_of_biasVariance_eq_zero p x hp hS hn 1
  have h2 := S.integral_meanSq_eval_linear_pow_of_biasVariance_eq_zero p x hp hS hn 2
  have hw1 : (S.hiddenWidths.map (widthMomentFactor 1)).prod = 1 := by
    simp [funext widthMomentFactor_one]
  simp only [pow_one, hw1, widthMomentFactor_one, mul_one] at h1
  have heval : Measurable fun θ => S.eval id θ x :=
    (S.measurable_eval measurable_id).comp (measurable_id.prodMk measurable_const)
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq (Measurable.aestronglyMeasurable
    (by fun_prop))).2 (S.integrable_meanSq_eval_linear_pow p x 2)), h1]
  simp only [Pi.pow_apply, h2, funext widthMomentFactor_two]
  ring

end NoBias

end MLPShape

end NeuralNetwork

end

end
