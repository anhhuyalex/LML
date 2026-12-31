/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.Optimization.Renormalization.DeepLinear.HomogeneousScaleMixture
public import TauCeti.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiPosPart

/-!
# The prior of a ReLU network is a binomial mixture of linear priors

At every finite depth and widths, the law of the output of a bias-free Gaussian ReLU network is the
mixture, over independent `Binomial(n_ℓ, 1/2)` numbers `k_ℓ` of active units, of the laws of the
linear networks of widths `k_ℓ` at the same unnormalized output scale. A component with some
`k_ℓ = 0` is the Dirac mass at the origin.

## Main results

* `map_eval_relu_gaussianInit_eq_sum`: the mixture identity between measures.

## References

* J. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural networks*,
  PhD thesis, Harvard University, 2024, (2.16), which states it for densities and proves it by
  induction on the depth through characteristic functions. The proof here uses the scale mixture.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace NeuralNetwork.DeepLinear

local notation "γ[" ι "]" => Measure.pi fun _ : ι => gaussianReal 0 1

/-- The squared norms of all rectified hidden layers, jointly: a mixture over the numbers of active
units. -/
private lemma map_sum_relu_sq_layers {κ : Type*} [Fintype κ] [DecidableEq κ] (n : κ → ℕ) :
    (Measure.pi fun ℓ => γ[Fin (n ℓ)]).map (fun h ℓ => ∑ i, relu (h ℓ i) ^ 2) =
      ∑ k ∈ Fintype.piFinset fun ℓ => Finset.range (n ℓ + 1),
        (∏ ℓ, (2 ^ n ℓ : ℝ≥0∞)⁻¹ * (n ℓ).choose (k ℓ)) •
          (Measure.pi fun ℓ => γ[Fin (k ℓ)]).map fun h ℓ => ∑ i, h ℓ i ^ 2 := by
  have hsymm : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have hrelu : ∀ m : ℕ, Measurable fun g : Fin m → ℝ => ∑ i, relu (g i) ^ 2 := fun m => by
    unfold relu
    fun_prop
  have hsq : ∀ m : ℕ, Measurable fun g : Fin m → ℝ => ∑ i, g i ^ 2 := fun m => by fun_prop
  rw [Measure.pi_map_pi fun ℓ => (hrelu _).aemeasurable]
  have h1 : ∀ m : ℕ, (γ[Fin m]).map (fun g => ∑ i, relu (g i) ^ 2) =
      ∑ k ∈ Finset.range (m + 1), ((2 ^ m : ℝ≥0∞)⁻¹ * m.choose k) •
        (γ[Fin k]).map fun g => ∑ i, g i ^ 2 := fun m =>
    map_sum_posPart_sq_pi (gaussianReal 0 1) hsymm (measure_singleton 0) m
  have hw : ∀ m j : ℕ, (2 ^ m : ℝ≥0∞)⁻¹ * m.choose j =
      (((2 ^ m : ℝ≥0)⁻¹ * m.choose j : ℝ≥0) : ℝ≥0∞) := fun m j => by
    have h2 : (2 ^ m : ℝ≥0) ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [ENNReal.coe_mul, ENNReal.coe_inv h2, ENNReal.coe_pow, ENNReal.coe_natCast,
      ENNReal.coe_ofNat]
  simp_rw [h1, hw, Measure.coe_nnreal_smul]
  rw [Measure.pi_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Measure.pi_smul, ← ENNReal.ofNNReal_finsetProd, Measure.coe_nnreal_smul,
    Measure.pi_map_pi fun ℓ => (hsq _).aemeasurable]

/-- **The prior of a ReLU network is a mixture of linear priors** (thesis (2.16)). With
`n_ℓ` the hidden widths, the number `k_ℓ` of active units of layer `ℓ` is `Binomial(n_ℓ, 1/2)`, and
conditionally the output is that of a linear network of widths `k_ℓ` with unnormalized output
variance `C_W^d ‖x‖² / (dIn ∏ n_ℓ)`. -/
theorem map_eval_relu_gaussianInit_eq_sum {dIn dOut : ℕ} (S : MLPShape dIn dOut) (Cw : ℝ≥0)
    (x : Fin dIn → ℝ) :
    (S.gaussianInit (S.layerwiseHyperparams fun _ => ⟨0, Cw⟩)).map (fun θ => S.eval relu θ x) =
      ∑ k ∈ Fintype.piFinset fun ℓ : Fin S.hiddenWidths.length =>
          Finset.range (S.hiddenWidths.get ℓ + 1),
        (∏ ℓ, (2 ^ S.hiddenWidths.get ℓ : ℝ≥0∞)⁻¹ *
            (S.hiddenWidths.get ℓ).choose (k ℓ)) •
          ((Measure.pi fun ℓ => γ[Fin (k ℓ)]).prod γ[Fin dOut]).map fun p i =>
            √((Cw : ℝ) ^ (S.hiddenWidths.length + 1) * (𝔼 i, x i ^ 2)
              * (∏ ℓ : Fin S.hiddenWidths.length, (S.hiddenWidths.get ℓ : ℝ)⁻¹)
              * ∏ ℓ, ∑ j, p.1 ℓ j ^ 2) * p.2 i := by
  set a := (Cw : ℝ) ^ (S.hiddenWidths.length + 1) * (𝔼 i, x i ^ 2)
    * ∏ ℓ : Fin S.hiddenWidths.length, (S.hiddenWidths.get ℓ : ℝ)⁻¹ with ha
  set Φ : (Fin S.hiddenWidths.length → ℝ) × (Fin dOut → ℝ) → Fin dOut → ℝ :=
    fun q i => √(a * ∏ ℓ, q.1 ℓ) * q.2 i with hΦ
  have hΦm : Measurable Φ := by fun_prop
  set T : (m : Fin S.hiddenWidths.length → ℕ) → (φ : ℝ → ℝ) →
      ((ℓ : Fin S.hiddenWidths.length) → Fin (m ℓ) → ℝ) → Fin S.hiddenWidths.length → ℝ :=
    fun m φ h ℓ => ∑ i, φ (h ℓ i) ^ 2 with hT
  have hTm : ∀ m φ, Measurable φ → Measurable (T m φ) := fun m φ hφ => by
    refine Measurable.of_eval fun ℓ => Finset.measurable_fun_sum _ fun i _ => ?_
    exact (hφ.comp (by fun_prop)).pow_const 2
  have hrelu : Measurable relu := posHomogeneous_relu.measurable
  have hcomp : ∀ (m : Fin S.hiddenWidths.length → ℕ) (φ : ℝ → ℝ), Measurable φ →
      ((Measure.pi fun ℓ => γ[Fin (m ℓ)]).prod γ[Fin dOut]).map
          (fun p => Φ (T m φ p.1, p.2)) =
        (((Measure.pi fun ℓ => γ[Fin (m ℓ)]).map (T m φ)).prod γ[Fin dOut]).map Φ := by
    intro m φ hφ
    have h := Measure.map_prod_map (Measure.pi fun ℓ => γ[Fin (m ℓ)]) γ[Fin dOut]
      (hTm m φ hφ) measurable_id
    rw [Measure.map_id] at h
    rw [h, Measure.map_map hΦm ((hTm m φ hφ).prodMap measurable_id)]
    rfl
  have hL : (fun (p : ((ℓ : Fin S.hiddenWidths.length) → Fin (S.hiddenWidths.get ℓ) → ℝ) ×
        (Fin dOut → ℝ)) i => √((Cw : ℝ) ^ (S.hiddenWidths.length + 1) * (𝔼 i, x i ^ 2)
          * ∏ ℓ, (𝔼 i, relu (p.1 ℓ i) ^ 2)) * p.2 i) =
      fun p => Φ (T (fun ℓ => S.hiddenWidths.get ℓ) relu p.1, p.2) := by
    funext p i
    simp only [hΦ, hT, ha, Fintype.expect_eq_sum_div_card,
      div_eq_inv_mul, Fintype.card_fin, 
      Finset.prod_mul_distrib, mul_assoc]
  have hR : ∀ k : Fin S.hiddenWidths.length → ℕ,
      (fun (p : ((ℓ : Fin S.hiddenWidths.length) → Fin (k ℓ) → ℝ) × (Fin dOut → ℝ)) i =>
        √(a * ∏ ℓ, ∑ j, p.1 ℓ j ^ 2) * p.2 i) = fun p => Φ (T k id p.1, p.2) := fun k => rfl
  rw [map_eval_gaussianInit_eq_map_scaleMixture S Cw posHomogeneous_relu, hL,
    hcomp _ _ hrelu, map_sum_relu_sq_layers, ← Measure.sum_coe_finset, Measure.prod_sum_left,
    Measure.sum_fintype, Measure.map_finset_sum,
    ← Finset.sum_coe_sort (Fintype.piFinset _)]
  swap
  · exact hΦm.aemeasurable
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hR, hcomp _ _ measurable_id, Measure.prod_smul_left, Measure.map_smul]
  · rfl
  · exact hΦm.aemeasurable

end NeuralNetwork.DeepLinear
