/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

import LeanMachineLearning.Optimization.Renormalization.DeepLinear.GaussianLayer
public import TauCeti.Probability.Distributions.Wishart.Moments
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.NormalizedGram
public import LeanMachineLearning.Optimization.Renormalization.Initialization

/-!
# The kernel after one Gaussian linear layer

For a bias-free Gaussian layer of width `n` and weight variance `Cw / fan-in`, the normalized Gram
matrix `K` of the outputs over any batch is a Wishart matrix divided by the width, so
`E K = Cw G` and `E[K_ab K_cd] = Cw² (G_ab G_cd + (G_ac G_bd + G_ad G_bc) / n)` with `G` the input
Gram matrix. Weighted concatenated features have the weighted sum of the Gram matrices, which
covers convolutional and skip layers.

J. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural networks*
(2024), Eqs. (D.91), (D.94), (D.100) and App. D.5.

## Main results

* `NeuralNetwork.DeepLinear.integral_normalizedGram_layer`
* `NeuralNetwork.DeepLinear.normalizedGram_sqrt_mul_sigma`
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace NeuralNetwork.DeepLinear

/-- The Gram matrix of the outputs of a Gaussian layer on a finite batch, times the width, is a
Wishart matrix. -/
private lemma map_wishartGram_layer {ι : Type*} [Fintype ι] {n p : ℕ} (Cw : ℝ≥0)
    (D : Fin p → ι → ℝ) :
    ((layerGaussianInit (⟨0, Cw⟩) ι (Fin n)).map
          (fun q e => (DenseLayer.ofParams q).preactivation (D e))).map
        (fun y => TauCeti.Probability.wishartGram fun j => WithLp.toLp 2 fun e => y e j) =
      TauCeti.Probability.wishartGramMeasure n
        (fun e f => (Cw : ℝ) * Matrix.normalizedGram D e f) := by
  have hpre : Measurable fun (q : LayerParams ι (Fin n)) e =>
      (DenseLayer.ofParams q).preactivation (D e) :=
    Measurable.of_eval fun _ =>
      DenseLayer.measurable_preactivation.comp (measurable_id.prodMk measurable_const)
  have hcol : Measurable fun (y : Fin p → Fin n → ℝ) (j : Fin n) =>
      WithLp.toLp 2 fun e => y e j :=
    Measurable.of_eval fun j => (WithLp.measurable_toLp 2 (Fin p → ℝ)).comp
      (Measurable.of_eval fun e => (measurable_pi_apply j).comp (measurable_pi_apply e))
  have hg : Measurable (TauCeti.Probability.wishartGram (ι := Fin n) (p := p)) :=
    TauCeti.Probability.measurable_wishartGram
  have hS : (fun e f => (0 : ℝ) + Cw * Matrix.normalizedGram D e f) =
      fun e f => (Cw : ℝ) * Matrix.normalizedGram D e f := by simp
  have h := map_preactivation_batch_layerGaussianInit (κ := Fin n) ⟨0, Cw⟩ D
  simp only [NNReal.coe_zero, hS] at h
  refine Eq.trans ?_ (TauCeti.Probability.wishartGramMeasure_eq_map_pi n _).symm
  rw [← h]
  exact (Measure.map_map (hg.comp hcol) hpre).trans (Measure.map_map hg (hcol.comp hpre)).symm

/-- Moments of the kernel of one layer as moments of a Wishart matrix. -/
private lemma integral_layer_eq_integral_wishart {ι : Type*} [Fintype ι] {n p : ℕ} (Cw : ℝ≥0)
    (D : Fin p → ι → ℝ) {F : (Fin p → Fin p → ℝ) → ℝ} (hF : Continuous F) :
    ∫ y : Fin p → Fin n → ℝ, F (Matrix.normalizedGram y)
        ∂(layerGaussianInit (⟨0, Cw⟩) ι (Fin n)).map
          (fun q e => (DenseLayer.ofParams q).preactivation (D e)) =
      ∫ W, F (fun e f => (n : ℝ)⁻¹ * (W : Matrix (Fin p) (Fin p) ℝ) e f)
        ∂TauCeti.Probability.wishartGramMeasure n
          (fun e f => (Cw : ℝ) * Matrix.normalizedGram D e f) := by
  have hm : Measurable fun (y : Fin p → Fin n → ℝ) =>
      TauCeti.Probability.wishartGram fun j => WithLp.toLp 2 fun e => y e j :=
    TauCeti.Probability.measurable_wishartGram.comp <| Measurable.of_eval fun j =>
      (WithLp.measurable_toLp 2 (Fin p → ℝ)).comp
        (Measurable.of_eval fun e => (measurable_pi_apply j).comp (measurable_pi_apply e))
  have hF' : Continuous fun W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) =>
      F (fun e f => (n : ℝ)⁻¹ * (W : Matrix (Fin p) (Fin p) ℝ) e f) :=
    hF.comp <| continuous_pi fun e => continuous_pi fun f =>
      (continuous_subtypeVal.matrix_elem e f).const_mul _
  rw [← map_wishartGram_layer Cw D, integral_map hm.aemeasurable hF'.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun y => congrArg F ?_)
  ext e f
  simp only [Matrix.normalizedGram_def,
    TauCeti.Probability.coe_wishartGram,
    Matrix.sum_apply, Matrix.vecMulVec_apply, Fintype.card_fin]
  exact div_eq_inv_mul _ _

private lemma integral_layer_of_fin {ι : Type*} [Fintype ι] {n p : ℕ} (Cw : ℝ≥0)
    (D : Fin p → ι → ℝ) (hn : 0 < n) (a b c d : Fin p) :
    let G := fun e f => Matrix.normalizedGram D e f
    let μ := (layerGaussianInit (⟨0, Cw⟩) ι (Fin n)).map
      (fun q e => (DenseLayer.ofParams q).preactivation (D e))
    ∫ y : Fin p → Fin n → ℝ, Matrix.normalizedGram y a b ∂μ = (Cw : ℝ) * G a b ∧
      ∫ y : Fin p → Fin n → ℝ, Matrix.normalizedGram y a b
          * Matrix.normalizedGram y c d ∂μ =
        (Cw : ℝ) ^ 2 * (G a b * G c d + (G a c * G b d + G a d * G b c) / n) := by
  intro G μ
  set S : Matrix (Fin p) (Fin p) ℝ := fun e f => (Cw : ℝ) * G e f with hSdef
  have hS : S.PosSemidef := (Matrix.normalizedGram_posSemidef D).smul Cw.val_nonneg
  have hX : ∀ e f, MemLp (fun W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) =>
      (W : Matrix (Fin p) (Fin p) ℝ) e f) 2 (TauCeti.Probability.wishartGramMeasure n S) :=
    fun e f => TauCeti.Probability.memLp_coe_apply_wishartGramMeasure S n e f 2
  have hmean := TauCeti.Probability.integral_coe_apply_wishartGramMeasure hS n
  have hcov := TauCeti.Probability.covariance_coe_apply_wishartGramMeasure hS n a b c d
  rw [covariance_eq_sub (hX a b) (hX c d), hmean, hmean, sub_eq_iff_eq_add] at hcov
  simp only [Pi.mul_apply] at hcov
  have : (n : ℝ) ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · rw [integral_layer_eq_integral_wishart Cw D (F := fun K => K a b) (by fun_prop),
      integral_const_mul, hmean, inv_mul_cancel_left₀ this]
  · rw [integral_layer_eq_integral_wishart Cw D (F := fun K => K a b * K c d) (by fun_prop)]
    simp only [mul_mul_mul_comm ((n : ℝ)⁻¹)]
    rw [integral_const_mul, hcov]
    simp only [hSdef]
    field_simp
    ring

/-- **The mean and the second moments of the kernel after one linear layer**, Eqs. (D.91) and
(D.94), over any batch and any input index: the kernel is a Gaussian Gram matrix divided by the
width. -/
theorem integral_normalizedGram_layer {ι A : Type*} [Fintype ι] {n : ℕ} (Cw : ℝ≥0)
    (D : A → ι → ℝ) (hn : 0 < n) (a b c d : A) :
    let G := fun e f => Matrix.normalizedGram D e f
    let μ := (layerGaussianInit (⟨0, Cw⟩) ι (Fin n)).map
      (fun q e => (DenseLayer.ofParams q).preactivation (D e))
    ∫ y : A → Fin n → ℝ, Matrix.normalizedGram y a b ∂μ = (Cw : ℝ) * G a b ∧
      ∫ y : A → Fin n → ℝ, Matrix.normalizedGram y a b
          * Matrix.normalizedGram y c d ∂μ =
        (Cw : ℝ) ^ 2 * (G a b * G c d + (G a c * G b d + G a d * G b c) / n) := by
  intro G μ
  set f : Fin 4 → A := ![a, b, c, d]
  have hpre : ∀ {B : Type _} (D' : B → ι → ℝ), Measurable fun (q : LayerParams ι (Fin n)) e =>
      (DenseLayer.ofParams q).preactivation (D' e) := fun _ =>
    Measurable.of_eval fun _ =>
      DenseLayer.measurable_preactivation.comp (measurable_id.prodMk measurable_const)
  have hf : Measurable fun y : A → Fin n → ℝ => y ∘ f :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hμ : (layerGaussianInit (⟨0, Cw⟩) ι (Fin n)).map
      (fun q e => (DenseLayer.ofParams q).preactivation (D (f e))) = μ.map (fun y => y ∘ f) :=
    (Measure.map_map hf (hpre D)).symm
  have h := integral_layer_of_fin Cw (D ∘ f) hn 0 1 2 3
  simp only [Function.comp_apply, hμ] at h
  rw [integral_map hf.aemeasurable, integral_map hf.aemeasurable] at h
  · exact h
  all_goals
    simp only [Matrix.normalizedGram_def, div_eq_inv_mul _ ((Fintype.card _ : ℕ) : ℝ)]
    fun_prop

/-- **The Gram matrix of weighted, concatenated features** is the weighted sum of their Gram
matrices. A layer fed with the features on the left has the covariance on the right: with
`b c = b ∘ τ c` for patch maps `τ c` this is a convolutional layer, Eq. (D.100), and with the
`b c` the outputs of several earlier layers a layer with skip connections, App. D.5. -/
theorem normalizedGram_sqrt_mul_sigma {A C : Type*} [Fintype C] {ι : C → Type*}
    [∀ c, Fintype (ι c)] [∀ c, Nonempty (ι c)] (b : ∀ c, A → ι c → ℝ) {v : C → ℝ}
    (hv : ∀ c, 0 ≤ v c) (x y : A) :
    Matrix.normalizedGram (fun z (p : Σ c, ι c) =>
        √(Fintype.card (Σ c, ι c) / Fintype.card (ι p.1) * v p.1) * b p.1 z p.2) x y =
      ∑ c, v c * Matrix.normalizedGram (b c) x y := by
  simp only [Matrix.normalizedGram_def]
  rw [Fintype.sum_sigma, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hN : (Fintype.card (Σ c, ι c) : ℝ) ≠ 0 := by
    have : Nonempty (Σ c, ι c) := ⟨⟨c, Classical.arbitrary _⟩⟩
    positivity
  have h : 0 ≤ (Fintype.card (Σ c, ι c) : ℝ) / Fintype.card (ι c) * v c :=
    mul_nonneg (by positivity) (hv c)
  simp only [mul_mul_mul_comm _ (b c x _), Real.mul_self_sqrt h]
  rw [← Finset.mul_sum]
  field_simp

end NeuralNetwork.DeepLinear
