/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.Moments
public import TauCeti.Probability.Distributions.Wishart.Moments

/-!
# Exact second moments of the kernels of deep linear networks

For a bias-free deep linear network with Gaussian weights of variance `Cw / fan-in`, the second
moments of the output kernel `K` over any batch of inputs have a closed form at every width:
`E[K_ab K_cd] = Cw^(2L) (α G_ab G_cd + β (G_ac G_bd + G_ad G_bc))` with `α = (s + 2δ) / 3`,
`β = (s - δ) / 3`, `s = ∏ (1 + 2 / n)` and `δ = ∏ (1 - 1 / n)` over the hidden and output widths.

J. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural networks*
(2024), Eqs. (D.91) and (D.94), states the recursion, calls it in principle exactly solvable and
keeps the leading order (D.95). The covariance to order `1 / n` is a case of S. Yaida,
*Non-Gaussian processes and neural networks at finite widths* (2020). The solution is obtained by
splitting the recursion into its two eigendirections.

## Main results

* `NeuralNetwork.DeepLinear.integral_normalizedGram_layer`
* `NeuralNetwork.DeepLinear.normalizedGram_sqrt_mul_sigma`: convolutional and skip layers
* `NeuralNetwork.DeepLinear.integral_normalizedGram_mul_normalizedGram_deepLinearBatchLaw`
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace NeuralNetwork.DeepLinear

/-- The law of a sub-batch is the image of the law of the batch. -/
theorem deepLinearBatchLaw_comp {A A' : Type*} {m n : ℕ} (S : MLPShape m n) (Cw : ℝ≥0)
    (D : A → Fin m → ℝ) (f : A' → A) :
    S.deepLinearBatchLaw Cw (D ∘ f) = (S.deepLinearBatchLaw Cw D).map (fun z => z ∘ f) := by
  exact (Measure.map_map (μ := S.gaussianInit (S.deepLinearHyperparams Cw))
    (g := fun z : A → Fin n → ℝ => z ∘ f) (by fun_prop)
    ((S.paramModel (linear 1) (measurable_linear 1)).measurable_evalBatch D)).symm

private lemma integrable_normalizedGram_mul_normalizedGram {A : Type*} {dIn dOut : ℕ}
    (S : MLPShape dIn dOut) (Cw : ℝ≥0) (D : A → Fin dIn → ℝ) (a b c d : A) (hIn : 0 < dIn)
    (hWidths : ∀ n ∈ S.hiddenWidths, 0 < n) :
    Integrable (fun z => NeuralNetwork.normalizedGram z a b * NeuralNetwork.normalizedGram z c d)
      (S.deepLinearBatchLaw Cw D) := by
  have h4 : ∀ (e : A) (i : Fin dOut),
      MemLp (fun z : A → Fin dOut → ℝ => z e i) 4 (S.deepLinearBatchLaw Cw D) := fun e i => by
    have h : MemLp (fun w : Fin dOut → ℝ => w i) 4 (S.deepLinearOutputLaw Cw (D e)) := by
      refine (integrable_norm_rpow_iff (measurable_pi_apply i).aestronglyMeasurable
        (by norm_num) (by norm_num)).1 ?_
      refine (integrable_monomial_outputLaw S Cw (D e) 2 (fun _ => i) hIn hWidths).congr
        (.of_forall fun w => ?_)
      norm_num [Finset.prod_const, Real.norm_eq_abs, Even.pow_abs (show Even 4 by decide)]
    rw [← deepLinearBatchLaw_map_coord S Cw D e] at h
    exact h.comp_of_map (measurable_pi_apply e).aemeasurable
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [show (4 : ENNReal) = 2 * 2 by norm_num, ENNReal.mul_inv (by norm_num) (by norm_num),
      ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
  have h2 : ∀ e f : A, MemLp (fun z : A → Fin dOut → ℝ => NeuralNetwork.normalizedGram z e f) 2
      (S.deepLinearBatchLaw Cw D) := fun e f => by
    simp only [NeuralNetwork.normalizedGram_def]
    exact (memLp_finsetSum _ fun i _ => (h4 e i).fun_mul (h4 f i)).const_mul _
  exact (h2 a b).integrable_mul (h2 c d)

/-- The Gram matrix of the outputs of a Gaussian layer on a finite batch, times the width, is a
Wishart matrix. -/
private lemma map_wishartGram_layer {ι : Type*} [Fintype ι] {n p : ℕ} (Cw : ℝ≥0)
    (D : Fin p → ι → ℝ) :
    ((layerGaussianInit (hyperparams Cw) ι (Fin n)).map
          (fun q e => (DenseLayer.ofParams q).preactivation (D e))).map
        (fun y => TauCeti.Probability.wishartGram fun j => WithLp.toLp 2 fun e => y e j) =
      TauCeti.Probability.wishartGramMeasure n
        (fun e f => (Cw : ℝ) * NeuralNetwork.normalizedGram D e f) := by
  have hpre : Measurable fun (q : LayerParams ι (Fin n)) e =>
      (DenseLayer.ofParams q).preactivation (D e) :=
    Measurable.of_eval fun _ =>
      DenseLayer.measurable_preactivation.comp (measurable_id.prodMk measurable_const)
  have hbatch : Measurable fun (q : LayerParams ι (Fin n)) j =>
      batchToEuclidean (batchPreactivation q D) j :=
    Measurable.of_eval fun j => (WithLp.measurable_toLp 2 (Fin p → ℝ)).comp
      (Measurable.of_eval fun e => (measurable_pi_apply j).comp ((measurable_pi_apply e).comp hpre))
  have hcol : Measurable fun (y : Fin p → Fin n → ℝ) (j : Fin n) =>
      WithLp.toLp 2 fun e => y e j :=
    Measurable.of_eval fun j => (WithLp.measurable_toLp 2 (Fin p → ℝ)).comp
      (Measurable.of_eval fun e => (measurable_pi_apply j).comp (measurable_pi_apply e))
  have hg : Measurable (TauCeti.Probability.wishartGram (ι := Fin n) (p := p)) :=
    TauCeti.Probability.measurable_wishartGram
  refine Eq.trans ?_ (TauCeti.Probability.wishartGramMeasure_eq_map_pi n _).symm
  rw [← DeepLinear.map_batchPreactivation (κ := Fin n) Cw D, Measure.map_map hg hbatch]
  exact Measure.map_map (hg.comp hcol) hpre

/-- Moments of the kernel of one layer as moments of a Wishart matrix. -/
private lemma integral_layer_eq_integral_wishart {ι : Type*} [Fintype ι] {n p : ℕ} (Cw : ℝ≥0)
    (D : Fin p → ι → ℝ) {F : (Fin p → Fin p → ℝ) → ℝ} (hF : Continuous F) :
    ∫ y : Fin p → Fin n → ℝ, F (NeuralNetwork.normalizedGram y)
        ∂(layerGaussianInit (hyperparams Cw) ι (Fin n)).map
          (fun q e => (DenseLayer.ofParams q).preactivation (D e)) =
      ∫ W, F (fun e f => (n : ℝ)⁻¹ * (W : Matrix (Fin p) (Fin p) ℝ) e f)
        ∂TauCeti.Probability.wishartGramMeasure n
          (fun e f => (Cw : ℝ) * NeuralNetwork.normalizedGram D e f) := by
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
  simp only [NeuralNetwork.normalizedGram_def, TauCeti.Probability.coe_wishartGram,
    Matrix.sum_apply, Matrix.vecMulVec_apply, Fintype.card_fin]

private lemma integral_layer_of_fin {ι : Type*} [Fintype ι] {n p : ℕ} (Cw : ℝ≥0)
    (D : Fin p → ι → ℝ) (hn : 0 < n) (a b c d : Fin p) :
    let G := fun e f => NeuralNetwork.normalizedGram D e f
    let μ := (layerGaussianInit (hyperparams Cw) ι (Fin n)).map
      (fun q e => (DenseLayer.ofParams q).preactivation (D e))
    ∫ y : Fin p → Fin n → ℝ, NeuralNetwork.normalizedGram y a b ∂μ = (Cw : ℝ) * G a b ∧
      ∫ y : Fin p → Fin n → ℝ, NeuralNetwork.normalizedGram y a b
          * NeuralNetwork.normalizedGram y c d ∂μ =
        (Cw : ℝ) ^ 2 * (G a b * G c d + (G a c * G b d + G a d * G b c) / n) := by
  intro G μ
  set S : Matrix (Fin p) (Fin p) ℝ := fun e f => (Cw : ℝ) * G e f with hSdef
  have hS : S.PosSemidef := (NeuralNetwork.normalizedGram_posSemidef D).smul Cw.val_nonneg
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
    let G := fun e f => NeuralNetwork.normalizedGram D e f
    let μ := (layerGaussianInit (hyperparams Cw) ι (Fin n)).map
      (fun q e => (DenseLayer.ofParams q).preactivation (D e))
    ∫ y : A → Fin n → ℝ, NeuralNetwork.normalizedGram y a b ∂μ = (Cw : ℝ) * G a b ∧
      ∫ y : A → Fin n → ℝ, NeuralNetwork.normalizedGram y a b
          * NeuralNetwork.normalizedGram y c d ∂μ =
        (Cw : ℝ) ^ 2 * (G a b * G c d + (G a c * G b d + G a d * G b c) / n) := by
  intro G μ
  set f : Fin 4 → A := ![a, b, c, d]
  have hpre : ∀ {B : Type _} (D' : B → ι → ℝ), Measurable fun (q : LayerParams ι (Fin n)) e =>
      (DenseLayer.ofParams q).preactivation (D' e) := fun _ =>
    Measurable.of_eval fun _ =>
      DenseLayer.measurable_preactivation.comp (measurable_id.prodMk measurable_const)
  have hf : Measurable fun y : A → Fin n → ℝ => y ∘ f :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hμ : (layerGaussianInit (hyperparams Cw) ι (Fin n)).map
      (fun q e => (DenseLayer.ofParams q).preactivation (D (f e))) = μ.map (fun y => y ∘ f) :=
    (Measure.map_map hf (hpre D)).symm
  have h := integral_layer_of_fin Cw (D ∘ f) hn 0 1 2 3
  simp only [Function.comp_apply, hμ] at h
  rw [integral_map hf.aemeasurable, integral_map hf.aemeasurable] at h
  · exact h
  all_goals
    simp only [NeuralNetwork.normalizedGram_def]
    fun_prop

/-- **The Gram matrix of weighted, concatenated features** is the weighted sum of their Gram
matrices. A layer fed with the features on the left has the covariance on the right: with
`b c = b ∘ τ c` for patch maps `τ c` this is a convolutional layer, Eq. (D.100), and with the
`b c` the outputs of several earlier layers a layer with skip connections, App. D.5. -/
theorem normalizedGram_sqrt_mul_sigma {A C : Type*} [Fintype C] {ι : C → Type*}
    [∀ c, Fintype (ι c)] [∀ c, Nonempty (ι c)] (b : ∀ c, A → ι c → ℝ) {v : C → ℝ}
    (hv : ∀ c, 0 ≤ v c) (x y : A) :
    NeuralNetwork.normalizedGram (fun z (p : Σ c, ι c) =>
        √(Fintype.card (Σ c, ι c) / Fintype.card (ι p.1) * v p.1) * b p.1 z p.2) x y =
      ∑ c, v c * NeuralNetwork.normalizedGram (b c) x y := by
  simp only [NeuralNetwork.normalizedGram_def]
  rw [Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hN : (Fintype.card (Σ c, ι c) : ℝ) ≠ 0 := by
    have : Nonempty (Σ c, ι c) := ⟨⟨c, Classical.arbitrary _⟩⟩
    positivity
  have h : 0 ≤ (Fintype.card (Σ c, ι c) : ℝ) / Fintype.card (ι c) * v c :=
    mul_nonneg (by positivity) (hv c)
  simp only [mul_mul_mul_comm _ (b c x _), Real.mul_self_sqrt h]
  rw [← Finset.mul_sum]
  field_simp

private lemma deepLinearBatchLaw_output {A : Type*} {dIn dOut : ℕ} (Cw : ℝ≥0)
    (D : A → Fin dIn → ℝ) :
    (MLPShape.output : MLPShape dIn dOut).deepLinearBatchLaw Cw D =
      (layerGaussianInit (hyperparams Cw) (Fin dIn) (Fin dOut)).map
        (fun q e => (DenseLayer.ofParams q).preactivation (D e)) := by
  rfl

private lemma integral_normalizedGram_mul_normalizedGram_of_fin {dIn dOut p : ℕ}
    (S : MLPShape dIn dOut) (Cw : ℝ≥0) (D : Fin p → Fin dIn → ℝ) (a b c d : Fin p) (hIn : 0 < dIn)
    (hOut : 0 < dOut) (hWidths : ∀ n ∈ S.hiddenWidths, 0 < n) :
    let G := fun e f => NeuralNetwork.normalizedGram D e f
    let s := ((S.hiddenWidths ++ [dOut]).map fun n : ℕ => 1 + 2 / (n : ℝ)).prod
    let δ := ((S.hiddenWidths ++ [dOut]).map fun n : ℕ => 1 - 1 / (n : ℝ)).prod
    ∫ z, NeuralNetwork.normalizedGram z a b * NeuralNetwork.normalizedGram z c d
        ∂S.deepLinearBatchLaw Cw D =
      (Cw : ℝ) ^ (2 * S.depth) * ((s + 2 * δ) / 3 * (G a b * G c d)
        + (s - δ) / 3 * (G a c * G b d + G a d * G b c)) := by
  induction S generalizing a b c d with
  | output =>
    intro G s δ
    have h0 : ∀ m n : ℕ, (MLPShape.output : MLPShape m n).hiddenWidths = [] := fun m n => by
      simp [MLPShape.hiddenWidths, MLPShape.widths]
    rw [deepLinearBatchLaw_output, (integral_normalizedGram_layer Cw D hOut a b c d).2]
    simp only [s, δ, G, h0, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, MLPShape.depth]
    ring
  | @hidden dIn dOut k tail ih =>
    intro G s δ
    rw [hidden_hiddenWidths_cons tail] at hWidths
    have hk : 0 < k := hWidths k List.mem_cons_self
    have htail : ∀ n ∈ tail.hiddenWidths, 0 < n := fun n hn => hWidths n (List.mem_cons_of_mem k hn)
    rw [integral_deepLinearBatchLaw_hidden tail Cw D
      (integrable_normalizedGram_mul_normalizedGram (MLPShape.hidden tail) Cw D a b c d hIn
        (by rwa [hidden_hiddenWidths_cons tail]))]
    simp only [ih _ _ _ _ _ hk hOut htail]
    have hint : ∀ e f g h : Fin p, Integrable (fun y : Fin p → Fin k → ℝ =>
        NeuralNetwork.normalizedGram y e f * NeuralNetwork.normalizedGram y g h)
        ((layerGaussianInit (hyperparams Cw) (Fin dIn) (Fin k)).map
          (fun q e => (DenseLayer.ofParams q).preactivation (D e))) := fun e f g h =>
      integrable_normalizedGram_mul_normalizedGram (MLPShape.output : MLPShape dIn k) Cw D e f g h
        hIn (by simp [MLPShape.hiddenWidths, MLPShape.widths])
    rw [integral_const_mul, integral_add ((hint _ _ _ _).const_mul _)
      (((hint _ _ _ _).fun_add (hint _ _ _ _)).const_mul _), integral_const_mul,
      integral_const_mul, integral_add (hint _ _ _ _) (hint _ _ _ _)]
    simp only [fun a b c d => (integral_normalizedGram_layer Cw D hk a b c d).2,
      (NeuralNetwork.normalizedGram_symm D).apply b c,
      (NeuralNetwork.normalizedGram_symm D).apply c d,
      (NeuralNetwork.normalizedGram_symm D).apply b d]
    simp only [s, δ, G, hidden_hiddenWidths_cons tail, List.cons_append, List.map_cons,
      List.prod_cons, MLPShape.depth]
    ring

/-- **The second moments of the kernels of a deep linear network at any width**, the exact solution
of Eqs. (D.91) and (D.94). The kernel is that of the output layer, so hidden layer kernels are
those of the truncated networks. -/
theorem integral_normalizedGram_mul_normalizedGram_deepLinearBatchLaw {A : Type*} {dIn dOut : ℕ}
    (S : MLPShape dIn dOut) (Cw : ℝ≥0) (D : A → Fin dIn → ℝ) (a b c d : A) (hIn : 0 < dIn)
    (hOut : 0 < dOut) (hWidths : ∀ n ∈ S.hiddenWidths, 0 < n) :
    let G := fun e f => NeuralNetwork.normalizedGram D e f
    let s := ((S.hiddenWidths ++ [dOut]).map fun n : ℕ => 1 + 2 / (n : ℝ)).prod
    let δ := ((S.hiddenWidths ++ [dOut]).map fun n : ℕ => 1 - 1 / (n : ℝ)).prod
    ∫ z, NeuralNetwork.normalizedGram z a b * NeuralNetwork.normalizedGram z c d
        ∂S.deepLinearBatchLaw Cw D =
      (Cw : ℝ) ^ (2 * S.depth) * ((s + 2 * δ) / 3 * (G a b * G c d)
        + (s - δ) / 3 * (G a c * G b d + G a d * G b c)) := by
  have h := integral_normalizedGram_mul_normalizedGram_of_fin S Cw (D ∘ ![a, b, c, d]) 0 1 2 3
    hIn hOut hWidths
  dsimp only at h ⊢
  rw [deepLinearBatchLaw_comp,
    integral_map (show Measurable fun z : A → Fin dOut → ℝ => z ∘ ![a, b, c, d] from
      Measurable.of_eval fun _ => measurable_pi_apply _).aemeasurable] at h
  · exact h
  · simp only [NeuralNetwork.normalizedGram_def]
    fun_prop

end NeuralNetwork.DeepLinear
