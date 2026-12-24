/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.Moments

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

* `NeuralNetwork.DeepLinear.integral_normalizedGram_deepLinearBatchLaw`: the mean (D.87).
* `NeuralNetwork.DeepLinear.integral_normalizedGram_mul_normalizedGram_deepLinearBatchLaw`
* `NeuralNetwork.DeepLinear.integral_normalizedGram_mul_integral_normalizedGram_deepLinearBatchLaw`:
  the cross layer covariance (D.88).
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

/-- **The mean kernel at any depth and width**, Eq. (D.87). -/
theorem integral_normalizedGram_deepLinearBatchLaw {A : Type*} {dIn dOut : ℕ}
    (S : MLPShape dIn dOut) (Cw : ℝ≥0) (D : A → Fin dIn → ℝ) (a b : A) (hIn : 0 < dIn)
    (hOut : 0 < dOut) (hWidths : ∀ n ∈ S.hiddenWidths, 0 < n) :
    ∫ z, NeuralNetwork.normalizedGram z a b ∂S.deepLinearBatchLaw Cw D =
      (Cw : ℝ) ^ S.depth * NeuralNetwork.normalizedGram D a b := by
  have h2 : ∀ (e : A) (i : Fin dOut),
      MemLp (fun z : A → Fin dOut → ℝ => z e i) 2 (S.deepLinearBatchLaw Cw D) := fun e i => by
    refine (memLp_two_iff_integrable_sq
      (Measurable.aestronglyMeasurable (f := fun z : A → Fin dOut → ℝ => z e i)
        ((measurable_pi_apply i).comp (measurable_pi_apply e)))).2 ?_
    have h : Integrable (fun w : Fin dOut → ℝ => w i ^ 2) (S.deepLinearOutputLaw Cw (D e)) := by
      refine (integrable_monomial_outputLaw S Cw (D e) 1 (fun _ => i) hIn hWidths).congr
        (.of_forall fun w => ?_)
      simp [sq]
    rw [← deepLinearBatchLaw_map_coord S Cw D e] at h
    exact h.comp_measurable (measurable_pi_apply e)
  have hn : (dOut : ℝ) ≠ 0 := by exact_mod_cast hOut.ne'
  have hint : ∀ i : Fin dOut, Integrable (fun z : A → Fin dOut → ℝ => z a i * z b i)
      (S.deepLinearBatchLaw Cw D) := fun i => (h2 a i).integrable_mul (h2 b i)
  simp only [NeuralNetwork.normalizedGram_def]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hint i]
  simp only [integral_mul_batchOutputLaw S Cw D a b _ _ hIn hWidths, ite_true,
    NeuralNetwork.normalizedGram_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

/-- **The covariance of the kernels of two layers**, Eq. (D.88). `S` is the network up to the
earlier layer and `T` the layers after it: conditionally on the earlier layer, the later kernel has
mean `Cw ^ T.depth` times the earlier one. -/
theorem integral_normalizedGram_mul_integral_normalizedGram_deepLinearBatchLaw {A : Type*}
    {dIn k dOut : ℕ} (S : MLPShape dIn k) (T : MLPShape k dOut) (Cw : ℝ≥0) (D : A → Fin dIn → ℝ)
    (a b c d : A) (hk : 0 < k) (hOut : 0 < dOut) (hWidths : ∀ n ∈ T.hiddenWidths, 0 < n) :
    ∫ y, NeuralNetwork.normalizedGram y a b *
          ∫ z, NeuralNetwork.normalizedGram z c d ∂T.deepLinearBatchLaw Cw y
        ∂S.deepLinearBatchLaw Cw D =
      (Cw : ℝ) ^ T.depth * ∫ y, NeuralNetwork.normalizedGram y a b
        * NeuralNetwork.normalizedGram y c d ∂S.deepLinearBatchLaw Cw D := by
  simp only [integral_normalizedGram_deepLinearBatchLaw T Cw _ c d hk hOut hWidths,
    mul_left_comm (NeuralNetwork.normalizedGram _ a b), integral_const_mul]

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
