/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

import LeanMachineLearning.ForMathlib.Algebra.BigOperators.ConstantSum
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.MixedKernelMoments
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedHolder
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentAverageFourthMoment
public import TauCeti.Probability.Distributions.Gaussian.Moments
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.Optimization.Renormalization.DeepLinear.GaussianLayer

/-!
# Fourth moment concentration of the kernels of deep linear networks

For one Gaussian linear layer of width `n` the kernel `K` satisfies
`E (K_ab - E K_ab)⁴ ≤ c (s_a⁴ + s_b⁴) / n²` with `s_a = E K_aa`, by the Marcinkiewicz-Zygmund
inequality, and `E K_aa⁴ ≤ 105 s_a⁴`. By induction over the layers of a network with mixing
(convolution, skip), `E (K⁽ˡ⁾_ab - E K⁽ˡ⁾_ab)⁴ ≤ B / m²` when all widths are at least `m`, with `B`
independent of the widths. These bounds are not stated in a source; the thesis of Zavatone-Veth
uses the corresponding order of magnitude in its perturbative expansions.

## Main results

* `NeuralNetwork.DeepLinear.integral_normalizedGram_layer_pow_four_le`
* `NeuralNetwork.DeepLinear.exists_integral_sub_pow_four_mixedLinearLaw_le`
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

open Matrix (normalizedGram normalizedGram_def normalizedGram_posSemidef
  measurable_normalizedGram_apply)

namespace NeuralNetwork.DeepLinear

private lemma integral_pow_eight_eval {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef)
    (i : Fin 2) :
    Integrable (fun u : EuclideanSpace ℝ (Fin 2) => u i ^ 8) (multivariateGaussian 0 S) ∧
      ∫ u, u i ^ 8 ∂multivariateGaussian 0 S = 105 * S i i ^ 4 := by
  have h := measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := i)
  have hv : (0 : ℝ) ≤ S i i := hS.diag_nonneg
  have h8 : Integrable (fun x : ℝ => x ^ 8) (gaussianReal 0 (S i i).toNNReal) := by
    have h := (memLp_id_gaussianReal (μ := 0) (v := (S i i).toNNReal) 8).integrable_norm_pow
      (p := 8) (by norm_num)
    refine h.congr (.of_forall fun x => ?_)
    simp [Even.pow_abs (show Even 8 by decide)]
  simp only [PiLp.zero_apply] at h
  refine ⟨h.integrable_comp_of_integrable h8, ?_⟩
  have h' := integral_map h.measurable.aemeasurable (f := fun x : ℝ => x ^ 8)
    (μ := multivariateGaussian 0 S) (by fun_prop)
  rw [h.map_eq] at h'
  have hm := TauCeti.Probability.centralMoment_id_two_mul_gaussianReal 0 (S i i).toNNReal 4
  simp only [centralMoment, id_eq, integral_id_gaussianReal, Pi.sub_apply, Pi.pow_apply,
    sub_zero] at hm
  rw [← h', show (8 : ℕ) = 2 * 4 by norm_num, hm, Real.coe_toNNReal _ hv,
    show Nat.doubleFactorial (2 * 4 - 1) = 105 by decide]
  push_cast
  ring

/-- Eighth moment bounds for the product of two coordinates of a centred Gaussian pair. -/
private lemma integral_mul_sub_pow_four_le {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef) :
    MemLp (fun u : EuclideanSpace ℝ (Fin 2) => u 0 * u 1 - S 0 1) 4 (multivariateGaussian 0 S) ∧
      ∫ u, (u 0 * u 1 - S 0 1) ^ 4 ∂multivariateGaussian 0 S
        ≤ 424 * (S 0 0 ^ 4 + S 1 1 ^ 4) := by
  have h8 : ∀ i : Fin 2, MemLp (fun u : EuclideanSpace ℝ (Fin 2) => u i) 8
      (multivariateGaussian 0 S) := fun i =>
    (memLp_id_gaussianReal' 8 (by simp)).comp_measurePreserving
      (measurePreserving_eval_multivariateGaussian (μ := 0) hS)
  have : ENNReal.HolderTriple 8 8 4 := by
    simpa only [show (2 : ℝ≥0∞) * 4 = 8 by norm_num] using ENNReal.holderTriple_two_mul 4
  have hm : MemLp (fun u : EuclideanSpace ℝ (Fin 2) => u 0 * u 1 - S 0 1) 4
      (multivariateGaussian 0 S) :=
    (MemLp.fun_mul (r := 4) (h8 0) (h8 1)).sub (memLp_const _)
  refine ⟨hm, ?_⟩
  have h01 : S 0 1 ^ 4 ≤ (S 0 0 ^ 4 + S 1 1 ^ 4) / 2 := by
    have h : S 0 1 ^ 2 ≤ S 0 0 * S 1 1 := by
      have hd := hS.det_nonneg
      have hs : S 1 0 = S 0 1 := by simpa using hS.1.apply 0 1
      rw [Matrix.det_fin_two, hs] at hd
      nlinarith
    have h2 : (S 0 1 ^ 2) ^ 2 ≤ (S 0 0 * S 1 1) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h 2
    nlinarith [sq_nonneg (S 0 0 ^ 2 - S 1 1 ^ 2)]
  obtain ⟨i0, e0⟩ := integral_pow_eight_eval hS 0
  obtain ⟨i1, e1⟩ := integral_pow_eight_eval hS 1
  have hb : ∫ u, (u 0 * u 1 - S 0 1) ^ 4 ∂multivariateGaussian 0 S
      ≤ ∫ u, (4 * (u 0 ^ 8 + u 1 ^ 8) + 8 * S 0 1 ^ 4) ∂multivariateGaussian 0 S := by
    have hi : Integrable (fun u : EuclideanSpace ℝ (Fin 2) => (u 0 * u 1 - S 0 1) ^ 4)
        (multivariateGaussian 0 S) :=
      (hm.integrable_norm_pow four_ne_zero).congr (.of_forall fun u => by
        simp [Even.pow_abs (show Even 4 by decide)])
    refine integral_mono hi (((i0.add i1).const_mul 4).add (integrable_const _)) fun u => ?_
    have h : (u 0 * u 1 - S 0 1) ^ 4 ≤ 8 * ((u 0 * u 1) ^ 4 + S 0 1 ^ 4) := by
      have e : ∀ t : ℝ, |t| ^ 4 = t ^ 4 := fun t => Even.pow_abs (by decide) t
      have h := (pow_le_pow_left₀ (abs_nonneg _) (abs_sub (u 0 * u 1) (S 0 1)) 4).trans
        (add_pow_le (abs_nonneg _) (abs_nonneg _) 4)
      simp only [e] at h
      norm_num at h
      exact h
    have h' : (u 0 * u 1) ^ 4 ≤ (u 0 ^ 8 + u 1 ^ 8) / 2 := by
      nlinarith [sq_nonneg (u 0 ^ 4 - u 1 ^ 4)]
    linarith
  rw [integral_add (by exact (i0.add i1).const_mul 4) (integrable_const _), integral_const_mul,
    integral_add i0 i1, e0, e1, integral_const, probReal_univ, one_smul] at hb
  linarith

/-- The output rows of a Gaussian layer at finitely many points `g` of the batch are independent
centred Gaussian vectors, with covariance the Gram matrix of the inputs at those points. -/
theorem measurePreserving_layer_rows {ι A κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {n : ℕ} (Cw : ℝ≥0) (D : A → ι → ℝ) (g : κ → A) :
    MeasurePreserving (fun y : A → Fin n → ℝ => fun j => WithLp.toLp 2 fun e => y (g e) j)
      ((layerGaussianInit (⟨0, Cw⟩) ι (Fin n)).map
        fun q e => (DenseLayer.ofParams q).preactivation (D e))
      (Measure.pi fun _ : Fin n => multivariateGaussian 0
        fun e f => (Cw : ℝ) * normalizedGram (D ∘ g) e f) := by
  have hm : Measurable fun y : A → Fin n → ℝ => fun j => WithLp.toLp 2 fun e => y (g e) j :=
    Measurable.of_eval fun j => (WithLp.measurable_toLp 2 (κ → ℝ)).comp
      (Measurable.of_eval fun e => (measurable_pi_apply j).comp (measurable_pi_apply _))
  have hp : Measurable fun (q : LayerParams ι (Fin n)) e =>
      (DenseLayer.ofParams q).preactivation (D e) :=
    Measurable.of_eval fun _ =>
      DenseLayer.measurable_preactivation.comp (measurable_id.prodMk measurable_const)
  refine ⟨hm, ?_⟩
  have h := map_preactivation_batch_layerGaussianInit (κ := Fin n) ⟨0, Cw⟩ (D ∘ g)
  simp only [NNReal.coe_zero, zero_add] at h
  rw [Measure.map_map hm hp, ← h]
  rfl

/-- The fourth moment of the empirical covariance of `n` independent centred Gaussian pairs. -/
private lemma integral_pi_average_pow_four_le {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef)
    {n : ℕ} (hn : 0 < n) :
    ∫ w : Fin n → EuclideanSpace ℝ (Fin 2), ((n : ℝ)⁻¹ * ∑ j, (w j 0 * w j 1 - S 0 1)) ^ 4
        ∂Measure.pi (fun _ => multivariateGaussian 0 S)
      ≤ 27136 * (S 0 0 ^ 4 + S 1 1 ^ 4) / n ^ 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set γ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S
  obtain ⟨hm, h4⟩ := integral_mul_sub_pow_four_le hS
  set X : Fin n → (Fin n → EuclideanSpace ℝ (Fin 2)) → ℝ := fun j w => w j 0 * w j 1 - S 0 1
  have hpj : ∀ j : Fin n, MeasurePreserving (Function.eval j) (Measure.pi fun _ => γ) γ :=
    fun j => measurePreserving_eval (fun _ : Fin n => γ) j
  have hind : iIndepFun X (Measure.pi fun _ => γ) :=
    iIndepFun_pi (X := fun _ (u : EuclideanSpace ℝ (Fin 2)) => u 0 * u 1 - S 0 1)
      fun _ => hm.aestronglyMeasurable.aemeasurable
  have hmean : ∀ j, ∫ w, X j w ∂Measure.pi (fun _ => γ) = 0 := fun j => by
    have h : ∫ u, u 0 * u 1 ∂γ = S 0 1 := by
      have h := covariance_eval_multivariateGaussian (μ := 0) hS 0 1
      rw [covariance] at h
      have h0 : ∀ i : Fin 2, ∫ u : EuclideanSpace ℝ (Fin 2), u i ∂multivariateGaussian 0 S = 0 :=
        fun i => by
        have hp := measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := i)
        have e := integral_map hp.measurable.aemeasurable (f := fun x : ℝ => x)
          (μ := multivariateGaussian 0 S)
          (by fun_prop)
        rw [hp.map_eq, integral_id_gaussianReal] at e
        exact e.symm.trans (by simp)
      simpa only [h0, sub_zero] using h
    have e := integral_comp_eval (μ := fun _ : Fin n => γ) (i := j)
      (f := fun u => u 0 * u 1 - S 0 1) hm.aestronglyMeasurable
    have hi : Integrable (fun u : EuclideanSpace ℝ (Fin 2) => u 0 * u 1) γ := by
      have := (hm.integrable (by norm_num)).add (integrable_const (S 0 1))
      exact this.congr (.of_forall fun u => by simp)
    rw [e, integral_sub hi (integrable_const _), h, integral_const, probReal_univ, one_smul,
      sub_self]
  have hmem : ∀ j, MemLp (X j) (2 * (2 : ℕ)) (Measure.pi fun _ => γ) := fun j => by
    rw [show (2 : ℝ≥0∞) * (2 : ℕ) = 4 by norm_num]
    exact hm.comp_measurePreserving (hpj j)
  have hM : ∀ j, ∫ w, ‖X j w‖ ^ (2 * 2) ∂Measure.pi (fun _ => γ)
      ≤ 424 * (S 0 0 ^ 4 + S 1 1 ^ 4) := fun j => by
    have e := integral_comp_eval (μ := fun _ : Fin n => γ) (i := j)
      (f := fun u => (u 0 * u 1 - S 0 1) ^ 4) (hm.aestronglyMeasurable.pow 4)
    simp only [X, Real.norm_eq_abs, Even.pow_abs (show Even (2 * 2) by decide)]
    exact e.trans_le h4
  have h := (integral_norm_average_pow_le (k := 2) two_ne_zero hind hmean hmem hM).2
  simp only [Real.norm_eq_abs, Fintype.card_fin, smul_eq_mul,
    Even.pow_abs (show Even (2 * 2) by decide)] at h
  refine h.trans_eq ?_
  push_cast
  ring

/-- **Fourth moments of the kernel of one layer.** -/
theorem integral_normalizedGram_layer_pow_four_le {ι A : Type*} [Fintype ι] {n : ℕ} (Cw : ℝ≥0)
    (D : A → ι → ℝ) (hn : 0 < n) (a b : A) :
    let μ := (layerGaussianInit (⟨0, Cw⟩) ι (Fin n)).map
      (fun q e => (DenseLayer.ofParams q).preactivation (D e))
    let s := fun a => (Cw : ℝ) * normalizedGram D a a
    ∫ y : A → Fin n → ℝ, (normalizedGram y a b - (Cw : ℝ) * normalizedGram D a b) ^ 4 ∂μ
      ≤ 27136 * (s a ^ 4 + s b ^ 4) / n ^ 2 := by
  intro μ s
  set S : Matrix (Fin 2) (Fin 2) ℝ := fun e f => (Cw : ℝ) * normalizedGram (D ∘ ![a, b]) e f
  have hS : S.PosSemidef := (normalizedGram_posSemidef _).smul Cw.val_nonneg
  have hT := measurePreserving_layer_rows (n := n) Cw D ![a, b]
  have hS01 : S 0 1 = (Cw : ℝ) * normalizedGram D a b := rfl
  have h' := integral_map (μ := μ) hT.measurable.aemeasurable
    (f := fun w => ((n : ℝ)⁻¹ * ∑ j, (w j 0 * w j 1 - S 0 1)) ^ 4) (by fun_prop)
  rw [hT.map_eq] at h'
  have e : ∀ y : A → Fin n → ℝ, normalizedGram y a b - (Cw : ℝ) * normalizedGram D a b
      = (n : ℝ)⁻¹ * ∑ j, (y a j * y b j - S 0 1) := fun y => by
    have : (n : ℝ) ≠ 0 := by positivity
    rw [Finset.inv_natCast_mul_sum_sub_const (Finset.card_fin n) this, hS01]
    simp only [normalizedGram_def, div_eq_inv_mul, Fintype.card_fin]
  simp only [e]
  exact h'.symm.trans_le (integral_pi_average_pow_four_le hS hn)

private lemma memLp_eval_layer {ι A : Type*} [Fintype ι] {n : ℕ} (Cw : ℝ≥0) (D : A → ι → ℝ)
    (a : A) (j : Fin n) :
    MemLp (fun y : A → Fin n → ℝ => y a j) 8
      ((layerGaussianInit (⟨0, Cw⟩) ι (Fin n)).map
        fun q e => (DenseLayer.ofParams q).preactivation (D e)) := by
  have hS : Matrix.PosSemidef (n := Fin 2)
      (fun e f => (Cw : ℝ) * normalizedGram (D ∘ ![a, a]) e f) :=
    (normalizedGram_posSemidef _).smul Cw.val_nonneg
  have h : MemLp (fun w : Fin n → EuclideanSpace ℝ (Fin 2) => w j 0) 8
      (Measure.pi fun _ => multivariateGaussian 0
        fun e f => (Cw : ℝ) * normalizedGram (D ∘ ![a, a]) e f) :=
    ((memLp_id_gaussianReal' 8 (by simp)).comp_measurePreserving
      (measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := 0))).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin n => multivariateGaussian 0 _) j)
  exact h.comp_measurePreserving (measurePreserving_layer_rows Cw D ![a, a])

/-- The fourth power of a diagonal kernel entry of one layer. -/
theorem integral_normalizedGram_self_pow_four_layer_le {ι A : Type*} [Fintype ι] {n : ℕ}
    (Cw : ℝ≥0) (D : A → ι → ℝ) (hn : 0 < n) (a : A) :
    ∫ y : A → Fin n → ℝ, normalizedGram y a a ^ 4
        ∂(layerGaussianInit (⟨0, Cw⟩) ι (Fin n)).map
          (fun q e => (DenseLayer.ofParams q).preactivation (D e))
      ≤ 105 * ((Cw : ℝ) * normalizedGram D a a) ^ 4 := by
  set μ := (layerGaussianInit (⟨0, Cw⟩) ι (Fin n)).map
    (fun q e => (DenseLayer.ofParams q).preactivation (D e))
  have : (n : ℝ) ≠ 0 := by positivity
  have h8 : ∀ j : Fin n, Integrable (fun y : A → Fin n → ℝ => y a j ^ 8) μ ∧
      ∫ y, y a j ^ 8 ∂μ = 105 * ((Cw : ℝ) * normalizedGram D a a) ^ 4 := fun j => by
    set S : Matrix (Fin 2) (Fin 2) ℝ := fun e f => (Cw : ℝ) * normalizedGram (D ∘ ![a, a]) e f
    have hS : S.PosSemidef := (normalizedGram_posSemidef _).smul Cw.val_nonneg
    obtain ⟨i8, e8⟩ := integral_pow_eight_eval hS 0
    have hT := (measurePreserving_eval (fun _ : Fin n => multivariateGaussian 0 S) j).comp
      (measurePreserving_layer_rows Cw D ![a, a])
    refine ⟨hT.integrable_comp_of_integrable i8, ?_⟩
    have h := integral_map (μ := μ) hT.measurable.aemeasurable
      (f := fun u : EuclideanSpace ℝ (Fin 2) => u 0 ^ 8) (by fun_prop)
    rw [hT.map_eq, e8] at h
    exact h.symm
  have hle : ∀ y : A → Fin n → ℝ,
      normalizedGram y a a ^ 4 ≤ (n : ℝ)⁻¹ * ∑ j, y a j ^ 8 := fun y => by
    have h := Real.pow_arith_mean_le_arith_mean_pow Finset.univ (fun _ : Fin n => (n : ℝ)⁻¹)
      (fun j => y a j ^ 2) (fun _ _ => by positivity)
      (by simp [mul_inv_cancel₀ this]) (fun _ _ => sq_nonneg _) 4
    simpa only [normalizedGram_def, div_eq_inv_mul, Fintype.card_fin,
      ← Finset.mul_sum, ← sq, ← pow_mul] using h
  have hi := (integrable_finsetSum Finset.univ fun j _ => (h8 j).1).const_mul (n : ℝ)⁻¹
  refine (integral_mono_of_nonneg (.of_forall fun y => Even.pow_nonneg (by decide) _) hi
    (.of_forall hle)).trans_eq ?_
  rw [integral_const_mul, integral_finsetSum _ fun j _ => (h8 j).1]
  simp only [(h8 _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ this]

/-- The fourth moment of a kernel entry of one layer about an arbitrary centre. -/
private lemma integral_sub_pow_four_layer_le {ι A : Type*} [Fintype ι] {n : ℕ} (Cw : ℝ≥0)
    (D : A → ι → ℝ) (hn : 0 < n) (a b : A) (c : ℝ) :
    ∫ y : A → Fin n → ℝ, (normalizedGram y a b - c) ^ 4
        ∂(layerGaussianInit (⟨0, Cw⟩) ι (Fin n)).map
          (fun q e => (DenseLayer.ofParams q).preactivation (D e))
      ≤ 8 * (27136 * (((Cw : ℝ) * normalizedGram D a a) ^ 4
          + ((Cw : ℝ) * normalizedGram D b b) ^ 4) / n ^ 2
        + ((Cw : ℝ) * normalizedGram D a b - c) ^ 4) := by
  set μ := (layerGaussianInit (⟨0, Cw⟩) ι (Fin n)).map
    (fun q e => (DenseLayer.ofParams q).preactivation (D e)) with hμ
  have : IsProbabilityMeasure μ := by
    refine (Measure.isProbabilityMeasure_map_iff (Measurable.of_eval fun _ =>
      DenseLayer.measurable_preactivation.comp
        (measurable_id.prodMk measurable_const)).aemeasurable).2 inferInstance
  have : ENNReal.HolderTriple 8 8 4 := by
    simpa only [show (2 : ℝ≥0∞) * 4 = 8 by norm_num] using ENNReal.holderTriple_two_mul 4
  have h8 : ∀ (e : A) (i : Fin n), MemLp (fun y : A → Fin n → ℝ => y e i) 8 μ :=
    fun e i => memLp_eval_layer Cw D e i
  have hK : MemLp (fun y : A → Fin n → ℝ => normalizedGram y a b) 4 μ := by
    simp only [normalizedGram_def, div_eq_inv_mul _ ((Fintype.card _ : ℕ) : ℝ)]
    exact (memLp_finsetSum _ fun i _ => (h8 a i).fun_mul (h8 b i)).const_mul _
  set k := (Cw : ℝ) * normalizedGram D a b
  have hi : Integrable (fun y => (normalizedGram y a b - k) ^ 4) μ :=
    ((hK.sub (memLp_const k)).integrable_norm_pow four_ne_zero).congr
      (.of_forall fun z => by simp [Even.pow_abs (show Even 4 by decide)])
  have hle : ∀ y : A → Fin n → ℝ, (normalizedGram y a b - c) ^ 4
      ≤ 8 * ((normalizedGram y a b - k) ^ 4 + (k - c) ^ 4) := fun y => by
    have e : ∀ t : ℝ, |t| ^ 4 = t ^ 4 := fun t => Even.pow_abs (by decide) t
    have h := (pow_le_pow_left₀ (abs_nonneg _)
      (abs_add_le (normalizedGram y a b - k) (k - c)) 4).trans
      (add_pow_le (abs_nonneg _) (abs_nonneg _) 4)
    simp only [e, sub_add_sub_cancel] at h
    norm_num at h
    exact h
  refine (integral_mono_of_nonneg (.of_forall fun y => Even.pow_nonneg (by decide) _)
    ((hi.add (integrable_const _)).const_mul 8) (.of_forall hle)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add hi (integrable_const _), integral_const, probReal_univ,
    one_smul]
  gcongr
  exact integral_normalizedGram_layer_pow_four_le Cw D hn a b

section Network

variable {A C : Type*} [Fintype C] (Cw : ℝ≥0) (τ : C → A → A) {v : C → ℝ} (n : ℕ → ℕ)
  (D : A → Fin (n 0) → ℝ)

private lemma sum_mul_pow_four_le (hv : ∀ c, 0 ≤ v c) (x : C → ℝ) :
    (∑ c, v c * x c) ^ 4 ≤ (∑ c, v c) ^ 3 * ∑ c, v c * x c ^ 4 := by
  have key : ∀ x : C → ℝ, (∑ c, v c * x c) ^ 2 ≤ (∑ c, v c) * ∑ c, v c * x c ^ 2 := fun x =>
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun c _ => hv c)
      (fun c _ => mul_nonneg (hv c) (sq_nonneg _)) fun c _ => le_of_eq (by ring)
  have h0 : 0 ≤ (∑ c, v c * x c) ^ 2 := sq_nonneg _
  calc (∑ c, v c * x c) ^ 4 = ((∑ c, v c * x c) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ c, v c) * ∑ c, v c * x c ^ 2) ^ 2 := pow_le_pow_left₀ h0 (key x) 2
    _ = (∑ c, v c) ^ 2 * (∑ c, v c * x c ^ 2) ^ 2 := by ring
    _ ≤ (∑ c, v c) ^ 2 * ((∑ c, v c) * ∑ c, v c * (x c ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left (key _) (sq_nonneg _)
    _ = _ := by simp only [← pow_mul]; ring

/-- Every power of a kernel entry up to the fourth is integrable. -/
lemma memLp_normalizedGram_mixedLinearLaw (ℓ : ℕ) (a b : A) :
    MemLp (fun z => normalizedGram z a b) 4 (mixedLinearLaw Cw τ v n D ℓ) := by
  have : ENNReal.HolderTriple 8 8 4 := by
    simpa only [show (2 : ℝ≥0∞) * 4 = 8 by norm_num] using ENNReal.holderTriple_two_mul 4
  have h8 : ∀ (e : A) (i : Fin (n ℓ)),
      MemLp (fun z : A → Fin (n ℓ) → ℝ => z e i) 8 (mixedLinearLaw Cw τ v n D ℓ) :=
    fun e i => memLp_mixedLinearLaw Cw τ n D ℓ e i (by simp)
  simp only [normalizedGram_def, div_eq_inv_mul _ ((Fintype.card _ : ℕ) : ℝ)]
  exact (memLp_finsetSum _ fun i _ => (h8 a i).fun_mul (h8 b i)).const_mul _

private lemma integrable_sub_pow_four (ℓ : ℕ) (a b : A) (k : ℝ) :
    Integrable (fun z => (normalizedGram z a b - k) ^ 4) (mixedLinearLaw Cw τ v n D ℓ) :=
  (((memLp_normalizedGram_mixedLinearLaw Cw τ n D ℓ a b).sub
    (memLp_const k)).integrable_norm_pow four_ne_zero).congr
    (.of_forall fun z => by simp [Even.pow_abs (show Even 4 by decide)])

private lemma integrable_pow_four (ℓ : ℕ) (a b : A) :
    Integrable (fun z => normalizedGram z a b ^ 4) (mixedLinearLaw Cw τ v n D ℓ) := by
  simpa using integrable_sub_pow_four Cw τ n D ℓ a b 0

/-- The integral over the previous layer of the fourth power of its mixed kernel. -/
private lemma integral_mix_pow_four_le (hv : ∀ c, 0 ≤ v c) (ℓ : ℕ) (a b : A) (k : A → A → ℝ)
    {S : ℝ}
    (hS : ∀ c, ∫ z, (normalizedGram z (τ c a) (τ c b) - k (τ c a) (τ c b)) ^ 4
      ∂mixedLinearLaw Cw τ v n D ℓ ≤ S) :
    Integrable (fun z => ∑ c, v c * (normalizedGram z (τ c a) (τ c b) - k (τ c a) (τ c b)) ^ 4)
        (mixedLinearLaw Cw τ v n D ℓ) ∧
      ∫ z, ∑ c, v c * (normalizedGram z (τ c a) (τ c b) - k (τ c a) (τ c b)) ^ 4
        ∂mixedLinearLaw Cw τ v n D ℓ ≤ (∑ c, v c) * S := by
  have hi : ∀ c, Integrable (fun z => v c *
      (normalizedGram z (τ c a) (τ c b) - k (τ c a) (τ c b)) ^ 4)
      (mixedLinearLaw Cw τ v n D ℓ) := fun c =>
    (integrable_sub_pow_four Cw τ n D ℓ _ _ _).const_mul _
  refine ⟨integrable_finsetSum _ fun c _ => hi c, ?_⟩
  rw [integral_finsetSum _ fun c _ => hi c, Finset.sum_mul]
  exact Finset.sum_le_sum fun c _ => by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hS c) (hv c)

variable [Nonempty C]

/-- **Fourth moments of the diagonal kernel entries**, uniformly in the widths. -/
theorem integral_normalizedGram_self_pow_four_mixedLinearLaw_le (hv : ∀ c, 0 ≤ v c)
    (hn : ∀ ℓ, 0 < n ℓ) {g : ℝ} (hg : ∀ a, normalizedGram D a a ≤ g) (ℓ : ℕ) (a : A) :
    ∫ z, normalizedGram z a a ^ 4 ∂mixedLinearLaw Cw τ v n D ℓ
      ≤ (105 * ((Cw : ℝ) * ∑ c, v c) ^ 4) ^ ℓ * g ^ 4 := by
  induction ℓ generalizing a with
  | zero =>
    rw [mixedLinearLaw_zero, pow_zero, one_mul]
    refine (integral_dirac' _ _ ((measurable_normalizedGram_apply a a).pow_const
      4).stronglyMeasurable).trans_le (pow_le_pow_left₀ ?_ (hg a) 4)
    exact (normalizedGram_posSemidef D).diag_nonneg
  | succ ℓ ih =>
    set V := ∑ c, v c with hV
    have hV0 : 0 ≤ V := Finset.sum_nonneg fun c _ => hv c
    set S := (105 * ((Cw : ℝ) * V) ^ 4) ^ ℓ * g ^ 4
    have hi := integrable_pow_four (v := v) Cw τ n D (ℓ + 1) a a
    rw [integral_mixedLinearLaw_succ Cw τ n D ℓ
      ((measurable_normalizedGram_apply a a).pow_const 4) hi]
    have hm := integral_mix_pow_four_le Cw τ n D hv ℓ a a (fun _ _ => 0) (S := S)
      (fun c => by simpa using ih (τ c a))
    simp only [sub_zero] at hm
    have key : ∀ z : A → Fin (n ℓ) → ℝ, ∫ y, normalizedGram y a a ^ 4
        ∂(layerGaussianInit (⟨0, Cw⟩) (C × Fin (n ℓ)) (Fin (n (ℓ + 1)))).map
          (fun q e => (DenseLayer.ofParams q).preactivation (mixFeatures τ v z e))
        ≤ 105 * (Cw : ℝ) ^ 4 * V ^ 3 *
          ∑ c, v c * normalizedGram z (τ c a) (τ c a) ^ 4 := fun z => by
      refine (integral_normalizedGram_self_pow_four_layer_le Cw (mixFeatures τ v z)
        (hn (ℓ + 1)) a).trans ?_
      rw [normalizedGram_mixFeatures τ hv (hn ℓ), mul_pow]
      have h := sum_mul_pow_four_le hv (fun c => normalizedGram z (τ c a) (τ c a))
      calc 105 * ((Cw : ℝ) ^ 4 * (∑ c, v c * normalizedGram z (τ c a) (τ c a)) ^ 4)
          ≤ 105 * ((Cw : ℝ) ^ 4 * (V ^ 3 * ∑ c, v c * normalizedGram z (τ c a) (τ c a) ^ 4)) := by
            gcongr
        _ = _ := by ring
    refine (integral_mono_of_nonneg (.of_forall fun z => integral_nonneg fun y => by positivity)
      (hm.1.const_mul _) (.of_forall key)).trans ?_
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hm.2 (by positivity)).trans_eq ?_
    simp only [S, ← hV, pow_succ]
    ring

/-- The fourth moment of a kernel entry about any centre `Cw ∑ v k`, given the features below the
layer: the fluctuation of the layer plus the deviation of the features from `k`. -/
private lemma integral_layer_mix_pow_four_le (hv : ∀ c, 0 ≤ v c) (hn : ∀ ℓ, 0 < n ℓ) {ℓ m : ℕ}
    (hm0 : 0 < m) (hm : m ≤ n (ℓ + 1)) (a b : A) (k : A → A → ℝ) (z : A → Fin (n ℓ) → ℝ) :
    ∫ y, (normalizedGram y a b - (Cw : ℝ) * ∑ c, v c * k (τ c a) (τ c b)) ^ 4
        ∂(layerGaussianInit (⟨0, Cw⟩) (C × Fin (n ℓ)) (Fin (n (ℓ + 1)))).map
          (fun q e => (DenseLayer.ofParams q).preactivation (mixFeatures τ v z e))
      ≤ 8 * (27136 * ((Cw : ℝ) ^ 4 * (∑ c, v c) ^ 3
              * (∑ c, v c * normalizedGram z (τ c a) (τ c a) ^ 4)
            + (Cw : ℝ) ^ 4 * (∑ c, v c) ^ 3
              * (∑ c, v c * normalizedGram z (τ c b) (τ c b) ^ 4)) / (m : ℝ) ^ 2
          + (Cw : ℝ) ^ 4 * (∑ c, v c) ^ 3
            * ∑ c, v c * (normalizedGram z (τ c a) (τ c b) - k (τ c a) (τ c b)) ^ 4) := by
  set V := ∑ c, v c with hV
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun c _ => hv c
  set W := (Cw : ℝ) ^ 4 * V ^ 3
  set U := fun (z : A → Fin (n ℓ) → ℝ) (e f : A) (k : A → A → ℝ) =>
    ∑ c, v c * (normalizedGram z (τ c e) (τ c f) - k (τ c e) (τ c f)) ^ 4
  have hU : ∀ e, ∑ c, v c * normalizedGram z (τ c e) (τ c e) ^ 4 = U z e e 0 := fun e => by
    simp only [U, Pi.zero_apply, sub_zero]
  rw [hU a, hU b]
  change _ ≤ 8 * (27136 * (W * U z a a 0 + W * U z b b 0) / (m : ℝ) ^ 2 + W * U z a b k)
  have h := integral_sub_pow_four_layer_le Cw (mixFeatures τ v z) (hn (ℓ + 1)) a b
    ((Cw : ℝ) * ∑ c, v c * k (τ c a) (τ c b))
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num))
  · have hs : ∀ e, ((Cw : ℝ) * normalizedGram (mixFeatures τ v z) e e) ^ 4
        ≤ W * U z e e 0 := fun e => by
      rw [normalizedGram_mixFeatures τ hv (hn ℓ), mul_pow]
      simp only [W, U, Pi.zero_apply, sub_zero, mul_assoc]
      exact mul_le_mul_of_nonneg_left (sum_mul_pow_four_le hv _) (by positivity)
    have h0 : ∀ e, 0 ≤ W * U z e e 0 := fun e =>
      le_trans (Even.pow_nonneg (by decide) _) (hs e)
    have hmn : (m : ℝ) ≤ n (ℓ + 1) := by exact_mod_cast hm
    exact div_le_div₀ (mul_nonneg (by norm_num) (add_nonneg (h0 a) (h0 b)))
      (mul_le_mul_of_nonneg_left (add_le_add (hs a) (hs b)) (by norm_num))
      (by positivity) (by gcongr)
  · rw [normalizedGram_mixFeatures τ hv (hn ℓ), ← mul_sub, ← Finset.sum_sub_distrib, mul_pow]
    simp only [← mul_sub, W, U, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have e : ∀ t : ℝ, |t| ^ 4 = t ^ 4 := fun t => Even.pow_abs (by decide) t
    have h1 : |∑ c, v c * (normalizedGram z (τ c a) (τ c b) - k (τ c a) (τ c b))|
        ≤ ∑ c, v c * |normalizedGram z (τ c a) (τ c b) - k (τ c a) (τ c b)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun c _ => by rw [abs_mul, abs_of_nonneg (hv c)])
    have h2 := (pow_le_pow_left₀ (abs_nonneg _) h1 4).trans
      (sum_mul_pow_four_le hv _)
    simpa only [e] using h2

/-- One step of the induction: a layer adds its own fluctuation to the propagated one. -/
private lemma integral_succ_sub_pow_four_le (hv : ∀ c, 0 ≤ v c) (hn : ∀ ℓ, 0 < n ℓ) {ℓ m : ℕ}
    (hm0 : 0 < m) (hm : m ≤ n (ℓ + 1)) (a b : A) {S B : ℝ}
    (hS : ∀ e, ∫ z, normalizedGram z e e ^ 4 ∂mixedLinearLaw Cw τ v n D ℓ ≤ S)
    (hB : ∀ e f, ∫ z, (normalizedGram z e f
        - ∫ y, normalizedGram y e f ∂mixedLinearLaw Cw τ v n D ℓ) ^ 4
      ∂mixedLinearLaw Cw τ v n D ℓ ≤ B / m ^ 2) :
    ∫ z, (normalizedGram z a b
          - ∫ y, normalizedGram y a b ∂mixedLinearLaw Cw τ v n D (ℓ + 1)) ^ 4
        ∂mixedLinearLaw Cw τ v n D (ℓ + 1)
      ≤ 8 * (54272 * ((Cw : ℝ) * ∑ c, v c) ^ 4 * S + ((Cw : ℝ) * ∑ c, v c) ^ 4 * B)
          / m ^ 2 := by
  set V := ∑ c, v c with hV
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun c _ => hv c
  rw [integral_normalizedGram_mixedLinearLaw_succ Cw τ n D hv hn ℓ a b,
    integral_mixedLinearLaw_succ Cw τ n D ℓ (F := fun y => (normalizedGram y a b - _) ^ 4)
      (((measurable_normalizedGram_apply a b).sub_const _).pow_const 4)
      (integrable_sub_pow_four Cw τ n D _ a b _)]
  set k : A → A → ℝ := fun e f => ∫ y, normalizedGram y e f ∂mixedLinearLaw Cw τ v n D ℓ
  have hda := integral_mix_pow_four_le Cw τ n D hv ℓ a a (fun _ _ => 0) (S := S)
    (fun c => by simpa using hS (τ c a))
  have hdb := integral_mix_pow_four_le Cw τ n D hv ℓ b b (fun _ _ => 0) (S := S)
    (fun c => by simpa using hS (τ c b))
  simp only [sub_zero] at hda hdb
  have hd := integral_mix_pow_four_le Cw τ n D hv ℓ a b k (fun c => hB (τ c a) (τ c b))
  set W := (Cw : ℝ) ^ 4 * V ^ 3
  set U := fun (z : A → Fin (n ℓ) → ℝ) (e f : A) (k : A → A → ℝ) =>
    ∑ c, v c * (normalizedGram z (τ c e) (τ c f) - k (τ c e) (τ c f)) ^ 4
  have key := fun z => integral_layer_mix_pow_four_le Cw τ n hv hn hm0 hm a b k z
  have hia : Integrable (fun z => W * U z a a 0) (mixedLinearLaw Cw τ v n D ℓ) := by
    simpa only [U, Pi.zero_apply, sub_zero] using hda.1.const_mul W
  have hib : Integrable (fun z => W * U z b b 0) (mixedLinearLaw Cw τ v n D ℓ) := by
    simpa only [U, Pi.zero_apply, sub_zero] using hdb.1.const_mul W
  have hi : Integrable (fun z => W * U z a b k) (mixedLinearLaw Cw τ v n D ℓ) :=
    hd.1.const_mul W
  have hsum := ((hia.add hib).const_mul 27136).div_const ((m : ℝ) ^ 2)
  simp only [Pi.add_apply] at hsum
  refine (integral_mono_of_nonneg (.of_forall fun z => integral_nonneg fun y =>
    Even.pow_nonneg (by decide) _) ((hsum.add hi).const_mul 8) (.of_forall fun z => (key z).trans_eq
      (by simp only [W, U, V, Pi.zero_apply, sub_zero, Pi.add_apply]))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add hsum hi, integral_div, integral_const_mul,
    integral_add hia hib]
  have h1 : ∫ z, W * U z a a 0 ∂mixedLinearLaw Cw τ v n D ℓ ≤ W * (V * S) := by
    rw [integral_const_mul]
    simp only [U, Pi.zero_apply, sub_zero]
    exact mul_le_mul_of_nonneg_left hda.2 (by positivity)
  have h2 : ∫ z, W * U z b b 0 ∂mixedLinearLaw Cw τ v n D ℓ ≤ W * (V * S) := by
    rw [integral_const_mul]
    simp only [U, Pi.zero_apply, sub_zero]
    exact mul_le_mul_of_nonneg_left hdb.2 (by positivity)
  have h3 : ∫ z, W * U z a b k ∂mixedLinearLaw Cw τ v n D ℓ ≤ W * (V * (B / m ^ 2)) := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hd.2 (by positivity)
  refine (mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num)) (by positivity)) h3)
    (by norm_num)).trans_eq ?_
  simp only [W]
  ring

/-- **Fourth moment concentration of every layer.** For each depth there is a constant `B`,
independent of the widths, the batch inputs and the network, such that all kernel entries are
within `B / m²` of their means in fourth moment when all widths are at least `m`. -/
theorem exists_integral_sub_pow_four_mixedLinearLaw_le (hv : ∀ c, 0 ≤ v c) (g : ℝ) (ℓ : ℕ) :
    ∃ B : ℝ, ∀ (n : ℕ → ℕ) (D : A → Fin (n 0) → ℝ), (∀ a, normalizedGram D a a ≤ g) →
      ∀ m : ℕ, 0 < m → (∀ i, m ≤ n i) → ∀ a b : A,
        ∫ z, (normalizedGram z a b
            - ∫ y, normalizedGram y a b ∂mixedLinearLaw Cw τ v n D ℓ) ^ 4
          ∂mixedLinearLaw Cw τ v n D ℓ ≤ B / m ^ 2 := by
  induction ℓ with
  | zero =>
    refine ⟨0, fun n D _ m _ _ a b => le_of_eq ?_⟩
    have h0 : ∀ F : (A → Fin (n 0) → ℝ) → ℝ, Measurable F →
        ∫ y, F y ∂mixedLinearLaw Cw τ v n D 0 = F D := fun F hF => by
      rw [mixedLinearLaw_zero]; exact integral_dirac' _ _ hF.stronglyMeasurable
    rw [h0 _ (measurable_normalizedGram_apply a b),
      h0 _ (((measurable_normalizedGram_apply a b).sub_const _).pow_const 4)]
    simp
  | succ ℓ ih =>
    obtain ⟨B, hB⟩ := ih
    set V := ∑ c, v c with hV
    set S := (105 * ((Cw : ℝ) * V) ^ 4) ^ ℓ * g ^ 4
    refine ⟨8 * (54272 * ((Cw : ℝ) * V) ^ 4 * S + ((Cw : ℝ) * V) ^ 4 * B),
      fun n D hg m hm0 hm a b => ?_⟩
    have hn : ∀ i, 0 < n i := fun i => hm0.trans_le (hm i)
    exact integral_succ_sub_pow_four_le Cw τ n D hv hn hm0 (hm _) a b
      (fun e => integral_normalizedGram_self_pow_four_mixedLinearLaw_le Cw τ n D hv hn hg ℓ e)
      (fun e f => hB n D hg m hm0 hm e f)

end Network

end NeuralNetwork.DeepLinear
