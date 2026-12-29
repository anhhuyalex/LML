/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

import LeanMachineLearning.Optimization.Renormalization.DeepLinear.MixedCumulants
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.NormalizedGram
public import LeanMachineLearning.Optimization.Renormalization.Initialization
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedHolder
import LeanMachineLearning.ForMathlib.Probability.Moments.ThirdMoment
import LeanMachineLearning.Optimization.Renormalization.DeepLinear.LayerKernelMoments
import LeanMachineLearning.Optimization.Renormalization.DeepLinear.MixedConcentration
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Deep linear networks with arbitrary skip connections

Layer `t + 1` is a Gaussian linear layer whose input is the weighted concatenation of the features
of all layers `l ≤ t`, so its conditional kernel is `Cw ∑_{l ≤ t} v t l K⁽ˡ⁾`. For any weights
`v t l ≥ 0` the mean kernels are multiples `k t • G` of the input kernel, and every kernel
concentrates in fourth moment. The covariance limit and the posterior mean kernel are in
`SkipCovariance.lean`.

## Main definitions

* `NeuralNetwork.DeepLinear.skipLinearLaw`: the law of the features of all layers.

## Main results

* `NeuralNetwork.DeepLinear.integral_normalizedGram_skipLinearLaw`: the mean kernels.
* `NeuralNetwork.DeepLinear.exists_integral_sub_pow_four_skipLinearLaw_le`: concentration.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

open Matrix (normalizedGram normalizedGram_def)

namespace NeuralNetwork.DeepLinear

variable {A : Type*}

/-- The input of layer `t + 1`: the features of the layers `l ≤ t`, concatenated with weights
`v t l`. -/
noncomputable def skipFeatures (v : ℕ → ℕ → ℝ) (n : ℕ → ℕ) (t : ℕ)
    (z : (l : ℕ) → A → Fin (n l) → ℝ) : A → (Σ l : Fin (t + 1), Fin (n l)) → ℝ :=
  fun x p => √((∑ l : Fin (t + 1), (n l : ℝ)) * v t p.1 / n p.1) * z p.1 x p.2

/-- The law of the features of the network with skip connections, after `t` layers. The features
of the layers which are not yet computed are zero. -/
noncomputable def skipLinearLaw (Cw : ℝ≥0) (v : ℕ → ℕ → ℝ) (n : ℕ → ℕ) (D : A → Fin (n 0) → ℝ) :
    ℕ → Measure ((l : ℕ) → A → Fin (n l) → ℝ)
  | 0 => .dirac (Function.update 0 0 D)
  | t + 1 => ((skipLinearLaw Cw v n D t).prod
      (layerGaussianInit (⟨0, Cw⟩ : InitHyperparams) (Σ l : Fin (t + 1), Fin (n l))
        (Fin (n (t + 1))))).map
        fun p => Function.update p.1 (t + 1)
          fun x => (DenseLayer.ofParams p.2).preactivation (skipFeatures v n t p.1 x)

variable (Cw : ℝ≥0) {v : ℕ → ℕ → ℝ} (n : ℕ → ℕ) (D : A → Fin (n 0) → ℝ)

/-- The Gram matrix of the concatenated features is the weighted sum of the Gram matrices. -/
lemma normalizedGram_skipFeatures (hv : ∀ t l, 0 ≤ v t l) (hn : ∀ l, 0 < n l) (t : ℕ)
    (z : (l : ℕ) → A → Fin (n l) → ℝ) (a b : A) :
    normalizedGram (skipFeatures v n t z) a b
      = ∑ l ∈ range (t + 1), v t l * normalizedGram (z l) a b := by
  have hN : (0 : ℝ) < ∑ l : Fin (t + 1), (n l : ℝ) :=
    sum_pos (fun l _ => Nat.cast_pos.2 (hn l)) univ_nonempty
  rw [← Fin.sum_univ_eq_sum_range (fun l => v t l * normalizedGram (z l) a b)]
  simp only [normalizedGram_def, skipFeatures, Fintype.card_sigma, Fintype.card_fin,
    Nat.cast_sum]
  rw [Fintype.sum_sigma, sum_div]
  refine sum_congr rfl fun l _ => ?_
  have hl : (0 : ℝ) < n l := Nat.cast_pos.2 (hn l)
  set N := ∑ l : Fin (t + 1), (n l : ℝ)
  have h : ∀ i, √(N * v t l / n l) * z l a i * (√(N * v t l / n l) * z l b i)
      = N * v t l / n l * (z l a i * z l b i) := fun i => by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (div_nonneg (mul_nonneg hN.le (hv _ _)) hl.le)]
  simp only [h, ← mul_sum]
  field_simp

/-- Only the input layer is computed at time `0`. -/
theorem skipLinearLaw_zero : skipLinearLaw Cw v n D 0 = .dirac (Function.update 0 0 D) := (rfl)

private lemma measurable_skipLayer (t : ℕ) :
    Measurable fun p : ((l : ℕ) → A → Fin (n l) → ℝ)
        × LayerParams (Σ l : Fin (t + 1), Fin (n l)) (Fin (n (t + 1))) =>
      Function.update p.1 (t + 1)
        fun x => (DenseLayer.ofParams p.2).preactivation (skipFeatures v n t p.1 x) := by
  refine measurable_update'.comp (measurable_fst.prodMk (Measurable.of_eval fun x => ?_))
  exact DenseLayer.measurable_preactivation.comp
    (measurable_snd.prodMk (Measurable.of_eval fun q => by
      fun_prop))

instance (t : ℕ) : IsProbabilityMeasure (skipLinearLaw Cw v n D t) := by
  induction t with
  | zero => exact Measure.dirac.isProbabilityMeasure
  | succ t ih =>
    exact (Measure.isProbabilityMeasure_map_iff (measurable_skipLayer n t).aemeasurable).2
      inferInstance

/-- Every coordinate of every layer has all finite moments. -/
private lemma memLp_skipLinearLaw (t l : ℕ) (x : A) (j : Fin (n l)) {q : ℝ≥0∞} (hq : q ≠ ∞) :
    MemLp (fun z => z l x j) q (skipLinearLaw Cw v n D t) := by
  have hm : ∀ (l : ℕ) (x : A) (j : Fin (n l)),
      Measurable fun z : (l : ℕ) → A → Fin (n l) → ℝ => z l x j := fun l x j => by fun_prop
  induction t generalizing l x j with
  | zero =>
    exact (memLp_const (Function.update (β := fun l => A → Fin (n l) → ℝ) 0 0 D l x j)).ae_eq
      (ae_eq_dirac' (hm l x j)).symm
  | succ t ih =>
    rw [skipLinearLaw, memLp_map_measure_iff (hm l x j).aestronglyMeasurable
      (measurable_skipLayer n t).aemeasurable]
    rcases eq_or_ne l (t + 1) with rfl | hl
    swap
    · refine ((ih l x j).comp_fst (layerGaussianInit (⟨0, Cw⟩ : InitHyperparams)
        (Σ l : Fin (t + 1), Fin (n l)) (Fin (n (t + 1))))).ae_eq (.of_forall fun p => ?_)
      simp only [Function.comp_apply, Function.update_of_ne hl]
    set ν := layerGaussianInit (⟨0, Cw⟩ : InitHyperparams) (Σ l : Fin (t + 1), Fin (n l))
      (Fin (n (t + 1)))
    have hν : ν = (Measure.pi fun _ : Fin (n (t + 1)) =>
        Measure.pi fun _ : Σ l : Fin (t + 1), Fin (n l) => gaussianReal 0
          (scaledWeightVariance (⟨0, Cw⟩ : InitHyperparams) (Σ l : Fin (t + 1), Fin (n l)))).prod
        (Measure.pi fun _ => gaussianReal 0 (⟨0, Cw⟩ : InitHyperparams).biasVariance) := rfl
    have hw : ∀ i, MemLp (fun w : LayerParams (Σ l : Fin (t + 1), Fin (n l)) (Fin (n (t + 1))) =>
        w.1 j i) q ν := fun i => by
      rw [hν]
      exact (memLp_id_gaussianReal' q hq).comp_measurePreserving
        ((measurePreserving_eval (fun _ : Σ l : Fin (t + 1), Fin (n l) => gaussianReal 0 _) i).comp
          ((measurePreserving_eval (fun _ : Fin (n (t + 1)) =>
            Measure.pi fun _ : Σ l : Fin (t + 1), Fin (n l) => gaussianReal 0 _) j).comp
            measurePreserving_fst))
    have hb : MemLp (fun w : LayerParams (Σ l : Fin (t + 1), Fin (n l)) (Fin (n (t + 1))) =>
        w.2 j) q ν := by
      rw [hν]
      exact (memLp_id_gaussianReal' q hq).comp_measurePreserving
        ((measurePreserving_eval (fun _ : Fin (n (t + 1)) => gaussianReal 0 _) j).comp
          measurePreserving_snd)
    have hsum : MemLp (fun p : ((l : ℕ) → A → Fin (n l) → ℝ) × LayerParams _ _ =>
        (∑ i, p.2.1 j i * skipFeatures v n t p.1 x i) + p.2.2 j) q
        ((skipLinearLaw Cw v n D t).prod ν) := by
      refine (memLp_finsetSum _ fun i _ => ?_).add (hb.comp_snd _)
      have hz : MemLp (fun z => skipFeatures v n t z x i) q (skipLinearLaw Cw v n D t) :=
        (ih i.1 x i.2).const_mul _
      exact MemLp.ae_eq (.of_forall fun p => mul_comm _ _) (hz.mul_prod (hw i))
    refine hsum.ae_eq (.of_forall fun p => ?_)
    simp only [Function.comp_apply, Function.update_self]
    rfl

/-- The kernel entries of every layer have fourth moments. -/
lemma memLp_normalizedGram_skipLinearLaw (t l : ℕ) (a b : A) :
    MemLp (fun z => normalizedGram (z l) a b) 4 (skipLinearLaw Cw v n D t) := by
  have h8 : ∀ (e : A) (i : Fin (n l)),
      MemLp (fun z : (l : ℕ) → A → Fin (n l) → ℝ => z l e i) 8 (skipLinearLaw Cw v n D t) :=
    fun e i => memLp_skipLinearLaw Cw n D t l e i (by simp)
  have : ENNReal.HolderTriple 8 8 4 := by
    simpa only [show (2 : ℝ≥0∞) * 4 = 8 by norm_num] using ENNReal.holderTriple_two_mul 4
  simp only [normalizedGram_def, div_eq_inv_mul _ ((Fintype.card _ : ℕ) : ℝ)]
  exact (memLp_finsetSum _ fun i _ => (h8 a i).fun_mul (h8 b i)).const_mul _

/-- **Conditioning on the earlier layers.** -/
lemma integral_skipLinearLaw_succ (t : ℕ) {F : ((l : ℕ) → A → Fin (n l) → ℝ) → ℝ}
    (hF : Measurable F) (hFi : Integrable F (skipLinearLaw Cw v n D (t + 1))) :
    let ν := fun z => (layerGaussianInit (⟨0, Cw⟩ : InitHyperparams)
      (Σ l : Fin (t + 1), Fin (n l)) (Fin (n (t + 1)))).map
        (fun q e => (DenseLayer.ofParams q).preactivation (skipFeatures v n t z e))
    Integrable (fun z => ∫ y, F (Function.update z (t + 1) y) ∂ν z) (skipLinearLaw Cw v n D t) ∧
      ∫ z, F z ∂skipLinearLaw Cw v n D (t + 1)
        = ∫ z, ∫ y, F (Function.update z (t + 1) y) ∂ν z ∂skipLinearLaw Cw v n D t := by
  intro ν
  have hm := measurable_skipLayer (A := A) (v := v) n t
  have hy : ∀ z : (l : ℕ) → A → Fin (n l) → ℝ, Measurable fun q : LayerParams
      (Σ l : Fin (t + 1), Fin (n l)) (Fin (n (t + 1))) =>
      fun e => (DenseLayer.ofParams q).preactivation (skipFeatures v n t z e) := fun z =>
    Measurable.of_eval fun _ => DenseLayer.measurable_preactivation.comp
      (measurable_id.prodMk measurable_const)
  have hin : ∀ z : (l : ℕ) → A → Fin (n l) → ℝ, ∫ y, F (Function.update z (t + 1) y) ∂ν z
      = ∫ q, F (Function.update z (t + 1)
          fun e => (DenseLayer.ofParams q).preactivation (skipFeatures v n t z e))
        ∂layerGaussianInit (⟨0, Cw⟩ : InitHyperparams) (Σ l : Fin (t + 1), Fin (n l))
          (Fin (n (t + 1))) := fun z =>
    integral_map (hy z).aemeasurable
      (hF.comp (measurable_update (f := z) (a := t + 1))).aestronglyMeasurable
  rw [skipLinearLaw] at hFi ⊢
  have hi := (integrable_map_measure hF.aestronglyMeasurable hm.aemeasurable).1 hFi
  simp only [hin]
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [integral_map hm.aemeasurable hF.aestronglyMeasurable]
  exact integral_prod _ hi

/-- A function of the layers up to `t` has the same mean after one more layer. -/
private lemma integral_skipLinearLaw_succ_of_update (t : ℕ)
    {F : ((l : ℕ) → A → Fin (n l) → ℝ) → ℝ} (hF : Measurable F)
    (hFi : Integrable F (skipLinearLaw Cw v n D (t + 1)))
    (h : ∀ z y, F (Function.update z (t + 1) y) = F z) :
    ∫ z, F z ∂skipLinearLaw Cw v n D (t + 1) = ∫ z, F z ∂skipLinearLaw Cw v n D t := by
  have hν : ∀ z : (l : ℕ) → A → Fin (n l) → ℝ, IsProbabilityMeasure
      ((layerGaussianInit (⟨0, Cw⟩ : InitHyperparams) (Σ l : Fin (t + 1), Fin (n l))
        (Fin (n (t + 1)))).map
          (fun q e => (DenseLayer.ofParams q).preactivation (skipFeatures v n t z e))) := fun z =>
    (Measure.isProbabilityMeasure_map_iff (Measurable.of_eval fun _ =>
      DenseLayer.measurable_preactivation.comp
        (measurable_id.prodMk measurable_const)).aemeasurable).2 inferInstance
  rw [(integral_skipLinearLaw_succ Cw n D t hF hFi).2]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have := hν z
  simp only [h, integral_const, probReal_univ, one_smul]

/-- A new layer does not change the mean of a function of one of the earlier kernels and another
one. -/
lemma integral_kernel_pair_succ (t : ℕ) {l l' : ℕ} (hl : l ≤ t) (hl' : l' ≤ t)
    (a b c d : A) (φ ψ : ℝ → ℝ) (hφ : Measurable φ) (hψ : Measurable ψ)
    (hi : Integrable (fun z => φ (normalizedGram (z l) a b) * ψ (normalizedGram (z l') c d))
      (skipLinearLaw Cw v n D (t + 1))) :
    ∫ z, φ (normalizedGram (z l) a b) * ψ (normalizedGram (z l') c d)
        ∂skipLinearLaw Cw v n D (t + 1)
      = ∫ z, φ (normalizedGram (z l) a b) * ψ (normalizedGram (z l') c d)
        ∂skipLinearLaw Cw v n D t :=
  integral_skipLinearLaw_succ_of_update Cw n D t
    (F := fun z => φ (normalizedGram (z l) a b) * ψ (normalizedGram (z l') c d)) (by fun_prop) hi
    fun z y => by
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

variable {k : ℕ → ℝ}

/-- **The mean kernel of every layer** is a multiple of the input kernel. -/
theorem integral_normalizedGram_skipLinearLaw (hv : ∀ t l, 0 ≤ v t l) (hn : ∀ l, 0 < n l)
    (hk0 : k 0 = 1) (hk : ∀ t, k (t + 1) = Cw * ∑ l ∈ range (t + 1), v t l * k l) (t : ℕ)
    {l : ℕ} (hl : l ≤ t) (a b : A) :
    ∫ z, normalizedGram (z l) a b ∂skipLinearLaw Cw v n D t = k l * normalizedGram D a b := by
  induction t generalizing l a b with
  | zero =>
    obtain rfl := Nat.le_zero.1 hl
    rw [skipLinearLaw, integral_dirac' _ _ (by
      exact Measurable.stronglyMeasurable (by fun_prop)), Function.update_self, hk0, one_mul]
  | succ t ih =>
    have hi : ∀ t l, Integrable (fun z => normalizedGram (z l) a b) (skipLinearLaw Cw v n D t) :=
      fun t l => (memLp_normalizedGram_skipLinearLaw Cw n D t l a b).integrable (by norm_num)
    have hm : Measurable fun z : (l : ℕ) → A → Fin (n l) → ℝ => normalizedGram (z l) a b := by
      fun_prop
    rcases Nat.le_succ_iff.1 hl with hl | rfl
    · rw [integral_skipLinearLaw_succ_of_update Cw n D t hm (hi _ _) fun z y => by
        rw [Function.update_of_ne (by omega)]]
      exact ih hl a b
    rw [(integral_skipLinearLaw_succ Cw n D t hm (hi _ _)).2]
    simp only [Function.update_self, (integral_normalizedGram_layer Cw
      (skipFeatures v n t _) (hn (t + 1)) a b a b).1, normalizedGram_skipFeatures n hv hn]
    rw [integral_const_mul, integral_finsetSum _ fun l _ => (hi t l).const_mul _, hk, mul_assoc,
      sum_mul]
    refine congrArg _ (sum_congr rfl fun l hl => ?_)
    rw [integral_const_mul, ih (Nat.lt_succ_iff.1 (mem_range.1 hl)), mul_assoc]

lemma integrable_pow_four_sub (t l : ℕ) (a b : A) (c : ℝ) :
    Integrable (fun z => (normalizedGram (z l) a b - c) ^ 4) (skipLinearLaw Cw v n D t) :=
  (((memLp_normalizedGram_skipLinearLaw Cw n D t l a b).sub
    (memLp_const c)).integrable_norm_pow four_ne_zero).congr
      (.of_forall fun z => by simp [Even.pow_abs (show Even 4 by decide)])

/-- The fourth moment of a weighted sum of centred kernels, and of the weighted sum itself. -/
private lemma integral_sum_kernel_pow_four_le (hv : ∀ t l, 0 ≤ v t l) (t : ℕ) (a b : A)
    (μ : ℕ → ℝ) {B : ℝ}
    (hB : ∀ l ≤ t, ∫ z, (normalizedGram (z l) a b - μ l) ^ 4 ∂skipLinearLaw Cw v n D t ≤ B) :
    let V := ∑ l ∈ range (t + 1), v t l
    let δ := fun (z : (l : ℕ) → A → Fin (n l) → ℝ) => ∑ l ∈ range (t + 1),
      v t l * (normalizedGram (z l) a b - μ l)
    Integrable (fun z => δ z ^ 4) (skipLinearLaw Cw v n D t) ∧
      ∫ z, δ z ^ 4 ∂skipLinearLaw Cw v n D t ≤ V ^ 4 * B := by
  intro V δ
  have hV : 0 ≤ V := sum_nonneg fun l _ => hv t l
  have hsum : Integrable (fun z => V ^ 3 * ∑ l ∈ range (t + 1),
      v t l * (normalizedGram (z l) a b - μ l) ^ 4) (skipLinearLaw Cw v n D t) :=
    (integrable_finsetSum _ fun l _ =>
      (integrable_pow_four_sub Cw n D t l a b (μ l)).const_mul _).const_mul _
  have hle : ∀ z, δ z ^ 4 ≤ V ^ 3 * ∑ l ∈ range (t + 1),
      v t l * (normalizedGram (z l) a b - μ l) ^ 4 := fun z =>
    Finset.sum_mul_pow_four_le (fun l _ => hv t l) _
  have h4 : MemLp δ 4 (skipLinearLaw Cw v n D t) := memLp_finsetSum _ fun l _ =>
    ((memLp_normalizedGram_skipLinearLaw Cw n D t l a b).sub (memLp_const _)).const_mul _
  have hi : Integrable (fun z => δ z ^ 4) (skipLinearLaw Cw v n D t) :=
    (h4.integrable_norm_pow four_ne_zero).congr
      (.of_forall fun z => by simp [Even.pow_abs (show Even 4 by decide)])
  refine ⟨hi, (integral_mono hi hsum hle).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun l _ =>
    (integrable_pow_four_sub Cw n D t l a b (μ l)).const_mul _]
  have h : ∑ l ∈ range (t + 1), ∫ z, v t l * (normalizedGram (z l) a b - μ l) ^ 4
      ∂skipLinearLaw Cw v n D t ≤ V * B := by
    rw [sum_mul]
    refine sum_le_sum fun l hl => ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hB l (Nat.lt_succ_iff.1 (mem_range.1 hl))) (hv t l)
  exact (mul_le_mul_of_nonneg_left h (pow_nonneg hV 3)).trans_eq (by ring)

/-- The fourth moment of a diagonal entry of the input kernel of a new layer. -/
private lemma integral_mix_diag_pow_four_le (hv : ∀ t l, 0 ≤ v t l) (t : ℕ) (e : A) (μ : ℕ → ℝ)
    {B : ℝ}
    (hB : ∀ l ≤ t, ∫ z, (normalizedGram (z l) e e - μ l) ^ 4 ∂skipLinearLaw Cw v n D t ≤ B) :
    let V := ∑ l ∈ range (t + 1), v t l
    let H := fun (z : (l : ℕ) → A → Fin (n l) → ℝ) =>
      ∑ l ∈ range (t + 1), v t l * normalizedGram (z l) e e
    Integrable (fun z => (Cw * H z) ^ 4) (skipLinearLaw Cw v n D t) ∧
      ∫ z, (Cw * H z) ^ 4 ∂skipLinearLaw Cw v n D t
        ≤ (Cw : ℝ) ^ 4 * (8 * (V ^ 4 * B + (∑ l ∈ range (t + 1), v t l * μ l) ^ 4)) := by
  intro V H
  set c := ∑ l ∈ range (t + 1), v t l * μ l
  set δ := fun (z : (l : ℕ) → A → Fin (n l) → ℝ) =>
    ∑ l ∈ range (t + 1), v t l * (normalizedGram (z l) e e - μ l)
  have hδ := integral_sum_kernel_pow_four_le Cw n D hv t e e μ hB
  have hsplit : ∀ z, H z = δ z + c := fun z => by
    simp only [H, δ, c, ← sum_add_distrib]
    exact sum_congr rfl fun l _ => by ring
  have h4 : MemLp H 4 (skipLinearLaw Cw v n D t) := memLp_finsetSum _ fun l _ =>
    (memLp_normalizedGram_skipLinearLaw Cw n D t l e e).const_mul _
  have hi : Integrable (fun z => (Cw * H z) ^ 4) (skipLinearLaw Cw v n D t) :=
    ((h4.const_mul (Cw : ℝ)).integrable_norm_pow four_ne_zero).congr
      (.of_forall fun z => by simp [mul_pow, Even.pow_abs (show Even 4 by decide)])
  have hr : Integrable (fun z => (Cw : ℝ) ^ 4 * (8 * (δ z ^ 4 + c ^ 4)))
      (skipLinearLaw Cw v n D t) := ((hδ.1.add (integrable_const _)).const_mul _).const_mul _
  refine ⟨hi, (integral_mono hi hr fun z => ?_).trans ?_⟩
  · simp only [mul_pow, hsplit]
    exact mul_le_mul_of_nonneg_left ((show Even 4 by decide).add_pow_le.trans_eq (by norm_num))
      (by positivity)
  rw [integral_const_mul, integral_const_mul, integral_add hδ.1 (integrable_const _),
    integral_const, probReal_univ, one_smul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hδ.2 le_rfl)
    (by norm_num)) (by positivity)

/-- The fourth moment of a new layer about its mean, given the earlier layers. -/
private lemma integral_layer_sub_pow_four_le (hv : ∀ t l, 0 ≤ v t l) (hn : ∀ l, 0 < n l)
    (hk : ∀ t, k (t + 1) = Cw * ∑ l ∈ range (t + 1), v t l * k l) (t : ℕ) (a b : A)
    (z : (l : ℕ) → A → Fin (n l) → ℝ) :
    let H := fun p q : A => ∑ l ∈ range (t + 1), v t l * normalizedGram (z l) p q
    let δ := ∑ l ∈ range (t + 1), v t l * (normalizedGram (z l) a b - k l * normalizedGram D a b)
    ∫ y, (normalizedGram y a b - k (t + 1) * normalizedGram D a b) ^ 4
        ∂(layerGaussianInit (⟨0, Cw⟩ : InitHyperparams) (Σ l : Fin (t + 1), Fin (n l))
          (Fin (n (t + 1)))).map
            (fun q e => (DenseLayer.ofParams q).preactivation (skipFeatures v n t z e))
      ≤ 8 * (27136 * ((Cw * H a a) ^ 4 + (Cw * H b b) ^ 4) / (n (t + 1) : ℝ) ^ 2
          + (Cw : ℝ) ^ 4 * δ ^ 4) := by
  intro H δ
  set G := normalizedGram D
  set ν := (layerGaussianInit (⟨0, Cw⟩ : InitHyperparams) (Σ l : Fin (t + 1), Fin (n l))
    (Fin (n (t + 1)))).map
      (fun q e => (DenseLayer.ofParams q).preactivation (skipFeatures v n t z e))
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (Measurable.of_eval fun _ => DenseLayer.measurable_preactivation.comp
      (measurable_id.prodMk measurable_const)).aemeasurable).2 inferInstance
  have h := integral_normalizedGram_layer_pow_four_le Cw (skipFeatures v n t z) (hn (t + 1)) a b
  simp only [normalizedGram_skipFeatures n hv hn] at h
  have hsplit : ∀ y : A → Fin (n (t + 1)) → ℝ, normalizedGram y a b - k (t + 1) * G a b
      = (normalizedGram y a b - Cw * H a b) + Cw * δ := fun y => by
    have : k (t + 1) * G a b = Cw * H a b - Cw * δ := by
      simp only [hk, H, δ, G, ← mul_sub, ← sum_sub_distrib, mul_assoc, sum_mul]
      exact congrArg _ (sum_congr rfl fun l _ => by ring)
    rw [this]
    ring
  have hX : Integrable (fun y : A → Fin (n (t + 1)) → ℝ =>
      (normalizedGram y a b - Cw * H a b) ^ 4) ν :=
    (((memLp_normalizedGram_layer Cw (skipFeatures v n t z) a b).sub
      (memLp_const (Cw * H a b))).integrable_norm_pow four_ne_zero).congr
        (.of_forall fun y => by simp [Even.pow_abs (show Even 4 by decide)])
  simp only [hsplit]
  refine (integral_mono_of_nonneg (.of_forall fun y => Even.pow_nonneg (by decide) _)
    ((hX.add (integrable_const ((Cw * δ) ^ 4))).const_mul 8)
    (.of_forall fun y => (show Even 4 by decide).add_pow_le.trans_eq (by norm_num))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add hX (integrable_const _), integral_const, probReal_univ,
    one_smul, mul_pow (Cw : ℝ)]
  exact mul_le_mul_of_nonneg_left (add_le_add h le_rfl) (by norm_num)

/-- One step of the concentration of the kernels. -/
private lemma integral_sub_pow_four_skipLinearLaw_succ_le (hv : ∀ t l, 0 ≤ v t l)
    (hn : ∀ l, 0 < n l) (hk : ∀ t, k (t + 1) = Cw * ∑ l ∈ range (t + 1), v t l * k l) (t : ℕ)
    (a b : A) {B : ℝ} {m : ℕ} (hm0 : 0 < m) (hm : m ≤ n (t + 1)) (hB0 : 0 ≤ B)
    (hB : ∀ p ∈ [(a, b), (a, a), (b, b)], ∀ l ≤ t,
      ∫ z, (normalizedGram (z l) p.1 p.2 - k l * normalizedGram D p.1 p.2) ^ 4
        ∂skipLinearLaw Cw v n D t ≤ B / m ^ 2) :
    let V := ∑ l ∈ range (t + 1), v t l
    let P := fun e => (Cw : ℝ) ^ 4 * (8 * (V ^ 4 * B
      + (∑ l ∈ range (t + 1), v t l * (k l * normalizedGram D e e)) ^ 4))
    ∫ z, (normalizedGram (z (t + 1)) a b - k (t + 1) * normalizedGram D a b) ^ 4
        ∂skipLinearLaw Cw v n D (t + 1)
      ≤ 8 * (27136 * (P a + P b) + (Cw : ℝ) ^ 4 * (V ^ 4 * B)) / m ^ 2 := by
  intro V P
  set μ := skipLinearLaw Cw v n D t
  set G := normalizedGram D
  set H := fun (z : (l : ℕ) → A → Fin (n l) → ℝ) (p q : A) =>
    ∑ l ∈ range (t + 1), v t l * normalizedGram (z l) p q
  set δ := fun (z : (l : ℕ) → A → Fin (n l) → ℝ) (p q : A) =>
    ∑ l ∈ range (t + 1), v t l * (normalizedGram (z l) p q - k l * G p q)
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm0
  have hBm : B / (m : ℝ) ^ 2 ≤ B :=
    div_le_self hB0 (one_le_pow₀ (Nat.one_le_cast.2 hm0))
  have hδ : ∀ p ∈ [(a, b), (a, a), (b, b)], Integrable (fun z => δ z p.1 p.2 ^ 4) μ ∧
      ∫ z, δ z p.1 p.2 ^ 4 ∂μ ≤ V ^ 4 * (B / m ^ 2) := fun p hp =>
    integral_sum_kernel_pow_four_le Cw n D hv t p.1 p.2 (fun l => k l * G p.1 p.2) (hB p hp)
  have hH : ∀ e, (e, e) ∈ [(a, b), (a, a), (b, b)] →
      Integrable (fun z => (Cw * H z e e) ^ 4) μ ∧ ∫ z, (Cw * H z e e) ^ 4 ∂μ ≤ P e := by
    intro e he
    have h := integral_mix_diag_pow_four_le Cw n D hv t e (fun l => k l * G e e)
      fun l hl => (hB _ he l hl).trans hBm
    exact h
  set F := fun z : (l : ℕ) → A → Fin (n l) → ℝ => (normalizedGram (z (t + 1)) a b
    - k (t + 1) * G a b) ^ 4
  have hF : Measurable F := by fun_prop
  have hFi : Integrable F (skipLinearLaw Cw v n D (t + 1)) :=
    integrable_pow_four_sub Cw n D _ _ a b _
  obtain ⟨hIi, hI⟩ := integral_skipLinearLaw_succ Cw n D t hF hFi
  rw [hI]
  obtain ⟨ha, hb⟩ := And.intro (hH a (by simp)) (hH b (by simp))
  have hab := hδ (a, b) (by simp)
  have hbound : Integrable (fun z => 8 * (27136 * (((Cw * H z a a) ^ 4 + (Cw * H z b b) ^ 4))
      / (n (t + 1) : ℝ) ^ 2 + (Cw : ℝ) ^ 4 * δ z a b ^ 4)) μ :=
    ((((ha.1.add hb.1).const_mul _).div_const _).add (hab.1.const_mul _)).const_mul _
  refine (integral_mono hIi hbound fun z => ?_).trans ?_
  · simpa only [F, Function.update_self] using
      integral_layer_sub_pow_four_le Cw n D hv hn hk t a b z
  have hmn : (m : ℝ) ^ 2 ≤ (n (t + 1) : ℝ) ^ 2 :=
    pow_le_pow_left₀ hm'.le (Nat.cast_le.2 hm) 2
  have hP : 0 ≤ 27136 * (P a + P b) := mul_nonneg (by norm_num)
    (add_nonneg ((integral_nonneg fun z => Even.pow_nonneg (by decide) _).trans ha.2)
      ((integral_nonneg fun z => Even.pow_nonneg (by decide) _).trans hb.2))
  have e1 : ∫ z, 27136 * ((Cw * H z a a) ^ 4 + (Cw * H z b b) ^ 4) / (n (t + 1) : ℝ) ^ 2 ∂μ
      = 27136 * (∫ z, (Cw * H z a a) ^ 4 ∂μ + ∫ z, (Cw * H z b b) ^ 4 ∂μ)
        / (n (t + 1) : ℝ) ^ 2 := by
    rw [integral_div, integral_const_mul, integral_add ha.1 hb.1]
  rw [integral_const_mul, integral_add (by exact ((ha.1.add hb.1).const_mul _).div_const _)
    (hab.1.const_mul _), e1, integral_const_mul, mul_div_assoc (8 : ℝ), add_div]
  have h1 := div_le_div₀ hP (mul_le_mul_of_nonneg_left (add_le_add ha.2 hb.2)
    (show (0 : ℝ) ≤ 27136 by norm_num)) (pow_pos hm' 2) hmn
  have h2 := mul_le_mul_of_nonneg_left hab.2 (show (0 : ℝ) ≤ (Cw : ℝ) ^ 4 by positivity)
  rw [← mul_div_assoc, ← mul_div_assoc] at h2
  exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) (show (0 : ℝ) ≤ 8 by norm_num)

/-- **Concentration of the kernels of every layer**, uniformly in the widths. -/
theorem exists_integral_sub_pow_four_skipLinearLaw_le (hv : ∀ t l, 0 ≤ v t l)
    (hk0 : k 0 = 1) (hk : ∀ t, k (t + 1) = Cw * ∑ l ∈ range (t + 1), v t l * k l)
    (G : Matrix A A ℝ) (t : ℕ) (a b : A) :
    ∃ B : ℝ, ∀ (n : ℕ → ℕ) (D : A → Fin (n 0) → ℝ), (∀ l, 0 < n l) → normalizedGram D = G →
      ∀ m : ℕ, 0 < m → (∀ l, m ≤ n l) → ∀ l ≤ t,
        ∫ z, (normalizedGram (z l) a b - k l * G a b) ^ 4 ∂skipLinearLaw Cw v n D t
          ≤ B / m ^ 2 := by
  induction t generalizing a b with
  | zero =>
    refine ⟨0, fun n D _ hG m _ _ l hl => le_of_eq ?_⟩
    obtain rfl := Nat.le_zero.1 hl
    have hF : Measurable fun z : (l : ℕ) → A → Fin (n l) → ℝ =>
        (normalizedGram (z 0) a b - k 0 * G a b) ^ 4 := by fun_prop
    rw [skipLinearLaw, integral_dirac' _ _ hF.stronglyMeasurable, Function.update_self, hG, hk0,
      one_mul, sub_self, zero_pow four_ne_zero, zero_div]
  | succ t ih =>
    obtain ⟨B₁, h₁⟩ := ih a b
    obtain ⟨B₂, h₂⟩ := ih a a
    obtain ⟨B₃, h₃⟩ := ih b b
    set B := max (max B₁ 0) (max B₂ B₃)
    have hB0 : 0 ≤ B := (le_max_right B₁ 0).trans (le_max_left _ _)
    set V := ∑ l ∈ range (t + 1), v t l
    set P := fun e => (Cw : ℝ) ^ 4 * (8 * (V ^ 4 * B
      + (∑ l ∈ range (t + 1), v t l * (k l * G e e)) ^ 4))
    refine ⟨max B (8 * (27136 * (P a + P b) + (Cw : ℝ) ^ 4 * (V ^ 4 * B))),
      fun n D hn hG m hm0 hm l hl => ?_⟩
    have hmono : ∀ {x y : ℝ}, x ≤ y → x / (m : ℝ) ^ 2 ≤ y / (m : ℝ) ^ 2 := fun h =>
      div_le_div_of_nonneg_right h (by positivity)
    have hih : ∀ p ∈ [(a, b), (a, a), (b, b)], ∀ l ≤ t,
        ∫ z, (normalizedGram (z l) p.1 p.2 - k l * normalizedGram D p.1 p.2) ^ 4
          ∂skipLinearLaw Cw v n D t ≤ B / m ^ 2 := by
      intro p hp l hl
      rw [hG]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact (h₁ n D hn hG m hm0 hm l hl).trans
          (hmono ((le_max_left B₁ 0).trans (le_max_left _ _)))
      · exact (h₂ n D hn hG m hm0 hm l hl).trans
          (hmono ((le_max_left B₂ B₃).trans (le_max_right _ _)))
      · exact (h₃ n D hn hG m hm0 hm l hl).trans
          (hmono ((le_max_right B₂ B₃).trans (le_max_right _ _)))
    rcases Nat.le_succ_iff.1 hl with hl | rfl
    · have hF : Measurable fun z : (l : ℕ) → A → Fin (n l) → ℝ =>
          (normalizedGram (z l) a b - k l * G a b) ^ 4 := by fun_prop
      rw [integral_skipLinearLaw_succ_of_update Cw n D t hF
        (integrable_pow_four_sub Cw n D _ _ a b _) fun z y => by
          rw [Function.update_of_ne (by omega)]]
      have h := hih (a, b) (by simp) l hl
      rw [hG] at h
      exact h.trans (hmono (le_max_left _ _))
    · have h := integral_sub_pow_four_skipLinearLaw_succ_le Cw n D hv hn hk t a b hm0 (hm _) hB0
        hih
      simp only [hG] at h
      exact h.trans (hmono (le_max_right _ _))

end NeuralNetwork.DeepLinear
