/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.NormalizedGram
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Interpolation.ActivationCovariance
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentAverageFourthMoment
import LeanMachineLearning.Optimization.Renormalization.DeepLinear.GaussianLayer
public import LeanMachineLearning.Optimization.Renormalization.Initialization
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# The feature kernel of a deep network concentrates at rate `width⁻²` in fourth moment

For a fully connected network with Gaussian weights and biases and an activation `φ` with
`|φ|, |φ'|, |φ''| ≤ B`, the empirical kernel of the features at any depth is within `B_ℓ / m²` of
the infinite width kernel in fourth moment, where `m` is a lower bound for the widths.

Conditionally on a layer, the units of the next one are independent Gaussian vectors with the
covariance given by the current kernel. The new kernel is therefore an average of independent
bounded variables around a function of the old one, and that function is Lipschitz.

## Main results

* `NeuralNetwork.integral_featureLaw_succ`: the conditional law of a layer.
* `NeuralNetwork.exists_integral_featureKernel_sub_pow_four_le`: the rate at every depth.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open Matrix (normalizedGram)
open scoped NNReal ENNReal

namespace NeuralNetwork

variable {A : Type*}

/-- The law of the post-activations of layer `ℓ` of a fully connected network on the batch `D`;
layer `0` is the input. -/
@[expose] noncomputable def featureLaw (φ : ℝ → ℝ) (p : InitHyperparams) (n : ℕ → ℕ)
    (D : A → Fin (n 0) → ℝ) : (ℓ : ℕ) → Measure (A → Fin (n ℓ) → ℝ)
  | 0 => .dirac D
  | ℓ + 1 => ((featureLaw φ p n D ℓ).prod
      (layerGaussianInit p (Fin (n ℓ)) (Fin (n (ℓ + 1))))).map
        fun q a j => φ ((DenseLayer.ofParams q.2).preactivation (q.1 a) j)

variable {φ : ℝ → ℝ} (p : InitHyperparams) (n : ℕ → ℕ) (D : A → Fin (n 0) → ℝ)

private lemma measurable_featureLayer (hφ : Measurable φ) (ℓ : ℕ) :
    Measurable fun (q : (A → Fin (n ℓ) → ℝ) × LayerParams (Fin (n ℓ)) (Fin (n (ℓ + 1)))) a j =>
      φ ((DenseLayer.ofParams q.2).preactivation (q.1 a) j) := by
  refine Measurable.of_eval fun a => Measurable.of_eval fun j => hφ.comp ?_
  exact (measurable_pi_apply j).comp (DenseLayer.measurable_preactivation.comp
    (measurable_snd.prodMk (Measurable.of_eval fun i => by fun_prop)))

theorem isProbabilityMeasure_featureLaw (hφ : Measurable φ) (ℓ : ℕ) :
    IsProbabilityMeasure (featureLaw φ p n D ℓ) := by
  induction ℓ with
  | zero => exact Measure.dirac.isProbabilityMeasure
  | succ ℓ ih =>
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_featureLayer n hφ ℓ).aemeasurable).2 inferInstance

/-- The covariance of a unit of the next layer, given the kernel `K` of the current one. -/
theorem posSemidef_bias_add_weight {K : Matrix A A ℝ} (hK : K.PosSemidef) :
    (Matrix.of fun a b => (p.biasVariance : ℝ) + p.weightVariance * K a b).PosSemidef := by
  have h1 : (Matrix.of fun _ _ : A => (1 : ℝ)).PosSemidef := by
    have h := posSemidef_vecMulVec_self_star (fun _ : A => (1 : ℝ))
    have e : vecMulVec (fun _ : A => (1 : ℝ)) (star fun _ : A => (1 : ℝ))
        = Matrix.of fun _ _ => 1 := by
      ext a b
      simp [vecMulVec_apply]
    rwa [e] at h
  have e : (Matrix.of fun a b => (p.biasVariance : ℝ) + p.weightVariance * K a b)
      = (p.biasVariance : ℝ) • (Matrix.of fun _ _ : A => (1 : ℝ))
        + (p.weightVariance : ℝ) • K := by
    ext a b
    simp
  rw [e]
  exact (h1.smul p.biasVariance.coe_nonneg).add (hK.smul p.weightVariance.coe_nonneg)

variable [Fintype A] [DecidableEq A]

omit [Fintype A] [DecidableEq A] in
/-- The kernel error of bounded features is bounded. -/
private lemma abs_normalizedGram_sub_pow_le {B : ℝ} (h0 : ∀ x, |φ x| ≤ B) {N : ℕ}
    (h : A → Fin N → ℝ) (a b : A) (c : ℝ) :
    |(normalizedGram (fun a j => φ (h a j)) a b - c) ^ 4| ≤ (B ^ 2 + |c|) ^ 4 := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (h0 0)
  rw [abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add ?_ le_rfl)) 4
  rw [normalizedGram_apply, abs_div, Nat.abs_cast]
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (by positivity)
    ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ (B ^ 2) fun j _ => ?_).trans_eq ?_
  · rw [abs_mul, sq]
    exact mul_le_mul (h0 _) (h0 _) (abs_nonneg _) hB
  · rw [Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- **The conditional law of a layer**: given the features `x`, the units of the next layer are
independent centred Gaussian vectors with covariance `C_b + C_w K(x)`, with `φ` applied. -/
theorem integral_featureLaw_succ (hφ : Measurable φ) (ℓ : ℕ)
    {g : (A → Fin (n (ℓ + 1)) → ℝ) → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ h : A → Fin (n (ℓ + 1)) → ℝ, |g fun a j => φ (h a j)| ≤ C) :
    ∫ z, g z ∂featureLaw φ p n D (ℓ + 1)
      = ∫ x, ∫ u, g (fun a j => φ (u j a))
          ∂(Measure.pi fun _ : Fin (n (ℓ + 1)) => multivariateGaussian 0 (Matrix.of fun a b =>
            (p.biasVariance : ℝ) + p.weightVariance * normalizedGram x a b))
          ∂featureLaw φ p n D ℓ := by
  have := isProbabilityMeasure_featureLaw p n D hφ ℓ
  have hm := measurable_featureLayer (A := A) n hφ ℓ
  rw [featureLaw, integral_map hm.aemeasurable hg.aestronglyMeasurable, integral_prod]
  swap
  · exact .of_bound (hg.comp hm).aestronglyMeasurable C (.of_forall fun q => hC fun a j =>
      (DenseLayer.ofParams q.2).preactivation (q.1 a) j)
  refine integral_congr_ae (.of_forall fun x => ?_)
  have hu : Measurable fun u : Fin (n (ℓ + 1)) → EuclideanSpace ℝ A =>
      fun (a : A) j => φ (u j a) := by fun_prop
  have h := map_preactivation_batch_layerGaussianInit (κ := Fin (n (ℓ + 1))) p x
  have e : (Matrix.of fun a b => (p.biasVariance : ℝ) + p.weightVariance * normalizedGram x a b)
      = fun a b => (p.biasVariance : ℝ) + p.weightVariance * normalizedGram x a b := rfl
  dsimp only
  rw [e, ← h]
  have hmap : Measurable fun (q : LayerParams (Fin (n ℓ)) (Fin (n (ℓ + 1)))) j =>
      WithLp.toLp 2 fun a => (DenseLayer.ofParams q).preactivation (x a) j := by
    refine Measurable.of_eval fun j => (WithLp.measurable_toLp 2 (A → ℝ)).comp
      (Measurable.of_eval fun a => (measurable_pi_apply j).comp ?_)
    exact DenseLayer.measurable_preactivation.comp
      (measurable_id.prodMk measurable_const)
  exact (integral_map hmap.aemeasurable (hg.comp hu).aestronglyMeasurable).symm

/-- The conditional law of a layer for lower integrals, with no boundedness condition. -/
theorem lintegral_featureLaw_succ (hφ : Measurable φ) (ℓ : ℕ)
    {g : (A → Fin (n (ℓ + 1)) → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z ∂featureLaw φ p n D (ℓ + 1)
      = ∫⁻ x, ∫⁻ u, g (fun a j => φ (u j a))
          ∂(Measure.pi fun _ : Fin (n (ℓ + 1)) => multivariateGaussian 0 (Matrix.of fun a b =>
            (p.biasVariance : ℝ) + p.weightVariance * normalizedGram x a b))
          ∂featureLaw φ p n D ℓ := by
  have hm := measurable_featureLayer (A := A) n hφ ℓ
  have hgm : AEMeasurable (fun q => g fun a j =>
      φ ((DenseLayer.ofParams q.2).preactivation (q.1 a) j)) ((featureLaw φ p n D ℓ).prod
        (layerGaussianInit p (Fin (n ℓ)) (Fin (n (ℓ + 1))))) := (hg.comp hm).aemeasurable
  rw [featureLaw, lintegral_map hg hm]
  refine (lintegral_prod _ hgm).trans ?_
  refine lintegral_congr fun x => ?_
  have hu : Measurable fun u : Fin (n (ℓ + 1)) → EuclideanSpace ℝ A =>
      fun (a : A) j => φ (u j a) := by fun_prop
  have h := map_preactivation_batch_layerGaussianInit (κ := Fin (n (ℓ + 1))) p x
  have e : (Matrix.of fun a b => (p.biasVariance : ℝ) + p.weightVariance * normalizedGram x a b)
      = fun a b => (p.biasVariance : ℝ) + p.weightVariance * normalizedGram x a b := rfl
  rw [e, ← h]
  have hmap : Measurable fun (q : LayerParams (Fin (n ℓ)) (Fin (n (ℓ + 1)))) j =>
      WithLp.toLp 2 fun a => (DenseLayer.ofParams q).preactivation (x a) j := by
    refine Measurable.of_eval fun j => (WithLp.measurable_toLp 2 (A → ℝ)).comp
      (Measurable.of_eval fun a => (measurable_pi_apply j).comp ?_)
    exact DenseLayer.measurable_preactivation.comp
      (measurable_id.prodMk measurable_const)
  exact (lintegral_map (hg.comp hu) hmap).symm

omit [Fintype A] [DecidableEq A] in
/-- The fluctuation of an empirical kernel of bounded independent units around its mean. -/
private lemma integral_average_sub_pow_four_le (hφ : Measurable φ) {B : ℝ} (h0 : ∀ x, |φ x| ≤ B)
    {N : ℕ} (hN : 0 < N) (ν : Measure (EuclideanSpace ℝ A)) [IsProbabilityMeasure ν] (a b : A) :
    ∫ u, ((∑ j : Fin N, φ (u j a) * φ (u j b)) / (N : ℝ) - ∫ h, φ (h a) * φ (h b) ∂ν) ^ 4
        ∂(Measure.pi fun _ : Fin N => ν)
      ≤ 64 * (2 * B ^ 2) ^ 4 / (N : ℝ) ^ 2 := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (h0 0)
  set f : EuclideanSpace ℝ A → ℝ := fun h => φ (h a) * φ (h b) with hf
  have hfm : Measurable f := by fun_prop
  have hfb : ∀ h, |f h| ≤ B ^ 2 := fun h => by
    rw [hf, abs_mul, sq]
    exact mul_le_mul (h0 _) (h0 _) (abs_nonneg _) hB
  have hfL : MemLp f 4 ν :=
    .of_bound hfm.aestronglyMeasurable (B ^ 2) (.of_forall fun h => by simpa using hfb h)
  have hFb : |∫ h, f h ∂ν| ≤ B ^ 2 := by
    have := norm_integral_le_of_norm_le_const (μ := ν) (C := B ^ 2) (f := f)
      (.of_forall fun h => by simpa using hfb h)
    simpa using this
  have h4 : ∫ h, (f h - ∫ x, f x ∂ν) ^ 4 ∂ν ≤ (2 * B ^ 2) ^ 4 := by
    refine (integral_mono_of_nonneg
      (.of_forall fun h => Even.pow_nonneg (by decide) _) (integrable_const _)
      (.of_forall fun h => ?_)).trans_eq (by rw [integral_const, probReal_univ, one_smul])
    dsimp only
    rw [← Even.pow_abs (show Even 4 by decide)]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith [hfb h])) 4
  exact (integral_iid_average_sub_pow_four_le hfL hN).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by norm_num)) (sq_nonneg _))

omit [Fintype A] [DecidableEq A] in
/-- The kernel error of a layer is integrable: the features are bounded past the input. -/
private lemma integrable_featureKernel_sub_pow (hφ : Measurable φ) {B : ℝ}
    (h0 : ∀ x, |φ x| ≤ B) [Finite A] (ℓ : ℕ) (a b : A) (c : ℝ) :
    Integrable (fun z => (normalizedGram z a b - c) ^ 4) (featureLaw φ p n D ℓ) := by
  have hm : Measurable fun z : A → Fin (n ℓ) → ℝ => (normalizedGram z a b - c) ^ 4 :=
    ((measurable_normalizedGram_apply a b).sub_const c).pow_const 4
  cases ℓ with
  | zero => exact integrable_dirac (by simp)
  | succ ℓ =>
    have := isProbabilityMeasure_featureLaw p n D hφ (ℓ + 1)
    have hae : ∀ᵐ z ∂featureLaw φ p n D (ℓ + 1), ‖(normalizedGram z a b - c) ^ 4‖
        ≤ (B ^ 2 + |c|) ^ 4 := by
      rw [featureLaw, ae_map_iff (measurable_featureLayer n hφ ℓ).aemeasurable
        (measurableSet_le hm.norm measurable_const)]
      exact .of_forall fun q => abs_normalizedGram_sub_pow_le h0
        (fun a j => (DenseLayer.ofParams q.2).preactivation (q.1 a) j) a b c
    exact .of_bound hm.aestronglyMeasurable _ hae

/-- The infinite width kernels stay positive semidefinite. -/
private lemma posSemidef_kernel (hφ : Measurable φ) {B : ℝ} (h0 : ∀ x, |φ x| ≤ B)
    {k : ℕ → Matrix A A ℝ} (hk0 : (k 0).PosSemidef)
    (hk : ∀ ℓ a b, k (ℓ + 1) a b = ∫ h, φ (h a) * φ (h b) ∂multivariateGaussian 0
      (Matrix.of fun a b => (p.biasVariance : ℝ) + p.weightVariance * k ℓ a b)) (ℓ : ℕ) :
    (k ℓ).PosSemidef := by
  cases ℓ with
  | zero => exact hk0
  | succ ℓ =>
    set ν := multivariateGaussian 0
      (Matrix.of fun a b => (p.biasVariance : ℝ) + p.weightVariance * k ℓ a b)
    have hi : ∀ a b : A, Integrable (fun h : EuclideanSpace ℝ A => φ (h a) * φ (h b)) ν :=
      fun a b => .of_bound (by fun_prop) (B * B) (.of_forall fun h => by
        rw [norm_mul]
        exact mul_le_mul (h0 _) (h0 _) (norm_nonneg _) ((abs_nonneg _).trans (h0 0)))
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · exact IsHermitian.ext fun a b => by
        simp only [star_trivial, hk, mul_comm]
    have e : star x ⬝ᵥ (k (ℓ + 1)) *ᵥ x = ∫ h, (∑ a, x a * φ (h a)) ^ 2 ∂ν := by
      have hsq : ∀ h : EuclideanSpace ℝ A, (∑ a, x a * φ (h a)) ^ 2
          = ∑ a, ∑ b, x a * x b * (φ (h a) * φ (h b)) := fun h => by
        rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      simp_rw [hsq]
      rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hi a b).const_mul _]
      simp only [dotProduct, mulVec, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum _ fun b _ => (hi a b).const_mul _]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_const_mul, hk]
      ring
    rw [e]
    exact integral_nonneg fun h => sq_nonneg _

private lemma add_pow_four_le_eight (u v : ℝ) : (u + v) ^ 4 ≤ 8 * (u ^ 4 + v ^ 4) := by
  have h : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := fun a b => by
    nlinarith [sq_nonneg (a - b)]
  calc (u + v) ^ 4 = ((u + v) ^ 2) ^ 2 := by ring
    _ ≤ (2 * (u ^ 2 + v ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) (h u v) 2
    _ = 4 * (u ^ 2 + v ^ 2) ^ 2 := by ring
    _ ≤ 4 * (2 * ((u ^ 2) ^ 2 + (v ^ 2) ^ 2)) := by gcongr; exact h _ _
    _ = 8 * (u ^ 4 + v ^ 4) := by ring

/-- The conditional fourth moment of the next kernel error, given the current features. -/
private lemma integral_next_kernel_sub_pow_four_le (hφ : ContDiff ℝ 2 φ) {B : ℝ}
    (h0 : ∀ x, |φ x| ≤ B) (h1 : ∀ x, |deriv φ x| ≤ B) (h2 : ∀ x, |deriv (deriv φ) x| ≤ B)
    {S K : Matrix A A ℝ} (hS : S.PosSemidef) (hK : K.PosSemidef) {N : ℕ} (hN : 0 < N)
    (a b : A) :
    ∫ u, ((∑ j : Fin N, φ (u j a) * φ (u j b)) / (N : ℝ)
          - ∫ h, φ (h a) * φ (h b) ∂multivariateGaussian 0
            (Matrix.of fun a b => (p.biasVariance : ℝ) + p.weightVariance * K a b)) ^ 4
        ∂(Measure.pi fun _ : Fin N => multivariateGaussian 0
          (Matrix.of fun a b => (p.biasVariance : ℝ) + p.weightVariance * S a b))
      ≤ 8 * (64 * (2 * B ^ 2) ^ 4 / (N : ℝ) ^ 2 + (2 * B ^ 2 * p.weightVariance) ^ 4
        * (Fintype.card (A × A) : ℝ) ^ 3 * ∑ q : A × A, (S q.1 q.2 - K q.1 q.2) ^ 4) := by
  set MS := Matrix.of fun a b => (p.biasVariance : ℝ) + p.weightVariance * S a b with hMS
  set MK := Matrix.of fun a b => (p.biasVariance : ℝ) + p.weightVariance * K a b with hMK
  set ν := multivariateGaussian 0 MS
  set F := ∫ h, φ (h a) * φ (h b) ∂ν with hF
  set F' := ∫ h, φ (h a) * φ (h b) ∂multivariateGaussian 0 MK with hF'
  have hm := hφ.continuous.measurable
  have hlip : |F - F'| ≤ 2 * B ^ 2 * p.weightVariance * ∑ q : A × A, |S q.1 q.2 - K q.1 q.2| := by
    have e : ∀ l k, MS l k - MK l k = p.weightVariance * (S l k - K l k) := fun l k => by
      simp [hMS, hMK, mul_sub]
    refine (abs_integral_mul_comp_multivariateGaussian_sub_le hφ h0 h1 h2
      (posSemidef_bias_add_weight p hK) (posSemidef_bias_add_weight p hS) a b).trans ?_
    simp only [← hMS, ← hMK, e, abs_mul, NNReal.abs_eq]
    have hle : ∀ i j : A, |S i j - K i j| ≤ ∑ q : A × A, |S q.1 q.2 - K q.1 q.2| := fun i j =>
      Finset.single_le_sum (f := fun q : A × A => |S q.1 q.2 - K q.1 q.2|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ (i, j))
    have h := mul_le_mul_of_nonneg_left (add_le_add (hle a b)
      (div_le_div_of_nonneg_right (add_le_add (hle a a) (hle b b)) two_pos.le))
      (mul_nonneg (sq_nonneg B) p.weightVariance.coe_nonneg)
    refine le_of_eq_of_le (by ring) (h.trans_eq (by ring))
  have hpow : (F - F') ^ 4 ≤ (2 * B ^ 2 * p.weightVariance) ^ 4
      * (Fintype.card (A × A) : ℝ) ^ 3 * ∑ q : A × A, (S q.1 q.2 - K q.1 q.2) ^ 4 := by
    have h4 : ∀ x : ℝ, |x| ^ 4 = x ^ 4 := fun x => Even.pow_abs (by decide) x
    rw [← h4, mul_assoc]
    refine (pow_le_pow_left₀ (abs_nonneg _) hlip 4).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (pow_sum_le_card_mul_sum_pow (s := Finset.univ) (fun _ _ => abs_nonneg _) 3).trans_eq ?_
    simp [h4]
  have hfl := integral_average_sub_pow_four_le hm h0 hN ν a b
  have hi : Integrable (fun u : Fin N → EuclideanSpace ℝ A =>
      ((∑ j : Fin N, φ (u j a) * φ (u j b)) / (N : ℝ) - F) ^ 4)
      (Measure.pi fun _ : Fin N => ν) := by
    refine .of_bound (by fun_prop) (((N : ℝ) * (B * B) / N + |F|) ^ 4) (.of_forall fun u => ?_)
    rw [norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add ?_ le_rfl)) 4
    rw [norm_div, Real.norm_natCast]
    refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (Nat.cast_nonneg _)
    refine (Finset.sum_le_card_nsmul _ _ (B * B) fun j _ => ?_).trans_eq (by simp)
    rw [norm_mul]
    exact mul_le_mul (h0 _) (h0 _) (norm_nonneg _) ((abs_nonneg _).trans (h0 0))
  refine (integral_mono_of_nonneg (.of_forall fun u => by positivity)
    ((hi.add (integrable_const ((F - F') ^ 4))).const_mul 8) (.of_forall fun u => ?_)).trans ?_
  · have h := add_pow_four_le_eight
      ((∑ j : Fin N, φ (u j a) * φ (u j b)) / (N : ℝ) - F) (F - F')
    rwa [sub_add_sub_cancel] at h
  · simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add hi (integrable_const _), integral_const, probReal_univ,
      one_smul]
    exact mul_le_mul_of_nonneg_left (add_le_add hfl hpow) (by norm_num)

/-- **The feature kernel concentrates at every depth**: for `|φ|, |φ'|, |φ''| ≤ B` there is a
constant `C`, depending on the depth but not on the widths or the inputs, such that
`E (K⁽ˡ⁾_ab - k⁽ˡ⁾_ab)⁴ ≤ C / m²` when all widths are at least `m`. -/
theorem exists_integral_featureKernel_sub_pow_four_le (hφ : ContDiff ℝ 2 φ) {B : ℝ}
    (h0 : ∀ x, |φ x| ≤ B) (h1 : ∀ x, |deriv φ x| ≤ B) (h2 : ∀ x, |deriv (deriv φ) x| ≤ B)
    {k : ℕ → Matrix A A ℝ}
    (hk : ∀ ℓ a b, k (ℓ + 1) a b = ∫ h, φ (h a) * φ (h b) ∂multivariateGaussian 0
      (Matrix.of fun a b => (p.biasVariance : ℝ) + p.weightVariance * k ℓ a b)) (ℓ : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ → ℕ) (D : A → Fin (n 0) → ℝ), normalizedGram D = k 0 →
      ∀ m : ℕ, 0 < m → (∀ j, m ≤ n j) → ∀ a b,
        ∫ z, (normalizedGram z a b - k ℓ a b) ^ 4 ∂featureLaw φ p n D ℓ ≤ C / m ^ 2 := by
  have hm := hφ.continuous.measurable
  induction ℓ with
  | zero =>
    refine ⟨0, le_rfl, fun n D hD m _ _ a b => ?_⟩
    rw [featureLaw, integral_dirac' _ _ ((measurable_normalizedGram_apply a b).sub_const
      _ |>.pow_const 4).stronglyMeasurable, hD]
    simp
  | succ ℓ ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    set c₁ : ℝ := 64 * (2 * B ^ 2) ^ 4
    set c₂ : ℝ := (2 * B ^ 2 * p.weightVariance) ^ 4 * (Fintype.card (A × A) : ℝ) ^ 3
    set N : ℝ := (Fintype.card (A × A) : ℝ)
    refine ⟨8 * (c₁ + c₂ * (N * C)), by positivity, fun n D hD m hm0 hmn a b => ?_⟩
    have := isProbabilityMeasure_featureLaw p n D hm ℓ
    have hB : 0 ≤ B := (abs_nonneg _).trans (h0 0)
    have hk0 : (k 0).PosSemidef := hD ▸ Matrix.normalizedGram_posSemidef D
    have hK := posSemidef_kernel p hm h0 hk0 hk ℓ
    have hn : 0 < n (ℓ + 1) := hm0.trans_le (hmn _)
    have hbound := fun h : A → Fin (n (ℓ + 1)) → ℝ => abs_normalizedGram_sub_pow_le h0 h
      a b (k (ℓ + 1) a b)
    rw [integral_featureLaw_succ p n D hm ℓ (((measurable_normalizedGram_apply a b).sub_const
      _).pow_const 4) hbound]
    have hi : ∀ q : A × A, Integrable (fun x => (normalizedGram x q.1 q.2 - k ℓ q.1 q.2) ^ 4)
        (featureLaw φ p n D ℓ) := fun q =>
      integrable_featureKernel_sub_pow p n D hm h0 ℓ q.1 q.2 _
    have hsum := integrable_finsetSum Finset.univ fun q _ => hi q
    refine (integral_mono_of_nonneg (.of_forall fun x => integral_nonneg fun u => by positivity)
      (((integrable_const (c₁ / (n (ℓ + 1) : ℝ) ^ 2)).add (hsum.const_mul c₂)).const_mul 8)
      (.of_forall fun x => ?_)).trans ?_
    · refine le_of_eq_of_le (integral_congr_ae (.of_forall fun u => ?_))
        (integral_next_kernel_sub_pow_four_le p hφ h0 h1 h2
          (Matrix.normalizedGram_posSemidef x) hK hn a b)
      dsimp only
      rw [hk ℓ a b, normalizedGram_apply, Fintype.card_fin]
    have hmr : (0 : ℝ) < m := Nat.cast_pos.2 hm0
    have hS : ∑ q : A × A, ∫ x, (normalizedGram x q.1 q.2 - k ℓ q.1 q.2) ^ 4
        ∂featureLaw φ p n D ℓ ≤ N * (C / m ^ 2) :=
      (Finset.sum_le_card_nsmul _ _ (C / m ^ 2) fun q _ =>
        hC n D hD m hm0 hmn q.1 q.2).trans_eq (by rw [nsmul_eq_mul]; rfl)
    have hc1 : c₁ / (n (ℓ + 1) : ℝ) ^ 2 ≤ c₁ / m ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hmr.le (by exact_mod_cast hmn (ℓ + 1)) 2)
    simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add (integrable_const _) (hsum.const_mul _), integral_const,
      probReal_univ, one_smul, integral_const_mul, integral_finsetSum _ fun q _ => hi q]
    refine (mul_le_mul_of_nonneg_left (add_le_add hc1
      (mul_le_mul_of_nonneg_left hS (by positivity))) (by norm_num)).trans_eq (by ring)

end NeuralNetwork
