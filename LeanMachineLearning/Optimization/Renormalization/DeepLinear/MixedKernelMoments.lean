/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

import LeanMachineLearning.Optimization.Renormalization.DeepLinear.LayerKernelMoments
public import TauCeti.Data.ENNReal.Holder
public import TauCeti.MeasureTheory.Function.Lp.Product
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.NormalizedGram
public import LeanMachineLearning.Optimization.Renormalization.Initialization
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Kernel moments of deep linear networks with a fixed mixing between layers

Between two Gaussian linear layers the features at the point `x` of the batch are replaced by the
weighted concatenation of the features at the points `τ c x`. When the batch is
(inputs × positions) and `τ c` shifts the position this is a convolutional network; skip
connections have the same form. The Gram matrix `K` of one layer then satisfies, exactly and at all
widths,

* `E K'_{ab} = Cw ∑_c v_c E K_{τ_c a, τ_c b}`;
* `E [K'_{ab} K'_{cd}] = Cw² ∑_{e,f} v_e v_f E [K_{ea,eb} K_{fc,fd}
  + (K_{ea,ec} K_{fb,fd} + K_{ea,ed} K_{fb,fc}) / n]`, writing `ea` for `τ_e a`.

The shift `e` is shared by the two factors `K_{ea,ec}` and `K_{fb,fd}` in a way that does not
factor through the mean kernel. Consequently the unrolled covariance (D.112) of J. Zavatone-Veth,
*Statistical mechanics of Bayesian inference and learning in neural networks* (2024), App. D.3.2,
does not hold from depth two on: `variance_kernel_depthTwo_shift` is an exact counterexample.
The mean recursion is Eqs. (D.100)-(D.104) there.

## Main definitions

* `NeuralNetwork.DeepLinear.mixedLinearLaw`: the law of the features of a layer.

## Main results

* `NeuralNetwork.DeepLinear.integral_normalizedGram_mixedLinearLaw`
* `NeuralNetwork.DeepLinear.integral_normalizedGram_mul_normalizedGram_mixedLinearLaw_succ`
* `NeuralNetwork.DeepLinear.variance_kernel_depthTwo_shift`
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

open Matrix (normalizedGram normalizedGram_def
  measurable_normalizedGram_apply)

namespace NeuralNetwork.DeepLinear

variable {A C : Type*} [Fintype C]

/-- The features fed to the next layer: the weighted concatenation of the features at the points
`τ c x`, normalized so that their Gram matrix is `∑ c, v c * K (τ c x) (τ c y)`. -/
noncomputable def mixFeatures {m : ℕ} (τ : C → A → A) (v : C → ℝ) (z : A → Fin m → ℝ) :
    A → C × Fin m → ℝ :=
  fun x p => √(Fintype.card C * v p.1) * z (τ p.1 x) p.2

/-- The law of the features of layer `ℓ` of the network with widths `n`, mixing `τ`, mixing
weights `v` and weight variance `Cw / fan-in`, on the batch with inputs `D`. -/
noncomputable def mixedLinearLaw (Cw : ℝ≥0) (τ : C → A → A) (v : C → ℝ) (n : ℕ → ℕ)
    (D : A → Fin (n 0) → ℝ) : (ℓ : ℕ) → Measure (A → Fin (n ℓ) → ℝ)
  | 0 => .dirac D
  | ℓ + 1 => ((mixedLinearLaw Cw τ v n D ℓ).prod
      (layerGaussianInit (⟨0, Cw⟩ : InitHyperparams) (C × Fin (n ℓ)) (Fin (n (ℓ + 1))))).map
        fun p x => (DenseLayer.ofParams p.2).preactivation (mixFeatures τ v p.1 x)

variable (Cw : ℝ≥0) (τ : C → A → A) {v : C → ℝ} (n : ℕ → ℕ) (D : A → Fin (n 0) → ℝ)

/-- The features of layer `0` are the inputs. -/
theorem mixedLinearLaw_zero : mixedLinearLaw Cw τ v n D 0 = .dirac D := (rfl)

private lemma measurable_mixedLayer (ℓ : ℕ) :
    Measurable fun (p : (A → Fin (n ℓ) → ℝ) × LayerParams (C × Fin (n ℓ)) (Fin (n (ℓ + 1)))) x =>
      (DenseLayer.ofParams p.2).preactivation (mixFeatures τ v p.1 x) :=
  Measurable.of_eval fun x => DenseLayer.measurable_preactivation.comp
    (measurable_snd.prodMk (Measurable.of_eval fun p => by fun_prop))

instance (ℓ : ℕ) : IsProbabilityMeasure (mixedLinearLaw Cw τ v n D ℓ) := by
  induction ℓ with
  | zero => exact Measure.dirac.isProbabilityMeasure
  | succ ℓ ih =>
    exact (Measure.isProbabilityMeasure_map_iff (measurable_mixedLayer τ n ℓ).aemeasurable).2
      inferInstance

/-- Every coordinate of every layer has all finite moments. -/
lemma memLp_mixedLinearLaw (ℓ : ℕ) (x : A) (j : Fin (n ℓ)) {q : ℝ≥0∞} (hq : q ≠ ∞) :
    MemLp (fun z => z x j) q (mixedLinearLaw Cw τ v n D ℓ) := by
  induction ℓ generalizing x with
  | zero => exact (memLp_const (D x j)).ae_eq (ae_eq_dirac'
      (f := fun z : A → Fin (n 0) → ℝ => z x j)
      ((measurable_pi_apply j).comp (measurable_pi_apply x))).symm
  | succ ℓ ih =>
    have hj : Measurable fun z : A → Fin (n (ℓ + 1)) → ℝ => z x j :=
      (measurable_pi_apply j).comp (measurable_pi_apply x)
    rw [mixedLinearLaw, memLp_map_measure_iff hj.aestronglyMeasurable
      (measurable_mixedLayer τ n ℓ).aemeasurable]
    set ν := layerGaussianInit (⟨0, Cw⟩ : InitHyperparams) (C × Fin (n ℓ)) (Fin (n (ℓ + 1)))
    have hν : ν = (Measure.pi fun _ : Fin (n (ℓ + 1)) => Measure.pi fun _ : C × Fin (n ℓ) =>
        gaussianReal 0 (scaledWeightVariance (⟨0, Cw⟩ : InitHyperparams) (C × Fin (n ℓ)))).prod
          (Measure.pi fun _ => gaussianReal 0 (⟨0, Cw⟩ : InitHyperparams).biasVariance) := rfl
    have hw : ∀ i, MemLp (fun w : LayerParams (C × Fin (n ℓ)) (Fin (n (ℓ + 1))) => w.1 j i) q ν :=
      fun i => by
        rw [hν]
        exact (memLp_id_gaussianReal' q hq).comp_measurePreserving
          ((measurePreserving_eval (fun _ : C × Fin (n ℓ) => gaussianReal 0 _) i).comp
            ((measurePreserving_eval (fun _ : Fin (n (ℓ + 1)) =>
              Measure.pi fun _ : C × Fin (n ℓ) => gaussianReal 0 _) j).comp
              measurePreserving_fst))
    have hb : MemLp (fun w : LayerParams (C × Fin (n ℓ)) (Fin (n (ℓ + 1))) => w.2 j) q ν := by
      rw [hν]
      exact (memLp_id_gaussianReal' q hq).comp_measurePreserving
        ((measurePreserving_eval (fun _ : Fin (n (ℓ + 1)) => gaussianReal 0 _) j).comp
          measurePreserving_snd)
    have hsum : MemLp (fun p : (A → Fin (n ℓ) → ℝ) × LayerParams _ _ =>
        (∑ i, p.2.1 j i * mixFeatures τ v p.1 x i) + p.2.2 j) q
        ((mixedLinearLaw Cw τ v n D ℓ).prod ν) := by
      refine (memLp_finsetSum _ fun i _ => ?_).add (hb.comp_snd _)
      have hz : MemLp (fun z => mixFeatures τ v z x i) q (mixedLinearLaw Cw τ v n D ℓ) :=
        (ih (τ i.1 x) i.2).const_mul _
      exact MemLp.ae_eq (.of_forall fun p => mul_comm _ _) (hz.mul_prod (hw i))
    exact hsum

/-- Products of two kernel entries are integrable. -/
lemma integrable_normalizedGram_mul_mixedLinearLaw (ℓ : ℕ) (a b c d : A) :
    Integrable (fun z => normalizedGram z a b * normalizedGram z c d)
      (mixedLinearLaw Cw τ v n D ℓ) := by
  have h2 : ∀ a b : A, MemLp (fun z : A → Fin (n ℓ) → ℝ => normalizedGram z a b) 2
      (mixedLinearLaw Cw τ v n D ℓ) := fun a b => by
    have h4 : ∀ (e : A) (i : Fin (n ℓ)),
        MemLp (fun z : A → Fin (n ℓ) → ℝ => z e i) 4 (mixedLinearLaw Cw τ v n D ℓ) :=
      fun e i => memLp_mixedLinearLaw Cw τ n D ℓ e i (by simp)
    simp only [normalizedGram_def, div_eq_inv_mul _ ((Fintype.card _ : ℕ) : ℝ)]
    exact (memLp_finsetSum _ fun i _ => (h4 a i).fun_mul (h4 b i)).const_mul _
  exact (h2 a b).integrable_mul (h2 c d)

/-- Kernel entries are integrable. -/
lemma integrable_normalizedGram_mixedLinearLaw (ℓ : ℕ) (a b : A) :
    Integrable (fun z => normalizedGram z a b) (mixedLinearLaw Cw τ v n D ℓ) := by
  simp only [normalizedGram_def, div_eq_inv_mul _ ((Fintype.card _ : ℕ) : ℝ)]
  exact (integrable_finsetSum _ fun i _ => (memLp_mixedLinearLaw Cw τ n D ℓ a i
    (q := 2) (by simp)).integrable_mul
    (memLp_mixedLinearLaw Cw τ n D ℓ b i (q := 2) (by simp))).const_mul _

/-- The Gram matrix of the mixed features is the mixture of the Gram matrices. -/
lemma normalizedGram_mixFeatures {m : ℕ} [Nonempty C] (hv : ∀ c, 0 ≤ v c) (hm : 0 < m)
    (z : A → Fin m → ℝ) (x y : A) :
    normalizedGram (mixFeatures τ v z) x y = ∑ c, v c * normalizedGram z (τ c x) (τ c y) := by
  have hC : (Fintype.card C : ℝ) ≠ 0 := by positivity
  have hm' : (m : ℝ) ≠ 0 := by positivity
  simp only [normalizedGram_def, mixFeatures,
    Fintype.card_prod, Fintype.card_fin]
  rw [Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [mul_mul_mul_comm _ (z (τ c x) _),
    Real.mul_self_sqrt (mul_nonneg (Nat.cast_nonneg (α := ℝ) _) (hv c)), ← Finset.mul_sum]
  push_cast
  field_simp

/-- Conditioning on layer `ℓ`: the mean of a function of layer `ℓ + 1` is integrable over the
features of layer `ℓ`. -/
lemma integrable_integral_mixedLinearLaw_succ (ℓ : ℕ) {F : (A → Fin (n (ℓ + 1)) → ℝ) → ℝ}
    (hF : Measurable F) (hFi : Integrable F (mixedLinearLaw Cw τ v n D (ℓ + 1))) :
    Integrable (fun z => ∫ y, F y ∂(layerGaussianInit (⟨0, Cw⟩ : InitHyperparams)
        (C × Fin (n ℓ)) (Fin (n (ℓ + 1)))).map
          (fun q e => (DenseLayer.ofParams q).preactivation (mixFeatures τ v z e)))
      (mixedLinearLaw Cw τ v n D ℓ) := by
  have hm := measurable_mixedLayer (v := v) τ n ℓ
  rw [mixedLinearLaw] at hFi
  have h := ((integrable_map_measure hF.aestronglyMeasurable hm.aemeasurable).1
    hFi).integral_prod_left
  refine h.congr (.of_forall fun z => ?_)
  exact (integral_map (hm.comp measurable_prodMk_left).aemeasurable
    hF.aestronglyMeasurable).symm

/-- Integrating a function of the next layer: first over the new weights, then over the previous
layer. -/
lemma integral_mixedLinearLaw_succ (ℓ : ℕ) {F : (A → Fin (n (ℓ + 1)) → ℝ) → ℝ}
    (hF : Measurable F) (hFi : Integrable F (mixedLinearLaw Cw τ v n D (ℓ + 1))) :
    ∫ y, F y ∂mixedLinearLaw Cw τ v n D (ℓ + 1) =
      ∫ z, ∫ y, F y ∂(layerGaussianInit (⟨0, Cw⟩ : InitHyperparams) (C × Fin (n ℓ))
        (Fin (n (ℓ + 1)))).map
          (fun q e => (DenseLayer.ofParams q).preactivation (mixFeatures τ v z e))
        ∂mixedLinearLaw Cw τ v n D ℓ := by
  have hm := measurable_mixedLayer (v := v) τ n ℓ
  rw [mixedLinearLaw] at hFi ⊢
  rw [integral_map hm.aemeasurable hF.aestronglyMeasurable, integral_prod]
  · exact integral_congr_ae (.of_forall fun z => (integral_map
      (hm.comp measurable_prodMk_left).aemeasurable hF.aestronglyMeasurable).symm)
  · exact (integrable_map_measure hF.aestronglyMeasurable hm.aemeasurable).1 hFi

variable [Nonempty C]

/-- **The mean kernel recursion**, (D.100). -/
theorem integral_normalizedGram_mixedLinearLaw_succ (hv : ∀ c, 0 ≤ v c) (hn : ∀ ℓ, 0 < n ℓ)
    (ℓ : ℕ) (a b : A) :
    ∫ y, normalizedGram y a b ∂mixedLinearLaw Cw τ v n D (ℓ + 1) =
      Cw * ∑ e, v e * ∫ z, normalizedGram z (τ e a) (τ e b) ∂mixedLinearLaw Cw τ v n D ℓ := by
  rw [integral_mixedLinearLaw_succ Cw τ n D ℓ (by simp only [normalizedGram_def,
    div_eq_inv_mul _ ((Fintype.card _ : ℕ) : ℝ)]; fun_prop)
    (integrable_normalizedGram_mixedLinearLaw Cw τ n D _ a b)]
  simp_rw [(integral_normalizedGram_layer Cw (mixFeatures τ v _) (hn (ℓ + 1)) a b a b).1,
    normalizedGram_mixFeatures τ hv (hn ℓ)]
  rw [integral_const_mul, integral_finsetSum _ fun e _ =>
    (integrable_normalizedGram_mixedLinearLaw Cw τ n D ℓ _ _).const_mul _]
  simp_rw [integral_const_mul]

/-- **The unrolled mean kernel**, (D.104). -/
theorem integral_normalizedGram_mixedLinearLaw (hv : ∀ c, 0 ≤ v c) (hn : ∀ ℓ, 0 < n ℓ)
    (ℓ : ℕ) (a b : A) :
    ∫ y, normalizedGram y a b ∂mixedLinearLaw Cw τ v n D ℓ =
      (fun K : Matrix A A ℝ => Matrix.of fun a b => (Cw : ℝ) * ∑ e, v e * K (τ e a) (τ e b))^[ℓ]
        (normalizedGram D) a b := by
  have key : (Matrix.of fun a b => ∫ y, normalizedGram y a b ∂mixedLinearLaw Cw τ v n D ℓ) =
      (fun K : Matrix A A ℝ => Matrix.of fun a b => (Cw : ℝ) * ∑ e, v e * K (τ e a) (τ e b))^[ℓ]
        (normalizedGram D) := by
    induction ℓ with
    | zero =>
      ext a b
      exact integral_dirac' _ _ (measurable_normalizedGram_apply a b).stronglyMeasurable
    | succ ℓ ih =>
      rw [Function.iterate_succ_apply', ← ih]
      ext a b
      exact integral_normalizedGram_mixedLinearLaw_succ Cw τ n D hv hn ℓ a b
  exact congrFun (congrFun key a) b

/-- **The second moment recursion**, exact at all widths, (D.108). -/
theorem integral_normalizedGram_mul_normalizedGram_mixedLinearLaw_succ (hv : ∀ c, 0 ≤ v c)
    (hn : ∀ ℓ, 0 < n ℓ) (ℓ : ℕ) (a b c d : A) :
    let M := fun a b c d =>
      ∫ z, normalizedGram z a b * normalizedGram z c d ∂mixedLinearLaw Cw τ v n D ℓ
    ∫ y, normalizedGram y a b * normalizedGram y c d ∂mixedLinearLaw Cw τ v n D (ℓ + 1) =
      (Cw : ℝ) ^ 2 * ∑ e, ∑ f, v e * v f * (M (τ e a) (τ e b) (τ f c) (τ f d)
        + (M (τ e a) (τ e c) (τ f b) (τ f d) + M (τ e a) (τ e d) (τ f b) (τ f c))
          / n (ℓ + 1)) := by
  intro M
  rw [integral_mixedLinearLaw_succ Cw τ n D ℓ (by simp only [normalizedGram_def,
    div_eq_inv_mul _ ((Fintype.card _ : ℕ) : ℝ)]; fun_prop)
    (integrable_normalizedGram_mul_mixedLinearLaw Cw τ n D _ a b c d)]
  simp_rw [(integral_normalizedGram_layer Cw (mixFeatures τ v _) (hn (ℓ + 1)) a b c d).2,
    normalizedGram_mixFeatures τ hv (hn ℓ), Finset.sum_mul_sum]
  have hi : ∀ a b c d : A, Integrable (fun z => ∑ e, ∑ f,
      v e * normalizedGram z (τ e a) (τ e b) * (v f * normalizedGram z (τ f c) (τ f d)))
      (mixedLinearLaw Cw τ v n D ℓ) := fun a b c d =>
    integrable_finsetSum _ fun e _ => integrable_finsetSum _ fun f _ =>
      ((integrable_normalizedGram_mul_mixedLinearLaw Cw τ n D ℓ
        (τ e a) (τ e b) (τ f c) (τ f d)).const_mul
        (v e * v f)).congr (.of_forall fun z => by ring)
  have hI : ∀ a b c d : A, ∫ z, ∑ e, ∑ f,
      v e * normalizedGram z (τ e a) (τ e b) * (v f * normalizedGram z (τ f c) (τ f d))
        ∂mixedLinearLaw Cw τ v n D ℓ =
      ∑ e, ∑ f, v e * v f * M (τ e a) (τ e b) (τ f c) (τ f d) := fun a b c d => by
    rw [integral_finsetSum _ fun e _ => integrable_finsetSum _ fun f _ =>
      ((integrable_normalizedGram_mul_mixedLinearLaw Cw τ n D ℓ
        (τ e a) (τ e b) (τ f c) (τ f d)).const_mul
        (v e * v f)).congr (.of_forall fun z => by ring)]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [integral_finsetSum _ fun f _ =>
      ((integrable_normalizedGram_mul_mixedLinearLaw Cw τ n D ℓ
        (τ e a) (τ e b) (τ f c) (τ f d)).const_mul
        (v e * v f)).congr (.of_forall fun z => by ring)]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun z => by ring)
  have hsum := (hi a c b d).add (hi a d b c)
  have hdiv := hsum.div_const (n (ℓ + 1) : ℝ)
  simp only [Pi.add_apply] at hdiv
  rw [integral_const_mul, integral_add (hi a b c d) hdiv, integral_div,
    integral_add (hi a c b d) (hi a d b c), hI, hI, hI]
  simp only [mul_add, add_div, Finset.sum_add_distrib, Finset.sum_div, mul_div_assoc]

/-- **The unrolled covariance (D.112) fails at depth two.** Two positions, filter weights `1/2`,
one input channel equal to the indicator of the first position. The variance of the kernel at the
first position after two layers of widths `n 1` and `n 2` is
`1/(4 n 1) + 1/(2 n 2) + 1/(2 n 1 n 2)`, while (D.112) predicts `(1/n 1 + 1/n 2)/2` to first
order. -/
theorem variance_kernel_depthTwo_shift (n : ℕ → ℕ) (hn : ∀ ℓ, 0 < n ℓ) (h0 : n 0 = 1) :
    let μ := mixedLinearLaw 1 (fun e a : Fin 2 => a + e) (fun _ => 1 / 2) n
      (fun a _ => if a = 0 then 1 else 0) 2
    ∫ y, normalizedGram y 0 0 * normalizedGram y 0 0 ∂μ - (∫ y, normalizedGram y 0 0 ∂μ) ^ 2 =
      1 / (4 * n 1) + 1 / (2 * n 2) + 1 / (2 * n 1 * n 2) := by
  intro μ
  have hv : ∀ _ : Fin 2, (0 : ℝ) ≤ 1 / 2 := fun _ => by norm_num
  have hG : ∀ a b : Fin 2, normalizedGram (fun (a : Fin 2) (_ : Fin (n 0)) =>
      if a = 0 then (1 : ℝ) else 0) a b = if a = 0 ∧ b = 0 then 1 else 0 := fun a b => by
    have : (n 0 : ℝ) ≠ 0 := by rw [h0]; norm_num
    simp only [normalizedGram_def, Fintype.card_fin,
      Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    rw [mul_div_cancel_left₀ _ this]
    split_ifs <;> simp_all
  have hM0 : ∀ a b c d : Fin 2, ∫ z, normalizedGram z a b * normalizedGram z c d
      ∂mixedLinearLaw 1 (fun e a : Fin 2 => a + e) (fun _ => 1 / 2) n
        (fun a _ => if a = 0 then 1 else 0) 0 =
      (if a = 0 ∧ b = 0 then 1 else 0) * (if c = 0 ∧ d = 0 then 1 else 0) := fun a b c d => by
    rw [mixedLinearLaw, integral_dirac' _ _ (by
      simp only [normalizedGram_def,
        div_eq_inv_mul _ ((Fintype.card _ : ℕ) : ℝ)]; exact (by fun_prop : Measurable
          _).stronglyMeasurable),
      hG, hG]
  have hm0 : ∀ a b : Fin 2, ∫ z, normalizedGram z a b
      ∂mixedLinearLaw 1 (fun e a : Fin 2 => a + e) (fun _ => 1 / 2) n
        (fun a _ => if a = 0 then 1 else 0) 0 = if a = 0 ∧ b = 0 then 1 else 0 := fun a b => by
    rw [integral_normalizedGram_mixedLinearLaw 1 _ n _ hv hn, Function.iterate_zero_apply, hG]
  simp only [μ]
  rw [integral_normalizedGram_mul_normalizedGram_mixedLinearLaw_succ 1 _ n _ hv hn,
    integral_normalizedGram_mixedLinearLaw_succ 1 _ n _ hv hn]
  simp only [integral_normalizedGram_mul_normalizedGram_mixedLinearLaw_succ 1 _ n _ hv hn,
    integral_normalizedGram_mixedLinearLaw_succ 1 _ n _ hv hn, hM0, hm0, zero_add]
  have : (n 1 : ℝ) ≠ 0 := by have := hn 1; positivity
  have : (n 2 : ℝ) ≠ 0 := by have := hn 2; positivity
  simp +decide [Fin.sum_univ_two]
  field_simp
  ring

end NeuralNetwork.DeepLinear
