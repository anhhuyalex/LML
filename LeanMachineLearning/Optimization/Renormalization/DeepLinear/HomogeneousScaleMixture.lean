/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Function.MeasurableExpect
public import
  LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.StdGaussianRadial
import LeanMachineLearning.Optimization.Renormalization.Activation
import LeanMachineLearning.Optimization.Renormalization.DeepLinear.Moments
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import TauCeti.Probability.Distributions.Gaussian.Affine
import LeanMachineLearning.ForMathlib.Probability.Moments.ProdSampleMean
public import TauCeti.Probability.Distributions.Chi.Gaussian
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiPosPart
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.StdGaussianRadial
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.MapProdFiberLaw
import LeanMachineLearning.Optimization.Renormalization.DeepLinear.GaussianLayer

/-!
# The prior of a deep linear network is a Gaussian scale mixture

For a bias-free deep linear network with i.i.d. Gaussian weights and any fixed input `x`, the
output has the law of a standard Gaussian vector multiplied by an independent random scale: the
square root of `C_W^d ‖x‖²/dIn` times one normalized chi-squared variable per hidden layer. This
holds at every finite depth and every finite widths, with no positivity assumption on the widths.

## Main results

* `map_eval_gaussianInit_eq_map_scaleMixture`: the representation for every positively
  homogeneous activation;
  The linear case with general weight and bias variances is `map_eval_linear_gaussianInit`.
* `integral_sumSq_rpow_deepLinearOutputLaw`: moments of every real order (thesis (2.17)).
* `charFun_map_deepLinearOutputLaw_eq_integral`: the characteristic function is the Laplace
  transform of the random output variance, and `charFun_map_deepLinearOutputLaw_single_hidden`
  its closed form for one hidden layer (thesis (2.10)).
* `tendsto_map_eval_gaussianInit_of_tendsto_sum_inv_hiddenWidths`: the output law
  is asymptotically Gaussian as soon as the sum of the inverse hidden widths vanishes; the depth,
  the input dimension, the input and the weight variance may all vary.
  `tendsto_map_eval_gaussianInit_of_tendsto_sum_inv_hiddenWidths` is the same for every positively
  homogeneous activation.

## References

* J. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural networks*,
  PhD thesis, Harvard University, 2024, Chapter 2, which derives the prior through its
  characteristic function and Meijer `G`-functions. The representation here is not stated there.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Filter
open scoped BigOperators ENNReal NNReal Topology

namespace NeuralNetwork.DeepLinear

local notation "γ[" ι "]" => Measure.pi fun _ : ι => gaussianReal 0 1

/-- Integrating against one layer is integrating a rescaled standard Gaussian vector. -/
lemma lintegral_map_preactivation {ι κ : Type*} [Fintype ι] [Fintype κ] (Cw : ℝ≥0) (x : ι → ℝ)
    {F : (κ → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂((layerGaussianInit ⟨0, Cw⟩ ι κ).map fun q =>
        (DenseLayer.ofParams q).preactivation x) =
      ∫⁻ g, F (fun i => √(Cw * 𝔼 i, x i ^ 2) * g i) ∂γ[κ] := by
  rw [map_preactivation_layerGaussianInit, pi_gaussianReal_zero_eq_map_smul,
    lintegral_map hF (by fun_prop)]
  simp [Fintype.expect_eq_sum_div_card]
  rfl

/-- The output law of a bias-free network with any measurable activation varies measurably in the
deterministic input. -/
lemma measurable_map_eval_gaussianInit {k dOut : ℕ} (tail : MLPShape k dOut) (Cw : ℝ≥0)
    {σ : ℝ → ℝ} (hσ : Measurable σ) :
    Measurable fun y : Fin k → ℝ =>
      (tail.gaussianInit (tail.layerwiseHyperparams fun _ => ⟨0, Cw⟩)).map
        fun θ => tail.eval σ θ y := by
  set μ₀ := tail.gaussianInit (tail.layerwiseHyperparams fun _ => ⟨0, Cw⟩)
  have hG : Measurable fun p : tail.Params × (Fin k → ℝ) => tail.eval σ p.1 p.2 :=
    tail.measurable_eval hσ
  have h : (fun y : Fin k → ℝ => μ₀.map fun θ => tail.eval σ θ y) =
      fun y => (μ₀.map fun θ => (θ, y)).map fun p => tail.eval σ p.1 p.2 := by
    funext y
    rw [Measure.map_map hG measurable_prodMk_right]
    rfl
  rw [h]
  exact (Measure.measurable_map _ hG).comp (Measurable.map_prodMk_right (μ := μ₀))

/-- **Conditioning on the first hidden layer**, for any measurable activation `σ`: integrate the
first-layer preactivations `z`, then run the remaining network on `σ ∘ z`. -/
lemma map_eval_gaussianInit_hidden_eq_bind {dIn k dOut : ℕ} (tail : MLPShape k dOut) (Cw : ℝ≥0)
    {σ : ℝ → ℝ} (hσ : Measurable σ) (x : Fin dIn → ℝ) :
    ((MLPShape.hidden tail : MLPShape dIn dOut).gaussianInit
        ((MLPShape.hidden tail : MLPShape dIn dOut).layerwiseHyperparams fun _ => ⟨0, Cw⟩)).map
          (fun θ => (MLPShape.hidden tail : MLPShape dIn dOut).eval σ θ x) =
      ((layerGaussianInit ⟨0, Cw⟩ (Fin dIn) (Fin k)).map fun q =>
          (DenseLayer.ofParams q).preactivation x).bind fun z =>
        (tail.gaussianInit (tail.layerwiseHyperparams fun _ => ⟨0, Cw⟩)).map fun θ =>
          tail.eval σ θ (σ ∘ z) := by
  set μ := layerGaussianInit ⟨0, Cw⟩ (Fin dIn) (Fin k)
  set ν := tail.gaussianInit (tail.layerwiseHyperparams fun _ => ⟨0, Cw⟩)
  set f : LayerParams (Fin dIn) (Fin k) → Fin k → ℝ :=
    fun q => (DenseLayer.ofParams q).preactivation x
  set G : LayerParams (Fin dIn) (Fin k) × tail.Params → Fin dOut → ℝ :=
    fun p => tail.eval σ p.2 (σ ∘ f p.1)
  have hσc : Measurable fun z : Fin k → ℝ => σ ∘ z :=
    Measurable.of_eval fun i => hσ.comp (measurable_pi_apply i)
  have hf : Measurable f :=
    DenseLayer.measurable_preactivation.comp (measurable_id.prodMk measurable_const)
  have hG : Measurable G :=
    (tail.measurable_eval hσ).comp (measurable_snd.prodMk (hσc.comp (hf.comp measurable_fst)))
  have htail : Measurable fun z : Fin k → ℝ => ν.map fun θ => tail.eval σ θ (σ ∘ z) :=
    (measurable_map_eval_gaussianInit tail Cw hσ).comp hσc
  refine Eq.trans ?_ (Measure.bind_map hf.aemeasurable htail.aemeasurable).symm
  refine Eq.trans ?_ (Measure.map_prod_eq_bind_map μ ν hG)
  rfl

/-- Integrating over one block of Gaussians per entry of `k :: L` is integrating the first block
and then the remaining ones. -/
lemma lintegral_pi_pi_cons (k : ℕ) (L : List ℕ)
    {F : ((ℓ : Fin (k :: L).length) → Fin ((k :: L).get ℓ) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ h, F h ∂(Measure.pi fun ℓ : Fin (k :: L).length => γ[Fin ((k :: L).get ℓ)]) =
      ∫⁻ g, ∫⁻ h, F (Fin.cons (α := fun ℓ => Fin ((k :: L).get ℓ) → ℝ) g h)
        ∂(Measure.pi fun ℓ : Fin L.length => γ[Fin (L.get ℓ)]) ∂γ[Fin k] := by
  have e := (measurePreserving_piFinSuccAbove (n := L.length)
    (fun ℓ : Fin (L.length + 1) => γ[Fin ((k :: L).get ℓ)]) 0).symm
  refine (e.lintegral_comp hF).symm.trans ?_
  refine (lintegral_prod _ (by fun_prop)).trans ?_
  refine lintegral_congr fun g => lintegral_congr fun h => congrArg F ?_
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero]
  rfl

/-- The scale-mixture representation, tested against a nonnegative function. -/
lemma lintegral_map_eval_gaussianInit {dIn dOut : ℕ} (S : MLPShape dIn dOut) (Cw : ℝ≥0)
    {σ : ℝ → ℝ} (hhom : PosHomogeneous σ) (x : Fin dIn → ℝ)
    {F : (Fin dOut → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂((S.gaussianInit (S.layerwiseHyperparams fun _ => ⟨0,
      Cw⟩)).map fun θ => S.eval σ θ x) =
      ∫⁻ h, ∫⁻ g, F (fun i => √((Cw : ℝ) ^ (S.hiddenWidths.length + 1) * (𝔼 i, x i ^ 2)
          * ∏ ℓ, (𝔼 i, σ (h ℓ i) ^ 2)) * g i) ∂γ[Fin dOut]
        ∂(Measure.pi fun ℓ : Fin S.hiddenWidths.length => γ[Fin (S.hiddenWidths.get ℓ)]) := by
  have hσ := hhom.measurable
  induction S with
  | output =>
    rename_i m n
    have h0 : (MLPShape.output : MLPShape m n).hiddenWidths = [] := rfl
    have h1 : ((MLPShape.output : MLPShape m n).gaussianInit
          ((MLPShape.output : MLPShape m n).layerwiseHyperparams fun _ => ⟨0, Cw⟩)).map
        (fun θ => (MLPShape.output : MLPShape m n).eval σ θ x) =
        (layerGaussianInit ⟨0, Cw⟩ (Fin m) (Fin n)).map
          (fun q => (DenseLayer.ofParams q).preactivation x) := rfl
    rw [h1, h0, lintegral_map_preactivation Cw x hF]
    simp
  | @hidden m n k tail ih =>
    have hcomp : Measurable fun z : Fin k → ℝ => σ ∘ z :=
      Measurable.of_eval fun i => hσ.comp (measurable_pi_apply i)
    have hker := (measurable_map_eval_gaussianInit tail Cw hσ).comp hcomp
    have hm := (Measure.measurable_lintegral hF).comp hker
    rw [map_eval_gaussianInit_hidden_eq_bind tail Cw hσ,
      Measure.lintegral_bind (show AEMeasurable (fun z : Fin k → ℝ =>
        (tail.gaussianInit (tail.layerwiseHyperparams fun _ => ⟨0,
          Cw⟩)).map fun θ => tail.eval σ θ (σ ∘ z)) _
        from hker.aemeasurable) hF.aemeasurable,
      lintegral_map_preactivation Cw x (show Measurable fun z : Fin k → ℝ => ∫⁻ y, F y
        ∂((tail.gaussianInit (tail.layerwiseHyperparams fun _ => ⟨0,
          Cw⟩)).map fun θ => tail.eval σ θ (σ ∘ z))
        from hm)]
    have hq : (0 : ℝ) ≤ Cw * (𝔼 i, x i ^ 2) :=
      mul_nonneg Cw.coe_nonneg (Finset.expect_nonneg fun _ _ => sq_nonneg _)
    have hsc : ∀ g : Fin k → ℝ, (σ ∘ fun i => √(Cw * (𝔼 i, x i ^ 2)) * g i) =
        fun i => √(Cw * (𝔼 i, x i ^ 2)) * (σ ∘ g) i := fun g =>
      funext fun i => PosHomogeneous.map_mul_of_nonneg hhom (Real.sqrt_nonneg _) _
    simp_rw [hsc, ih _ hF]
    rw [MLPShape.hiddenWidths_hidden, lintegral_pi_pi_cons k tail.hiddenWidths (by fun_prop)]
    refine lintegral_congr fun g => lintegral_congr fun h => lintegral_congr fun z =>
      congrArg F (funext fun i => ?_)
    refine Eq.trans ?_ (congrArg (fun p => √(_ * p) * z i) (Fin.prod_univ_succ _).symm)
    simp only [List.length_cons, mul_pow, ← Finset.mul_expect, Real.sq_sqrt hq]
    change √((Cw : ℝ) ^ (tail.hiddenWidths.length + 1) * (Cw * (𝔼 i, x i ^ 2)
          * (𝔼 i, σ (g i) ^ 2)) * ∏ ℓ, (𝔼 i, σ (h ℓ i) ^ 2)) * z i =
      √((Cw : ℝ) ^ (tail.hiddenWidths.length + 1 + 1) * (𝔼 i, x i ^ 2)
          * ((𝔼 i, σ (g i) ^ 2) * ∏ ℓ, (𝔼 i, σ (h ℓ i) ^ 2))) * z i
    congr 2
    ring

/-- **The prior of a network with positively homogeneous activation is a Gaussian scale
mixture** (linear, ReLU, leaky ReLU). -/
theorem map_eval_gaussianInit_eq_map_scaleMixture {dIn dOut : ℕ} (S : MLPShape dIn dOut)
    (Cw : ℝ≥0) {σ : ℝ → ℝ} (hhom : PosHomogeneous σ) (x : Fin dIn → ℝ) :
    (S.gaussianInit (S.layerwiseHyperparams fun _ => ⟨0, Cw⟩)).map (fun θ => S.eval σ θ x) =
      ((Measure.pi fun ℓ : Fin S.hiddenWidths.length => γ[Fin (S.hiddenWidths.get ℓ)]).prod
        γ[Fin dOut]).map fun (p : ((ℓ : Fin S.hiddenWidths.length) →
          Fin (S.hiddenWidths.get ℓ) → ℝ) × (Fin dOut → ℝ)) i =>
          √((Cw : ℝ) ^ (S.hiddenWidths.length + 1) * (𝔼 i, x i ^ 2)
            * ∏ ℓ, (𝔼 i, σ (p.1 ℓ i) ^ 2)) * p.2 i := by
  have hσ := hhom.measurable
  have hΦ : Measurable fun p : ((ℓ : Fin S.hiddenWidths.length) →
      Fin (S.hiddenWidths.get ℓ) → ℝ) × (Fin dOut → ℝ) => fun i =>
      √((Cw : ℝ) ^ (S.hiddenWidths.length + 1) * (𝔼 i, x i ^ 2)
        * ∏ ℓ, (𝔼 i, σ (p.1 ℓ i) ^ 2)) * p.2 i := by
    have hcomp : ∀ ℓ : Fin S.hiddenWidths.length, Measurable
        fun p : ((ℓ : Fin S.hiddenWidths.length) → Fin (S.hiddenWidths.get ℓ) → ℝ) ×
          (Fin dOut → ℝ) => σ ∘ p.1 ℓ := fun ℓ =>
      Measurable.of_eval fun i => hσ.comp (by fun_prop)
    have : ∀ ℓ : Fin S.hiddenWidths.length, Measurable
        fun p : ((ℓ : Fin S.hiddenWidths.length) → Fin (S.hiddenWidths.get ℓ) → ℝ) ×
          (Fin dOut → ℝ) => (𝔼 i, σ (p.1 ℓ i) ^ 2) := fun ℓ =>
      Finset.measurable_expect _ fun i _ =>
        ((measurable_pi_apply i).comp (hcomp ℓ)).pow_const 2
    fun_prop
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map_eval_gaussianInit S Cw hhom x hF, lintegral_map hF hΦ,
    lintegral_prod _ (show AEMeasurable (fun (p : ((ℓ : Fin S.hiddenWidths.length) →
        Fin (S.hiddenWidths.get ℓ) → ℝ) × (Fin dOut → ℝ)) => F (fun i =>
      √((Cw : ℝ) ^ (S.hiddenWidths.length + 1) * (𝔼 i, x i ^ 2)
        * ∏ ℓ, (𝔼 i, σ (p.1 ℓ i) ^ 2)) * p.2 i)) _ from (hF.comp hΦ).aemeasurable)]

/-- Squares of positively homogeneous activations are square integrable under the standard
Gaussian, and vanish identically if their mean does. -/
lemma memLp_sq_of_posHomogeneous {σ : ℝ → ℝ} (hσ : PosHomogeneous σ) :
    MemLp (fun t => σ t ^ 2) 2 (gaussianReal 0 1) ∧
      (∫ t, σ t ^ 2 ∂gaussianReal 0 1 = 0 → ∀ t, σ t = 0) := by
  set M := |σ 1| + |σ (-1)| with hM
  have hbound : ∀ t, |σ t| ≤ M * |t| := hσ.abs_le
  have hmeas := hσ.measurable
  have h4 : Integrable (fun t : ℝ => M ^ 4 * ‖t‖ ^ 4) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal 4).integrable_norm_pow (by norm_num)).const_mul _
  have hmem : MemLp (fun t => σ t ^ 2) 2 (gaussianReal 0 1) := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).2 (h4.mono' (by fun_prop) ?_)
    refine ae_of_all _ fun t => ?_
    have h := pow_le_pow_left₀ (abs_nonneg _) (hbound t) 4
    rw [mul_pow, Even.pow_abs (by decide : Even 4)] at h
    rw [← pow_mul, Real.norm_of_nonneg (Even.pow_nonneg (by decide) _), Real.norm_eq_abs]
    exact h
  refine ⟨hmem, fun h0 => ?_⟩
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), σ t ^ 2 = 0 :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le
      ((integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg _) (hmem.integrable one_le_two)).1 h0)
  obtain ⟨u, hu, hu0⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (s := Set.Ioi (0 : ℝ))
    (by simp) (ae_restrict_of_ae hae)
  obtain ⟨w, hw, hw0⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (s := Set.Iio (0 : ℝ))
    (by simp) (ae_restrict_of_ae hae)
  have h1 : σ 1 = 0 := by
    have h := hσ.map_mul_of_nonneg (le_of_lt hu) 1
    rw [mul_one, pow_eq_zero_iff two_ne_zero |>.1 hu0] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (ne_of_gt hu)
  have h2 : σ (-1) = 0 := by
    have h := hσ.map_mul_of_nonneg (neg_nonneg.2 (le_of_lt hw)) (-1)
    rw [neg_mul_neg, mul_one, pow_eq_zero_iff two_ne_zero |>.1 hw0] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (neg_ne_zero.2 (ne_of_lt hw))
  intro t
  have h := hbound t
  simp only [hM, h1, h2, abs_zero, add_zero, zero_mul] at h
  exact abs_nonpos_iff.1 h

/-- The output variance of a homogeneous network concentrates: its law tends to the Dirac mass at
the limit `v` of `c a * μ ^ depth`, where `μ` is the Gaussian second moment of the activation. -/
lemma tendsto_dirac_mul_prod_normalizedEnergy_comp {α : Type*} {l : Filter α} (L : α → List ℕ)
    {σ : ℝ → ℝ} (hσ : PosHomogeneous σ) (c : α → ℝ) {v : ℝ} (hpos : ∀ᶠ a in l, ∀ n ∈ L a, 0 < n)
    (hL : Tendsto (fun a => ((L a).map fun n : ℕ => (n : ℝ)⁻¹).sum) l (𝓝 0))
    (hc : Tendsto (fun a => c a * (∫ t, σ t ^ 2 ∂gaussianReal 0 1) ^ (L a).length) l (𝓝 v))
    (ρ : α → ProbabilityMeasure ℝ)
    (hρ : ∀ a, (ρ a : Measure ℝ) =
      (Measure.pi fun ℓ : Fin (L a).length => γ[Fin ((L a).get ℓ)]).map
        fun h => c a * ∏ ℓ, (𝔼 i, σ (h ℓ i) ^ 2)) :
    Tendsto ρ l (𝓝 ⟨Measure.dirac v, inferInstance⟩) := by
  set μ := ∫ t, σ t ^ 2 ∂gaussianReal 0 1 with hμ
  obtain ⟨hmem, hzero⟩ := memLp_sq_of_posHomogeneous hσ
  have hmeas := hσ.measurable
  -- the normalized summand, replaced by `1` when the activation vanishes
  set f : ℝ → ℝ := fun t => if μ = 0 then 1 else μ⁻¹ * σ t ^ 2 with hf
  have hfm : Measurable f := Measurable.ite (by simp) measurable_const (by fun_prop)
  have hf2 : MemLp f 2 (gaussianReal 0 1) := by
    by_cases h : μ = 0
    · simpa [hf, h] using memLp_const (1 : ℝ)
    · simpa [hf, h] using hmem.const_mul μ⁻¹
  have hf1 : ∫ t, f t ∂gaussianReal 0 1 = 1 := by
    by_cases h : μ = 0
    · simp [hf, h]
    · simp only [hf, ite_eq_right h, integral_const_mul, ← hμ, inv_mul_cancel₀ h]
  have hfac : ∀ t, σ t ^ 2 = μ * f t := fun t => by
    by_cases h : μ = 0
    · simp [h, hzero h t]
    · simp [hf, h]
  have hsum : ∀ a, ∑ ℓ : Fin (L a).length, (Fintype.card (Fin ((L a).get ℓ)) : ℝ)⁻¹ =
      ((L a).map fun n : ℕ => (n : ℝ)⁻¹).sum := fun a => by
    simp only [Fintype.card_fin]
    rw [← Fin.sum_univ_fun_getElem]
    rfl
  refine tendsto_dirac_mul_prod_sampleMean (ι := fun a (ℓ : Fin (L a).length) =>
    Fin ((L a).get ℓ)) (c := fun a => c a * μ ^ (L a).length) hf2 hfm hf1 ?_
    (by simpa only [hsum] using hL) hc ρ fun a => ?_
  · filter_upwards [hpos] with a ha ℓ
    exact Fin.pos_iff_nonempty.1 (ha _ (List.get_mem _ ℓ))
  · rw [hρ]
    congr 1
    funext h
    simp only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul _ ((Fintype.card _ : ℕ) : ℝ),
      hfac, ← Finset.mul_sum]
    simp_rw [mul_left_comm _ μ]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc]

/-- **Gaussian limit of networks with positively homogeneous activation.** Let
`μ = ∫ σ² dN(0,1)`. If the sum of the inverse hidden widths tends to zero and
`C_W^d μ^(d-1) ‖x‖² / dIn` tends to `v`, where `d - 1` is the number of hidden layers, then the
output law tends weakly to that of independent `N(0, v)` coordinates. The depth may grow with the
widths. -/
theorem tendsto_map_eval_gaussianInit_of_tendsto_sum_inv_hiddenWidths
    {α : Type*} {l : Filter α} {dOut : ℕ} {dIn : α → ℕ} (S : ∀ a, MLPShape (dIn a) dOut)
    (Cw : α → ℝ≥0) {σ : ℝ → ℝ} (hσ : PosHomogeneous σ) (x : ∀ a, Fin (dIn a) → ℝ) {v : ℝ≥0}
    (hpos : ∀ᶠ a in l, ∀ n ∈ (S a).hiddenWidths, 0 < n)
    (hS : Tendsto (fun a => ((S a).hiddenWidths.map fun n : ℕ => (n : ℝ)⁻¹).sum) l (𝓝 0))
    (hv : Tendsto (fun a => (Cw a : ℝ) ^ ((S a).hiddenWidths.length + 1) * (𝔼 i, x a i ^ 2)
      * (∫ t, σ t ^ 2 ∂gaussianReal 0 1) ^ (S a).hiddenWidths.length) l (𝓝 v))
    (ν : α → ProbabilityMeasure (Fin dOut → ℝ))
    (hν : ∀ a, (ν a : Measure (Fin dOut → ℝ)) =
      ((S a).gaussianInit ((S a).layerwiseHyperparams fun _ => ⟨0, Cw a⟩)).map
        fun θ => (S a).eval σ θ (x a)) :
    Tendsto ν l (𝓝 ⟨Measure.pi fun _ : Fin dOut => gaussianReal 0 v, inferInstance⟩) := by
  set c := fun a => (Cw a : ℝ) ^ ((S a).hiddenWidths.length + 1) * (𝔼 i, x a i ^ 2)
  set Γ := fun a => Measure.pi fun ℓ : Fin (S a).hiddenWidths.length =>
    γ[Fin ((S a).hiddenWidths.get ℓ)]
  set V := fun a (h : (ℓ : Fin (S a).hiddenWidths.length) → Fin ((S a).hiddenWidths.get ℓ) → ℝ) =>
    c a * ∏ ℓ, (𝔼 i, σ (h ℓ i) ^ 2)
  have hmeas := hσ.measurable
  have hcomp : ∀ a (ℓ : Fin (S a).hiddenWidths.length), Measurable
      fun h : (ℓ : Fin (S a).hiddenWidths.length) → Fin ((S a).hiddenWidths.get ℓ) → ℝ =>
        (𝔼 i, σ (h ℓ i) ^ 2) := fun a ℓ =>
    Finset.measurable_expect _ fun i _ => (hmeas.comp (by fun_prop)).pow_const 2
  have hV : ∀ a, Measurable (V a) := fun a => by fun_prop
  let ρ : α → ProbabilityMeasure ℝ := fun a =>
    ⟨(Γ a).map (V a), (Measure.isProbabilityMeasure_map_iff (hV a).aemeasurable).mpr
      inferInstance⟩
  have hρ : Tendsto ρ l (𝓝 ⟨Measure.dirac (v : ℝ), inferInstance⟩) :=
    tendsto_dirac_mul_prod_normalizedEnergy_comp _ hσ c hpos hS hv ρ fun _ => rfl
  let Φ : ℝ × (Fin dOut → ℝ) → Fin dOut → ℝ := fun p i => √p.1 * p.2 i
  have hΦ : Continuous Φ := by fun_prop
  let G : ProbabilityMeasure (Fin dOut → ℝ) := ⟨γ[Fin dOut], inferInstance⟩
  have hlim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    ((Continuous.tendsto ProbabilityMeasure.continuous_prod (_, G)).comp
      (hρ.prodMk_nhds tendsto_const_nhds)) hΦ
  convert hlim using 2 with a
  · refine Subtype.ext ?_
    change (ν a : Measure (Fin dOut → ℝ)) = (((Γ a).map (V a)).prod γ[Fin dOut]).map Φ
    have h := Measure.map_prod_map (Γ a) γ[Fin dOut] (hV a) measurable_id
    rw [Measure.map_id] at h
    rw [h, Measure.map_map hΦ.measurable (by fun_prop), hν,
      map_eval_gaussianInit_eq_map_scaleMixture (S a) (Cw a) hσ]
    rfl
  · refine congrArg _ (Subtype.ext ?_)
    change (Measure.pi fun _ : Fin dOut => gaussianReal 0 v) =
      ((Measure.dirac (v : ℝ)).prod γ[Fin dOut]).map Φ
    rw [Measure.dirac_prod, Measure.map_map hΦ.measurable (by fun_prop),
      pi_gaussianReal_zero_eq_map_smul]
    rfl

/-- **Moments of every real order** of the prior of a network with positively homogeneous
activation: one factor per hidden layer times the radial moment of the output layer. -/
theorem integral_sumSq_rpow_map_eval_gaussianInit {dIn dOut : ℕ} (S : MLPShape dIn dOut)
    (Cw : ℝ≥0) {σ : ℝ → ℝ} (hhom : PosHomogeneous σ) (x : Fin dIn → ℝ)
    {a : ℝ} (hOut : 0 < dOut) (ha : -(dOut : ℝ) < a) :
    ∫ y, (∑ i, y i ^ 2) ^ (a / 2)
        ∂((S.gaussianInit (S.layerwiseHyperparams fun _ => ⟨0, Cw⟩)).map fun θ => S.eval σ θ x) =
      ((Cw : ℝ) ^ (S.hiddenWidths.length + 1) * (𝔼 i, x i ^ 2)) ^ (a / 2) *
        (∏ ℓ : Fin S.hiddenWidths.length,
          ∫ g, (𝔼 i, σ (g i) ^ 2) ^ (a / 2) ∂γ[Fin (S.hiddenWidths.get ℓ)]) *
        (2 ^ (a / 2) * Real.Gamma ((dOut + a) / 2) / Real.Gamma (dOut / 2)) := by
  have hσ := hhom.measurable
  set c := (Cw : ℝ) ^ (S.hiddenWidths.length + 1) * (𝔼 i, x i ^ 2) with hc
  have hc0 : 0 ≤ c := mul_nonneg (by positivity) (Finset.expect_nonneg fun _ _ => sq_nonneg _)
  have hpt : ∀ (h : (ℓ : Fin S.hiddenWidths.length) → Fin (S.hiddenWidths.get ℓ) → ℝ)
      (g : Fin dOut → ℝ),
      (∑ i, (√(c * ∏ ℓ, (𝔼 i, σ (h ℓ i) ^ 2)) * g i) ^ 2) ^ (a / 2) =
        (c ^ (a / 2) * ∏ ℓ, (𝔼 i, σ (h ℓ i) ^ 2) ^ (a / 2)) *
          (∑ i, g i ^ 2) ^ (a / 2) := by
    intro h g
    have hP : 0 ≤ ∏ ℓ, (𝔼 i, σ (h ℓ i) ^ 2) :=
      Finset.prod_nonneg fun ℓ _ => (Finset.expect_nonneg fun _ _ => sq_nonneg _)
    simp_rw [mul_pow, Real.sq_sqrt (mul_nonneg hc0 hP), ← Finset.mul_sum]
    rw [Real.mul_rpow (mul_nonneg hc0 hP) (by positivity), Real.mul_rpow hc0 hP,
      Real.finsetProd_rpow _ _ fun ℓ _ => (Finset.expect_nonneg fun _ _ => sq_nonneg _)]
  have hΦ : Measurable fun (p : ((ℓ : Fin S.hiddenWidths.length) →
      Fin (S.hiddenWidths.get ℓ) → ℝ) × (Fin dOut → ℝ)) i =>
      √(c * ∏ ℓ, (𝔼 i, σ (p.1 ℓ i) ^ 2)) * p.2 i := by
    have : ∀ ℓ : Fin S.hiddenWidths.length, Measurable
        fun p : ((ℓ : Fin S.hiddenWidths.length) → Fin (S.hiddenWidths.get ℓ) → ℝ) ×
          (Fin dOut → ℝ) => (𝔼 i, σ (p.1 ℓ i) ^ 2) := fun ℓ =>
      Finset.measurable_expect _ fun i _ => (hσ.comp (by fun_prop)).pow_const 2
    fun_prop
  have : Nonempty (Fin dOut) := Fin.pos_iff_nonempty.1 hOut
  rw [map_eval_gaussianInit_eq_map_scaleMixture S Cw hhom, ← hc,
    integral_map hΦ.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
  simp_rw [hpt]
  refine (integral_prod_mul
    (fun h : (ℓ : Fin S.hiddenWidths.length) → Fin (S.hiddenWidths.get ℓ) → ℝ =>
      c ^ (a / 2) * ∏ ℓ, (𝔼 i, σ (h ℓ i) ^ 2) ^ (a / 2))
    (fun g : Fin dOut → ℝ => (∑ i, g i ^ 2) ^ (a / 2))).trans ?_
  rw [integral_const_mul, integral_fintype_prod_eq_prod (𝕜 := ℝ)
      (fun (ℓ : Fin S.hiddenWidths.length) (g : Fin (S.hiddenWidths.get ℓ) → ℝ) =>
        (𝔼 i, σ (g i) ^ 2) ^ (a / 2)),
    integral_sumSq_rpow_pi_gaussianReal (by simpa using ha), Fintype.card_fin]

/-- **The ReLU layer factor** (thesis (2.18)): a binomial mixture of the linear factors, over the
number `k` of active units. -/
lemma integral_normalizedEnergy_relu_rpow (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ g, (𝔼 i, relu (g i) ^ 2) ^ (a / 2) ∂γ[Fin n] =
      ((n : ℝ) ^ (a / 2))⁻¹ * ((2 ^ n : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) *
          (2 ^ (a / 2) * Real.Gamma ((k + a) / 2) / Real.Gamma (k / 2))) := by
  set m : ℕ → ℝ := fun k => 2 ^ (a / 2) * Real.Gamma ((k + a) / 2) / Real.Gamma (k / 2) with hm
  have hm0 : ∀ k, 0 ≤ m k := fun k =>
    div_nonneg (mul_nonneg (by positivity)
      (Real.Gamma_nonneg_of_nonneg (by positivity))) (Real.Gamma_nonneg_of_nonneg (by positivity))
  have hval := fun s : Finset (Fin n) =>
    integral_sum_finset_sq_rpow_pi_gaussianReal (s := s) ha
  have hint : ∀ s : Finset (Fin n),
      Integrable (fun g => (∑ i ∈ s, g i ^ 2) ^ (a / 2)) γ[Fin n] := fun s => by
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp [Real.zero_rpow (half_pos ha).ne']
    refine Integrable.of_integral_ne_zero ?_
    rw [hval]
    have : (0 : ℝ) < s.card := Nat.cast_pos.2 hs.card_pos
    exact (div_pos (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity)))
      (Real.Gamma_pos_of_pos (by positivity))).ne'
  have hlin : ∫⁻ g, ENNReal.ofReal ((∑ i, max (g i) 0 ^ 2) ^ (a / 2)) ∂γ[Fin n] =
      ENNReal.ofReal ((2 ^ n : ℝ)⁻¹ * ∑ s : Finset (Fin n), m s.card) := by
    have h0 : gaussianReal 0 1 {0} = 0 := by
      have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
      exact measure_singleton 0
    rw [lintegral_comp_posPart_sq_pi (fun _ : Fin n => gaussianReal 0 1)
      (fun _ => by rw [gaussianReal_map_neg, neg_zero]) (fun _ => h0)
      (F := fun w => ENNReal.ofReal ((∑ i, w i) ^ (a / 2))) (by fun_prop),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun s _ => hm0 _,
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_ofNat, Fintype.card_fin]
    refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
    simp_rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [← ofReal_integral_eq_lintegral_ofReal (hint s) (ae_of_all _ fun g => by positivity),
      hval]
  have hE : ∀ g : Fin n → ℝ, (𝔼 i, relu (g i) ^ 2) ^ (a / 2) =
      ((n : ℝ) ^ (a / 2))⁻¹ * (∑ i, max (g i) 0 ^ 2) ^ (a / 2) := fun g => by
    rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul _ ((Fintype.card _ : ℕ) : ℝ),
      Fintype.card_fin, Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow (Nat.cast_nonneg _)]
  simp_rw [hE]
  rw [integral_const_mul, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun g => by positivity)
      (Measurable.aestronglyMeasurable (by fun_prop)), hlin,
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => hm0 _))]
  congr 2
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card, Finset.card_univ, Fintype.card_fin]
  simp [hm]

/-- **Moments of every real order of the deep linear prior.** For `a` larger than minus the output
dimension and minus every hidden width, `E ‖y‖^a` factorizes into one Gamma ratio per layer. -/
theorem integral_sumSq_rpow_deepLinearOutputLaw {dIn dOut : ℕ} (S : MLPShape dIn dOut) (Cw : ℝ≥0)
    (x : Fin dIn → ℝ) {a : ℝ} (hOut : 0 < dOut) (ha : -(dOut : ℝ) < a)
    (hw : ∀ n ∈ S.hiddenWidths, 0 < n ∧ -(n : ℝ) < a) :
    ∫ y, (∑ i, y i ^ 2) ^ (a / 2) ∂((S.gaussianInit (S.layerwiseHyperparams fun _ => ⟨0,
      Cw⟩)).map fun θ =>
        S.eval id θ x) =
      ((Cw : ℝ) ^ (S.hiddenWidths.length + 1) * (𝔼 i, x i ^ 2)) ^ (a / 2) *
        (∏ ℓ : Fin S.hiddenWidths.length, (((S.hiddenWidths.get ℓ : ℕ) : ℝ) ^ (a / 2))⁻¹ *
          (2 ^ (a / 2) * Real.Gamma (((S.hiddenWidths.get ℓ : ℕ) + a) / 2) /
            Real.Gamma ((S.hiddenWidths.get ℓ : ℕ) / 2))) *
        (2 ^ (a / 2) * Real.Gamma ((dOut + a) / 2) / Real.Gamma (dOut / 2)) := by
  have hfac : ∀ ℓ : Fin S.hiddenWidths.length,
      ∫ g, (𝔼 i, g i ^ 2) ^ (a / 2) ∂γ[Fin (S.hiddenWidths.get ℓ)] =
        (((S.hiddenWidths.get ℓ : ℕ) : ℝ) ^ (a / 2))⁻¹ *
          (2 ^ (a / 2) * Real.Gamma (((S.hiddenWidths.get ℓ : ℕ) + a) / 2) /
            Real.Gamma ((S.hiddenWidths.get ℓ : ℕ) / 2)) := fun ℓ => by
    obtain ⟨hpos, hlt⟩ := hw _ (List.get_mem _ ℓ)
    have : Nonempty (Fin (S.hiddenWidths.get ℓ)) := Fin.pos_iff_nonempty.1 hpos
    simp_rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul _ ((Fintype.card _ : ℕ) : ℝ),
      Fintype.card_fin]
    have h0 : ∀ g : Fin (S.hiddenWidths.get ℓ) → ℝ, 0 ≤ ∑ i, g i ^ 2 := fun g => by positivity
    simp_rw [Real.mul_rpow (inv_nonneg.2 (Nat.cast_nonneg _)) (h0 _),
      Real.inv_rpow (Nat.cast_nonneg _)]
    rw [integral_const_mul, integral_sumSq_rpow_pi_gaussianReal (by simpa using hlt),
      Fintype.card_fin]
  have key := integral_sumSq_rpow_map_eval_gaussianInit S Cw
    posHomogeneous_id x hOut ha
  simp only [id_eq, hfac] at key
  exact key

/-- **The characteristic function of the prior** of a network with positively homogeneous
activation is the Laplace transform, at `‖t‖² / 2`, of the random output variance. -/
theorem charFun_map_eval_gaussianInit_eq_integral {dIn dOut : ℕ} (S : MLPShape dIn dOut)
    (Cw : ℝ≥0) {σ : ℝ → ℝ} (hhom : PosHomogeneous σ) (x : Fin dIn → ℝ)
    (t : EuclideanSpace ℝ (Fin dOut)) :
    charFun (((S.gaussianInit (S.layerwiseHyperparams fun _ => ⟨0,
      Cw⟩)).map fun θ => S.eval σ θ x).map
        (WithLp.toLp 2)) t =
      ∫ h, (Real.exp (-((Cw : ℝ) ^ (S.hiddenWidths.length + 1) * (𝔼 i, x i ^ 2)
          * (∏ ℓ, (𝔼 i, σ (h ℓ i) ^ 2)) * (‖t‖ ^ 2 / 2))) : ℂ)
        ∂(Measure.pi fun ℓ : Fin S.hiddenWidths.length => γ[Fin (S.hiddenWidths.get ℓ)]) := by
  have hσ := hhom.measurable
  set c := (Cw : ℝ) ^ (S.hiddenWidths.length + 1) * (𝔼 i, x i ^ 2) with hc
  have hc0 : 0 ≤ c := mul_nonneg (by positivity) (Finset.expect_nonneg fun _ _ => sq_nonneg _)
  have htoLp : Measurable (WithLp.toLp 2 : (Fin dOut → ℝ) → EuclideanSpace ℝ (Fin dOut)) := by
    fun_prop
  have hexp : Measurable fun z : EuclideanSpace ℝ (Fin dOut) =>
      Complex.exp (inner ℝ z t * Complex.I) := by fun_prop
  have hΦ : Measurable fun p : ((ℓ : Fin S.hiddenWidths.length) →
      Fin (S.hiddenWidths.get ℓ) → ℝ) × (Fin dOut → ℝ) =>
      fun i => √(c * ∏ ℓ, (𝔼 i, σ (p.1 ℓ i) ^ 2)) * p.2 i := by
    have : ∀ ℓ : Fin S.hiddenWidths.length, Measurable
        fun p : ((ℓ : Fin S.hiddenWidths.length) → Fin (S.hiddenWidths.get ℓ) → ℝ) ×
          (Fin dOut → ℝ) => (𝔼 i, σ (p.1 ℓ i) ^ 2) := fun ℓ =>
      Finset.measurable_expect _ fun i _ => (hσ.comp (by fun_prop)).pow_const 2
    fun_prop
  rw [charFun_apply, integral_map htoLp.aemeasurable hexp.aestronglyMeasurable,
    map_eval_gaussianInit_eq_map_scaleMixture S Cw hhom, ← hc,
    integral_map hΦ.aemeasurable (show AEStronglyMeasurable (fun y : Fin dOut → ℝ =>
      Complex.exp (inner ℝ (WithLp.toLp 2 y) t * Complex.I)) _ from
        (hexp.comp htoLp).aestronglyMeasurable), integral_prod]
  swap
  · exact Integrable.of_bound ((hexp.comp htoLp).comp hΦ).aestronglyMeasurable 1
      (ae_of_all _ fun p => (Complex.norm_exp_ofReal_mul_I _).le)
  refine integral_congr_ae (ae_of_all _ fun h => ?_)
  have hV : 0 ≤ c * ∏ ℓ, (𝔼 i, σ (h ℓ i) ^ 2) :=
    mul_nonneg hc0 (Finset.prod_nonneg fun ℓ _ => (Finset.expect_nonneg fun _ _ => sq_nonneg _))
  have hinner : ∀ g : EuclideanSpace ℝ (Fin dOut),
      inner ℝ (√(c * ∏ ℓ, (𝔼 i, σ (h ℓ i) ^ 2)) • g) t =
        inner ℝ g (√(c * ∏ ℓ, (𝔼 i, σ (h ℓ i) ^ 2)) • t) := fun g => by
    rw [real_inner_smul_left, real_inner_smul_right]
  have key := charFun_stdGaussian (√(c * ∏ ℓ, (𝔼 i, σ (h ℓ i) ^ 2)) • t)
  rw [charFun_apply, ← map_pi_eq_stdGaussian,
    integral_map htoLp.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))] at key
  simp_rw [← hinner] at key
  refine key.trans ?_
  have hsq : ‖√(c * ∏ ℓ, (𝔼 i, σ (h ℓ i) ^ 2)) • t‖ ^ 2 =
      (c * ∏ ℓ, (𝔼 i, σ (h ℓ i) ^ 2)) * ‖t‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hV]
  change _ = ((Real.exp (-((c * ∏ ℓ, (𝔼 i, σ (h ℓ i) ^ 2)) * (‖t‖ ^ 2 / 2))) : ℝ) : ℂ)
  rw [← Complex.ofReal_pow, hsq, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- The Laplace transform of the normalized energy of a standard Gaussian vector. -/
lemma integral_exp_neg_mul_normalizedEnergy_pi {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 ≤ s) :
    ∫ g, Real.exp (-(s * (𝔼 i, g i ^ 2))) ∂γ[Fin n] = (1 + 2 * s / n) ^ (-((n : ℝ) / 2)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h := mgf_id_chiSquaredMeasure (k := n) (Nat.cast_nonneg n) (t := -(s / n))
    (lt_of_le_of_lt (neg_nonpos.2 (by positivity)) (by norm_num))
  have hlaw := stdGaussian_map_norm_sq (EuclideanSpace ℝ (Fin n))
  rw [finrank_euclideanSpace_fin, ← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop)] at hlaw
  rw [← hlaw, mgf, integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop))] at h
  convert h using 1
  · refine integral_congr_ae (ae_of_all _ fun g => congrArg Real.exp ?_)
    simp only [Function.comp_apply, id_eq, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
      Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    ring
  · congr 1
    ring

/-- **One hidden layer** (thesis (2.10)): the characteristic function of the prior of a two-layer
linear network is `(1 + C_W² ‖x‖² ‖t‖² / (dIn n)) ^ (-n / 2)`. -/
theorem charFun_map_deepLinearOutputLaw_single_hidden {dIn dOut n : ℕ} (hn : 0 < n) (Cw : ℝ≥0)
    (x : Fin dIn → ℝ) (t : EuclideanSpace ℝ (Fin dOut)) :
    charFun ((((MLPShape.hidden (.output : MLPShape n dOut) : MLPShape dIn dOut).gaussianInit
        ((MLPShape.hidden (.output : MLPShape n dOut) : MLPShape dIn dOut).layerwiseHyperparams
          fun _ => ⟨0, Cw⟩)).map fun θ =>
        (MLPShape.hidden (.output : MLPShape n dOut) : MLPShape dIn dOut).eval id θ x).map
          (WithLp.toLp 2)) t =
      ((1 + (Cw : ℝ) ^ 2 * (𝔼 i, x i ^ 2) * ‖t‖ ^ 2 / n) ^ (-((n : ℝ) / 2)) : ℝ) := by
  have h0 : (MLPShape.output : MLPShape n dOut).hiddenWidths = [] := rfl
  have hs : 0 ≤ (Cw : ℝ) ^ 2 * (𝔼 i, x i ^ 2) * ‖t‖ ^ 2 / 2 := by
    have : 0 ≤ 𝔼 i, x i ^ 2 := Finset.expect_nonneg fun _ _ => sq_nonneg _
    positivity
  rw [charFun_map_eval_gaussianInit_eq_integral _ Cw posHomogeneous_id,
    MLPShape.hiddenWidths_hidden, h0, integral_complex_ofReal]
  simp only [id_eq]
  congr 1
  have hcons := integral_exp_neg_mul_normalizedEnergy_pi hn hs
  rw [show 1 + 2 * ((Cw : ℝ) ^ 2 * (𝔼 i, x i ^ 2) * ‖t‖ ^ 2 / 2) / n =
    1 + (Cw : ℝ) ^ 2 * (𝔼 i, x i ^ 2) * ‖t‖ ^ 2 / n by ring] at hcons
  rw [← hcons]
  have hsingle : ∀ (r : ℝ) (f : Fin [n].length → ℝ),
      ∏ ℓ, Real.exp (-(r * f ℓ)) = Real.exp (-(r * ∏ ℓ, f ℓ)) := fun r f => by
    change ∏ ℓ : Fin 1, Real.exp (-(r * f ℓ)) = Real.exp (-(r * ∏ ℓ : Fin 1, f ℓ))
    simp
  have hprod := integral_fintype_prod_eq_prod (𝕜 := ℝ)
    (μ := fun ℓ : Fin [n].length => γ[Fin ([n].get ℓ)])
    (fun ℓ g => Real.exp (-((Cw : ℝ) ^ 2 * (𝔼 i, x i ^ 2) * ‖t‖ ^ 2 / 2
      * (𝔼 i, g i ^ 2))))
  simp only [hsingle] at hprod
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun h => congrArg Real.exp ?_))
    (hprod.trans ?_)
  · simp only [List.length_cons, List.length_nil, zero_add]
    ring
  · change ∏ _ℓ : Fin 1, ∫ g, Real.exp (-((Cw : ℝ) ^ 2 * (𝔼 i, x i ^ 2) * ‖t‖ ^ 2 / 2
      * (𝔼 i, g i ^ 2))) ∂γ[Fin n] = _
    rw [Fin.prod_univ_one]

end NeuralNetwork.DeepLinear
