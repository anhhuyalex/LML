/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiSum
public import LeanMachineLearning.Optimization.Renormalization.InducedLaw
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.WickFormula
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
public import LeanMachineLearning.ForMathlib.Probability.Moments.JointMoment
public import LeanMachineLearning.ForMathlib.Order.Partition.WickSum
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# The stochastic metric at an arbitrary layer

This file formalizes `docs/Renormalization.md`'s `eq:general-stochastic-metric`,
`eq:mean-metric-any-layer`, and `eq:metric-fluctuation-general-layer`: the covariance matrix of a
Gaussian-initialized layer, applied to a *random* batch of inputs (namely, the previous layer's
activations) rather than a fixed dataset. `NeuralNetwork.layerCovariance` already computes this
covariance for one fixed input batch `s : A → ι → ℝ`; this file only adds randomness by
integrating over the law of `s`, and hence needs no new probability-theory infrastructure beyond
what `InducedLaw.lean` and `WickFormula.lean` already provide.

See `LML/blueprint/src/chapters/renormalization.tex`, Chapter "RG flow of preactivations",
Section "The stochastic metric at an arbitrary layer".
-/

@[expose] public section

noncomputable section

open Finpartition (pairWeight_def wick wick_def wick_pair)
open MeasureTheory ProbabilityTheory Filter NeuralNetwork
open scoped ENNReal NNReal

namespace RGFlow

universe uA uI

variable {A : Type uA} {ι : Type uI} [Fintype ι] [Fintype A] [DecidableEq A]

/-- The stochastic metric `Ĝ^{(ℓ+1)}` of one realization `z : A → ι → ℝ` of the previous layer's
preactivations: apply the activation `σ` coordinatewise and then take the layer covariance.

Source: `eq:general-stochastic-metric`, specialized from `eq:second-layer-metric-mean`. -/
def stochasticMetric (p : InitHyperparams) (σ : ℝ → ℝ) (z : A → ι → ℝ) : Matrix A A ℝ :=
  layerCovariance p (fun a i => σ (z a i))

omit [Fintype A] [DecidableEq A] in
@[simp] theorem stochasticMetric_apply (p : InitHyperparams) (σ : ℝ → ℝ) (z : A → ι → ℝ)
    (a a' : A) :
    stochasticMetric p σ z a a' =
      p.biasVariance + scaledWeightVariance p ι * ∑ i, σ (z a i) * σ (z a' i) := by
  simp [stochasticMetric, layerCovariance]

omit [DecidableEq A] [Fintype A] in
/-- The stochastic metric is positive semidefinite, entrywise-pointwise in `z`; a direct corollary
of `NeuralNetwork.layerCovariance_posSemidef`. -/
theorem stochasticMetric_posSemidef (p : InitHyperparams) (σ : ℝ → ℝ) (z : A → ι → ℝ) :
    (stochasticMetric p σ z).PosSemidef :=
  layerCovariance_posSemidef p (fun a i => σ (z a i))

/-- The mean metric `G^{(ℓ+1)}`: the entrywise expectation of the stochastic metric under the law
`ν` of the previous layer's preactivations `z : A → ι → ℝ`.

Source: `eq:mean-metric-any-layer`. -/
def meanMetric (ν : Measure (A → ι → ℝ)) (p : InitHyperparams) (σ : ℝ → ℝ) : Matrix A A ℝ :=
  fun a a' => ∫ z, stochasticMetric p σ z a a' ∂ν

omit [Fintype A] [DecidableEq A] in
/-- The metric fluctuation `ΔG^{(ℓ+1)}`, the stochastic metric minus its mean
(`eq:metric-fluctuation-general-layer`), is centered: its `ν`-expectation vanishes entrywise.

Source: the sentence immediately following `eq:metric-fluctuation-general-layer`. -/
theorem integral_metricFluctuation_eq_zero (ν : Measure (A → ι → ℝ)) [IsProbabilityMeasure ν]
    (p : InitHyperparams) (σ : ℝ → ℝ) (a a' : A) :
    ∫ z, (stochasticMetric p σ z a a' - meanMetric ν p σ a a') ∂ν = 0 := by
  simpa only [average_eq_integral, meanMetric] using
    integral_sub_average ν fun z => stochasticMetric p σ z a a'

/-- **Conditional law of an arbitrary layer given the previous one.**

Push forward the Gaussian layer-parameter law through batched preactivation on a *fixed*
realization `z` of the previous layer's activations: this is a direct instance of
`NeuralNetwork.map_evalBatch_layerGaussianInit` with the input batch `s := fun a i => σ (z a i)`,
and needs no new proof. Randomizing `z` according to its own (previous-layer) law and applying the
tower property recovers the source's `eq:general-layer-conditional`; see
`RGFlow.integral_coordinateMonomial_eq_wick_stochasticMetric` below for the resulting even-moment
formula.

Source: `eq:general-layer-conditional`. -/
theorem map_batchPreactivation_eq_pi_multivariateGaussian_stochasticMetric
    {κ : Type*} [Fintype κ] (p : InitHyperparams) (σ : ℝ → ℝ) (z : A → ι → ℝ) :
    (layerGaussianInit p ι κ).map (fun q j => WithLp.toLp 2 fun a =>
        batchPreactivation q (fun a i => σ (z a i)) a j) =
      Measure.pi (fun _ : κ => multivariateGaussian 0 (stochasticMetric p σ z)) :=
  map_evalBatch_layerGaussianInit p (fun a i => σ (z a i))

/-- The marginal law of the next layer's *entire* batch of preactivations (all neurons, all
samples), obtained by mixing the conditional Gaussian law
(`map_batchPreactivation_eq_pi_multivariateGaussian_stochasticMetric`) over the previous layer's
law `ν`. This is the rigorous meaning of `eq:marginal-integrated-out-ell-layer`:
`p(z^{(ℓ+1)} | 𝒟) = ∫ dz^{(ℓ)} p(z^{(ℓ+1)} | z^{(ℓ)}) p(z^{(ℓ)} | 𝒟)`. -/
def nextLayerLaw (ν : Measure (A → ι → ℝ)) (p : InitHyperparams) (σ : ℝ → ℝ)
    (κ : Type*) [Fintype κ] : Measure (κ → EuclideanSpace ℝ A) :=
  ν.bind fun z => (layerGaussianInit p ι κ).map fun q j => WithLp.toLp 2 fun a =>
    batchPreactivation q (fun a i => σ (z a i)) a j

omit [Fintype A] [DecidableEq A] in
/-- The defining formula of `nextLayerLaw`, for rewriting. -/
theorem nextLayerLaw_def (ν : Measure (A → ι → ℝ)) (p : InitHyperparams) (σ : ℝ → ℝ) (κ : Type*)
    [Fintype κ] :
    nextLayerLaw ν p σ κ =
      ν.bind fun z => (layerGaussianInit p ι κ).map fun q j => WithLp.toLp 2 fun a =>
        batchPreactivation q (fun a i => σ (z a i)) a j := rfl

/-- The next-layer law is exactly the `ν`-mixture of the conditional Gaussian laws: a direct
consequence of `map_batchPreactivation_eq_pi_multivariateGaussian_stochasticMetric`, with no
further proof needed beyond congruence of `Measure.bind` in its kernel argument. -/
theorem nextLayerLaw_eq_bind_pi_multivariateGaussian
    (ν : Measure (A → ι → ℝ)) (p : InitHyperparams) (σ : ℝ → ℝ)
    (κ : Type*) [Fintype κ] :
    nextLayerLaw ν p σ κ =
      ν.bind fun z =>
        Measure.pi (fun _ : κ => multivariateGaussian 0 (stochasticMetric p σ z)) := by
  simp only [nextLayerLaw_def]
  refine congrArg (Measure.bind ν) (funext fun z => ?_)
  exact map_batchPreactivation_eq_pi_multivariateGaussian_stochasticMetric p σ z

omit [Fintype A] [DecidableEq A] in
/-- The preactivations of a layer are jointly measurable in the batch of the previous layer and in
the parameters. -/
theorem measurable_batchPreactivation_comp {σ : ℝ → ℝ} (hσ : Measurable σ) (κ : Type*) [Finite κ] :
    Measurable fun (x : (A → ι → ℝ) × LayerParams ι κ) (j : κ) =>
      WithLp.toLp 2 fun a => batchPreactivation x.2 (fun a i => σ (x.1 a i)) a j := by
  have h : Measurable fun x : (A → ι → ℝ) × LayerParams ι κ =>
      batchPreactivation x.2 (fun a i => σ (x.1 a i)) :=
    measurable_batchPreactivation.comp
      (measurable_snd.prodMk ((measurable_comp_batch hσ).comp measurable_fst))
  exact Measurable.of_eval fun j => (WithLp.measurable_toLp 2 _).comp
    (Measurable.of_eval fun a => (measurable_pi_apply j).comp ((measurable_pi_apply a).comp h))

omit [Fintype A] [DecidableEq A] in
/-- **The next layer in terms of independent inputs and parameters.** The law of the next layer is
the image of the product of the law `ν` of the previous layer and of the Gaussian law of the
parameters under the evaluation of the layer. -/
theorem nextLayerLaw_eq_map_prod (ν : Measure (A → ι → ℝ)) (p : InitHyperparams) {σ : ℝ → ℝ}
    (hσ : Measurable σ) (κ : Type*) [Fintype κ] :
    nextLayerLaw ν p σ κ = (ν.prod (layerGaussianInit p ι κ)).map
      fun x j => WithLp.toLp 2 fun a => batchPreactivation x.2 (fun a i => σ (x.1 a i)) a j := by
  have hF := measurable_batchPreactivation_comp (A := A) (ι := ι) hσ κ
  have hz (z : A → ι → ℝ) := Measure.map_map (μ := layerGaussianInit p ι κ) hF
    (measurable_prodMk_left (x := z))
  have hbind : Measurable fun z => ((layerGaussianInit p ι κ).map (Prod.mk z)).map
      fun (x : (A → ι → ℝ) × LayerParams ι κ) (j : κ) =>
        WithLp.toLp 2 fun a => batchPreactivation x.2 (fun a i => σ (x.1 a i)) a j :=
    (Measure.measurable_map _ hF).comp Measurable.map_prodMk_left
  simp only [hz] at hbind
  ext s hs
  rw [Measure.map_apply hF hs, Measure.prod_apply (hF hs), nextLayerLaw_def]
  exact (Measure.bind_apply hs hbind.aemeasurable).trans
    (lintegral_congr fun z => Measure.map_apply (hF.comp measurable_prodMk_left) hs)

omit [Fintype A] [DecidableEq A] in
/-- The stochastic metric is a measurable function of the batch. -/
theorem measurable_stochasticMetric (p : InitHyperparams) {σ : ℝ → ℝ} (hσ : Measurable σ) :
    Measurable (stochasticMetric p σ : (A → ι → ℝ) → Matrix A A ℝ) := by
  refine Measurable.of_eval fun a => Measurable.of_eval fun a' => ?_
  simp only [stochasticMetric_apply]
  fun_prop

/-- The centered Gaussian law whose covariance is the stochastic metric of a batch depends
measurably on the batch. -/
theorem measurable_multivariateGaussian_stochasticMetric (p : InitHyperparams) {σ : ℝ → ℝ}
    (hσ : Measurable σ) :
    Measurable fun z : A → ι → ℝ => multivariateGaussian 0 (stochasticMetric p σ z) := by
  have h := measurable_stochasticMetric (A := A) (ι := ι) p hσ
  fun_prop

/-- **The law of one neuron of the next layer** is the mixture of the centered Gaussian laws whose
covariance is the stochastic metric. -/
theorem map_eval_nextLayerLaw (ν : Measure (A → ι → ℝ)) (p : InitHyperparams) {σ : ℝ → ℝ}
    (hσ : Measurable σ) {κ : Type*} [Fintype κ] (j₀ : κ) :
    (nextLayerLaw ν p σ κ).map (fun w => w j₀) =
      ν.bind fun z => multivariateGaussian 0 (stochasticMetric p σ z) := by
  rw [nextLayerLaw_eq_bind_pi_multivariateGaussian, Measure.map_bind
    (Measure.measurable_pi_family fun _ =>
      measurable_multivariateGaussian_stochasticMetric p hσ).aemeasurable
    (measurable_pi_apply j₀).aemeasurable]
  exact congrArg (Measure.bind ν) (funext fun z => (measurePreserving_eval
    (fun _ : κ => multivariateGaussian 0 (stochasticMetric p σ z)) j₀).map_eq)

/-- The moment of order `n` of a coordinate of a centered Gaussian vector, divided by its standard
deviation, is the absolute moment of the standard Gaussian law. -/
private lemma integrable_abs_div_pow {S : Matrix A A ℝ} (hS : S.PosSemidef) (a : A)
    (ha : 0 < S a a) (n : ℕ) :
    Integrable (fun w : EuclideanSpace ℝ A => |w a / √(S a a)| ^ n) (multivariateGaussian 0 S) ∧
      ∫ w : EuclideanSpace ℝ A, |w a / √(S a a)| ^ n ∂multivariateGaussian 0 S =
        ∫ x, |x| ^ n ∂gaussianReal 0 1 := by
  have hlaw : (multivariateGaussian 0 S).map (fun w : EuclideanSpace ℝ A => w a / √(S a a)) =
      gaussianReal 0 1 := by
    have h := (measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := a)).map_eq
    rw [show (fun w : EuclideanSpace ℝ A => w a / √(S a a)) = (· / √(S a a)) ∘ fun w => w a from
      rfl, ← Measure.map_map (by fun_prop) (by fun_prop), h, gaussianReal_map_div_const]
    congr 1
    · simp
    · ext
      simp [Real.sq_sqrt ha.le, ha.le, ha.ne']
  have hi : Integrable (fun x : ℝ => |x| ^ n) (gaussianReal 0 1) := by
    simpa only [abs_pow] using (TauCeti.integrable_pow_gaussianReal 0 1 n).abs
  have hw : AEMeasurable (fun w : EuclideanSpace ℝ A => w a / √(S a a))
    (multivariateGaussian 0 S) := by fun_prop
  rw [← hlaw] at hi ⊢
  exact ⟨hi.comp_aemeasurable hw, (integral_map hw hi.aestronglyMeasurable).symm⟩

/-- The absolute moment of a product of coordinates of a centered Gaussian vector is at most a
constant, which depends only on the number of factors, times the product of the standard
deviations. -/
theorem integral_abs_prod_multivariateGaussian_le {S : Matrix A A ℝ} (hS : S.PosSemidef)
    {α : Type*} [Fintype α] (index : α → A) :
    ∫ w : EuclideanSpace ℝ A, |∏ r, w (index r)| ∂multivariateGaussian 0 S ≤
      (1 + Fintype.card α * ∫ x, |x| ^ Fintype.card α ∂gaussianReal 0 1) *
        ∏ r, √(S (index r) (index r)) := by
  set n := Fintype.card α
  by_cases h0 : ∀ r, 0 < S (index r) (index r)
  swap
  · -- a coordinate of variance zero vanishes almost surely
    obtain ⟨r, hr⟩ := not_forall.1 h0
    have hr0 : S (index r) (index r) = 0 := le_antisymm (not_lt.1 hr) hS.diag_nonneg
    have hz : ∀ᵐ w : EuclideanSpace ℝ A ∂multivariateGaussian 0 S, w (index r) = 0 := by
      have h := (measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := index r)).map_eq
      rw [hr0] at h
      refine ae_of_ae_map (p := fun x : ℝ => x = 0) (by fun_prop) ?_
      rw [h]
      simp [ae_dirac_eq]
    have h1 : (fun w : EuclideanSpace ℝ A => |∏ r, w (index r)|) =ᵐ[multivariateGaussian 0 S] 0 :=
      hz.mono fun w hw => abs_eq_zero.2
        (Finset.prod_eq_zero (f := fun r => w (index r)) (Finset.mem_univ r) hw)
    have h2 : ∏ r, √(S (index r) (index r)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr0])
    simp [integral_congr_ae h1, h2]
  have hm (r : α) := integrable_abs_div_pow hS (index r) (h0 r) n
  have hsum : Integrable (fun w : EuclideanSpace ℝ A =>
      1 + ∑ r, |w (index r) / √(S (index r) (index r))| ^ n) (multivariateGaussian 0 S) :=
    (integrable_const _).add (integrable_finsetSum _ fun r _ => (hm r).1)
  have hpt (w : EuclideanSpace ℝ A) : |∏ r, w (index r)| ≤
      (1 + ∑ r, |w (index r) / √(S (index r) (index r))| ^ n) *
        ∏ r, √(S (index r) (index r)) := by
    have hs (r : α) : 0 < √(S (index r) (index r)) := Real.sqrt_pos.2 (h0 r)
    have hfac : ∏ r, w (index r) = (∏ r, w (index r) / √(S (index r) (index r))) *
        ∏ r, √(S (index r) (index r)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun r _ => (div_mul_cancel₀ _ (hs r).ne').symm
    rw [hfac, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun r _ => (hs r).le), Finset.abs_prod]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun r _ => (hs r).le)
    rcases isEmpty_or_nonempty α with hα | hα
    · simp
    obtain ⟨r₀, hr₀⟩ := Finite.exists_max fun r => |w (index r) / √(S (index r) (index r))|
    calc _ ≤ ∏ _r : α, |w (index r₀) / √(S (index r₀) (index r₀))| :=
          Finset.prod_le_prod₀ (fun r _ => abs_nonneg _) fun r _ => hr₀ r
      _ = |w (index r₀) / √(S (index r₀) (index r₀))| ^ n := by simp [n]
      _ ≤ ∑ r, |w (index r) / √(S (index r) (index r))| ^ n :=
          Finset.single_le_sum (f := fun r => |w (index r) / √(S (index r) (index r))| ^ n)
            (fun r _ => by positivity) (Finset.mem_univ r₀)
      _ ≤ _ := le_add_of_nonneg_left zero_le_one
  refine (integral_mono_of_nonneg (ae_of_all _ fun w => abs_nonneg _) (hsum.mul_const _)
    (ae_of_all _ hpt)).trans_eq ?_
  rw [integral_mul_const, integral_add (integrable_const _)
    (integrable_finsetSum _ fun r _ => (hm r).1), integral_finsetSum _ fun r _ => (hm r).1]
  simp [(hm _).2, n]

/-- **Integrability of a correlator of one neuron.** A product of preactivations of one neuron is
integrable if the product of the corresponding standard deviations `√Ĝ` is integrable under the law
of the previous layer. -/
theorem integrable_prod_bind_multivariateGaussian (ν : Measure (A → ι → ℝ))
    (p : InitHyperparams) {σ : ℝ → ℝ} (hσ : Measurable σ) {α : Type*} [Fintype α] (index : α → A)
    (hint : Integrable (fun z => ∏ r, √(stochasticMetric p σ z (index r) (index r))) ν) :
    Integrable (fun w : EuclideanSpace ℝ A => ∏ r, w (index r))
      (ν.bind fun z => multivariateGaussian 0 (stochasticMetric p σ z)) := by
  let K : Kernel (A → ι → ℝ) (EuclideanSpace ℝ A) :=
    ⟨fun z => multivariateGaussian 0 (stochasticMetric p σ z),
      measurable_multivariateGaussian_stochasticMetric p hσ⟩
  have hm : StronglyMeasurable fun w : EuclideanSpace ℝ A => ∏ r, w (index r) :=
    (by fun_prop : Continuous _).stronglyMeasurable
  refine (Measure.integrable_comp_iff (κ := K) hm.aestronglyMeasurable).2
    ⟨ae_of_all _ fun z => integrable_finset_prod_gaussian_coordinate
      (multivariateGaussian 0 (stochasticMetric p σ z)) _ _, ?_⟩
  refine (hint.const_mul (1 + Fintype.card α * ∫ x, |x| ^ Fintype.card α ∂gaussianReal 0 1)).mono'
    hm.norm.integral_kernel.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact integral_abs_prod_multivariateGaussian_le (stochasticMetric_posSemidef p σ z) index

omit [Fintype A] [DecidableEq A] in
/-- The law of the next layer on the samples `index r` is the law of the next layer above the batch
restricted to these samples. -/
theorem map_reindex_nextLayerLaw (ν : Measure (A → ι → ℝ)) (p : InitHyperparams) {σ : ℝ → ℝ}
    (hσ : Measurable σ) (κ : Type*) [Fintype κ] {α : Type*} (index : α → A) :
    (nextLayerLaw ν p σ κ).map (fun w j => WithLp.toLp 2 fun r => (w j).ofLp (index r)) =
      nextLayerLaw (ν.map fun z r => z (index r)) p σ κ := by
  have hg : Measurable fun (z : A → ι → ℝ) (r : α) => z (index r) := by fun_prop
  have hF := measurable_batchPreactivation_comp (A := A) (ι := ι) hσ κ
  have hF' := measurable_batchPreactivation_comp (A := α) (ι := ι) hσ κ
  have hh : Measurable fun (w : κ → EuclideanSpace ℝ A) (j : κ) =>
      (WithLp.toLp 2 fun r => (w j).ofLp (index r) : EuclideanSpace ℝ α) := by fun_prop
  rw [nextLayerLaw_eq_map_prod ν p hσ, nextLayerLaw_eq_map_prod _ p hσ, Measure.map_map hh hF]
  ext s hs
  rw [Measure.map_apply (hh.comp hF) hs, Measure.map_apply hF' hs]
  rw [Measure.prod_apply ((hh.comp hF) hs), Measure.prod_apply (hF' hs),
    lintegral_map (measurable_measure_prodMk_left (hF' hs)) hg]
  rfl

omit [Fintype A] [DecidableEq A] in
/-- The map that restricts a family of preactivations to the samples `index r` is measurable. -/
theorem measurable_toLp_reindex {α : Type*} (index : α → A) :
    Measurable fun w : EuclideanSpace ℝ A =>
      (WithLp.toLp 2 fun r => w.ofLp (index r) : EuclideanSpace ℝ α) :=
  (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun r =>
    (measurable_pi_apply (index r)).comp (WithLp.measurable_ofLp 2 _))

omit [Fintype A] [DecidableEq A] in
/-- The law of one neuron of the next layer on the samples `index r` is the law of this neuron above
the batch restricted to these samples. -/
theorem map_reindex_map_eval_nextLayerLaw (ν : Measure (A → ι → ℝ)) (p : InitHyperparams)
    {σ : ℝ → ℝ} (hσ : Measurable σ) {κ : Type*} [Fintype κ] (j₀ : κ) {α : Type*} (index : α → A) :
    ((nextLayerLaw ν p σ κ).map fun w => w j₀).map
        (fun w => WithLp.toLp 2 fun r => w.ofLp (index r)) =
      (nextLayerLaw (ν.map fun z r => z (index r)) p σ κ).map fun w => w j₀ := by
  have hh := measurable_toLp_reindex index
  have hh' : Measurable fun (w : κ → EuclideanSpace ℝ A) (j : κ) =>
      (WithLp.toLp 2 fun r => (w j).ofLp (index r) : EuclideanSpace ℝ α) :=
    Measurable.of_eval fun j => hh.comp (measurable_pi_apply j)
  rw [← map_reindex_nextLayerLaw ν p hσ, Measure.map_map (measurable_pi_apply j₀) hh',
    Measure.map_map hh (measurable_pi_apply j₀)]
  rfl

omit [Fintype A] [DecidableEq A] in
/-- **Wick formula for one neuron of an arbitrary layer.**

Fix one neuron `j₀` of the next layer. The correlator of its preactivations on a finite family of
samples, under the law `nextLayerLaw`, is the average over the previous layer of the Wick sum in the
stochastic metric. If the number of factors is odd, both sides vanish. This is the formula of the
source for one neuron.

The hypothesis `hint` holds if and only if the product of the preactivations is integrable, by the
two-sided comparison of a Gaussian product moment with the product of the standard deviations; only
the direction that is needed is proved here. It cannot be omitted, see
`exists_jointMoment_ne_integral_wick_stochasticMetric`.

Source: Roberts--Yaida, arXiv 2106.10165v2, (4.71). -/
theorem integral_coordinateMonomial_eq_wick_stochasticMetric
    (ν : Measure (A → ι → ℝ)) (p : InitHyperparams) {σ : ℝ → ℝ} (hσ : Measurable σ)
    {κ : Type*} [Fintype κ] (j₀ : κ) {α : Type*} [Fintype α] [DecidableEq α] (index : α → A)
    (hint : Integrable (fun z => ∏ r, √(stochasticMetric p σ z (index r) (index r))) ν) :
    jointMoment ((nextLayerLaw ν p σ κ).map fun w => w j₀) (fun r w => w.ofLp (index r)) =
      ∫ z, wick (fun r q => stochasticMetric p σ z (index r) (index q)) Finset.univ ∂ν := by
  -- the formula for the samples `index r` as a finite batch
  have key (ν : Measure (α → ι → ℝ))
      (hint : Integrable (fun z => ∏ r, √(stochasticMetric p σ z r r)) ν) :
      jointMoment ((nextLayerLaw ν p σ κ).map fun w => w j₀) (fun r w => w.ofLp r) =
        ∫ z, wick (fun r q => stochasticMetric p σ z r q) Finset.univ ∂ν := by
    have hi := integrable_prod_bind_multivariateGaussian ν p hσ id hint
    let K : Kernel (α → ι → ℝ) (EuclideanSpace ℝ α) :=
      ⟨fun z => multivariateGaussian 0 (stochasticMetric p σ z),
        measurable_multivariateGaussian_stochasticMetric p hσ⟩
    have hK : (ν.bind fun z => multivariateGaussian 0 (stochasticMetric p σ z)) =
        (K ∘ₖ Kernel.const Unit ν) () := by
      rw [Kernel.comp_apply, Kernel.const_apply]
      rfl
    rw [map_eval_nextLayerLaw ν p hσ, jointMoment_def, blockMoment_def]
    rw [hK, Kernel.integral_comp (hK ▸ hi), Kernel.const_apply]
    have hz (z : α → ι → ℝ) := integral_prod_multivariateGaussian_centered_eq_wick
      0 (stochasticMetric p σ z) (stochasticMetric_posSemidef p σ z) id
    simp only [jointMoment_def, blockMoment_def, PiLp.zero_apply, sub_zero] at hz
    exact integral_congr_ae (ae_of_all _ hz)
  have hg : Measurable fun (z : A → ι → ℝ) (r : α) => z (index r) := by fun_prop
  have hsq : Measurable fun z : α → ι → ℝ => ∏ r, √(stochasticMetric p σ z r r) := by
    simp only [stochasticMetric_apply]
    fun_prop
  have hwick : Measurable fun z : α → ι → ℝ =>
      wick (fun r q => stochasticMetric p σ z r q) Finset.univ := by
    simp only [wick_def, Finpartition.pairingSum_def, Finpartition.blockProduct_def,
      pairWeight_def, stochasticMetric_apply]
    fun_prop
  have h := key (ν.map fun z r => z (index r))
    ((integrable_map_measure hsq.aestronglyMeasurable hg.aemeasurable).2 hint)
  rw [← map_reindex_map_eval_nextLayerLaw ν p hσ, integral_map hg.aemeasurable
    hwick.aestronglyMeasurable] at h
  rw [jointMoment_def, blockMoment_def] at h ⊢
  rw [integral_map (measurable_toLp_reindex index).aemeasurable (by fun_prop)] at h
  exact h

/-- If the variance of the weights is not zero, then almost surely each weight is different from
zero. -/
theorem ae_weight_ne_zero_layerGaussianInit {κ : Type*} [Fintype κ] {p : InitHyperparams}
    (hp : scaledWeightVariance p ι ≠ 0) (j : κ) (i : ι) :
    ∀ᵐ q ∂layerGaussianInit p ι κ, q.1 j i ≠ 0 := by
  have hm : Measurable fun q : LayerParams ι κ => q.1 j i := by fun_prop
  refine ae_of_ae_map (p := fun t : ℝ => t ≠ 0) hm.aemeasurable ?_
  rw [map_weight_layerGaussianInit]
  have := nullSingletonClass_gaussianReal (μ := 0) hp
  exact Measure.ae_ne _ 0

/-- **The moment hypothesis of the Wick formula cannot be omitted.** Let `t = 1 / u` with `u`
uniform on `(0, 1]`, and let the previous layer have two neurons with the values `(t, 1)` on the
first sample and `(0, 1)` on the second. For the identity activation, no bias and weights of
variance one, the entry of the stochastic metric for the two samples is `1`, so the right side of
the formula for two factors is `1`. The preactivations of a neuron are `t g + h` and `h` with
independent standard Gaussian variables `g` and `h`. Their product is not integrable, so the left
side is `0`. -/
theorem exists_jointMoment_ne_integral_wick_stochasticMetric :
    ∃ (ν : Measure (Fin 2 → Fin 2 → ℝ)) (p : InitHyperparams), IsProbabilityMeasure ν ∧
      jointMoment ((nextLayerLaw ν p id Unit).map fun w => w ()) (fun r : Fin 2 => fun w => w r) ≠
        ∫ z, wick (fun r q : Fin 2 => stochasticMetric p id z r q) Finset.univ ∂ν := by
  let x : ℝ → Fin 2 → Fin 2 → ℝ := fun u => ![![u⁻¹, 1], ![0, 1]]
  have hx : Measurable x := by
    refine Measurable.of_eval fun a => Measurable.of_eval fun i => ?_
    fin_cases a <;> fin_cases i <;> (simp only [x]; fun_prop)
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  have hμ : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  let p : InitHyperparams := ⟨0, 2⟩
  have hp : scaledWeightVariance p (Fin 2) = 1 := by simp [scaledWeightVariance, p]
  have hν : IsProbabilityMeasure (μ.map x) :=
    (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).2 hμ
  refine ⟨μ.map x, p, hν, ?_⟩
  -- the right side is one
  have hR : ∫ z, wick (fun r q : Fin 2 => stochasticMetric p id z r q) Finset.univ ∂μ.map x =
      1 := by
    have hw (z : Fin 2 → Fin 2 → ℝ) := wick_pair (fun r q : Fin 2 => stochasticMetric p id z r q)
      (fun r q => (stochasticMetric_posSemidef p id z).isHermitian.apply _ _)
      (show (0 : Fin 2) ≠ 1 by decide)
    rw [show ({0, 1} : Finset (Fin 2)) = Finset.univ by decide] at hw
    simp only [hw]
    rw [integral_map hx.aemeasurable (measurable_stochasticMetric p
      measurable_id).eval_matrix.aestronglyMeasurable]
    simp [stochasticMetric_apply, hp, p, x]
  -- the left side is zero, because the product is not integrable
  have hL : ¬ Integrable (fun w : EuclideanSpace ℝ (Fin 2) => ∏ r, w r)
      ((nextLayerLaw (μ.map x) p id Unit).map fun w => w ()) := by
    intro h
    rw [nextLayerLaw_eq_map_prod _ p measurable_id] at h
    have h1 := ((h.comp_measurable (measurable_pi_apply ())).comp_measurable
      (measurable_batchPreactivation_comp measurable_id Unit)).prod_left_ae
    have hW := ae_weight_ne_zero_layerGaussianInit (κ := Unit) (hp.trans_ne one_ne_zero) ()
    have hb : ∀ᵐ q ∂layerGaussianInit p (Fin 2) Unit, q.2 () = 0 := by
      have hm : Measurable fun q : LayerParams (Fin 2) Unit => q.2 () := by fun_prop
      refine ae_of_ae_map (p := fun t : ℝ => t = 0) hm.aemeasurable ?_
      rw [map_bias_layerGaussianInit]
      simp [p, ae_dirac_eq]
    obtain ⟨q, hq, h0, h1, hq2⟩ := (h1.and ((hW 0).and ((hW 1).and hb))).exists
    have hu := hq.comp_measurable hx
    have hu2 : Integrable (fun u : ℝ => u⁻¹) μ := by
      refine ((hu.sub (integrable_const (q.1 () 1 * q.1 () 1))).const_mul
        (q.1 () 0 * q.1 () 1)⁻¹).congr (ae_of_all _ fun u => ?_)
      simp only [Function.comp_apply, Pi.sub_apply, Fin.prod_univ_two, batchPreactivation,
        DenseLayer.preactivation_apply, DenseLayer.ofParams_def, Fin.sum_univ_two, hq2, x, id_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
      ring
    have h01 := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hu2
    simp at h01
  rw [hR, jointMoment_def, blockMoment_def, integral_undef hL]
  exact zero_ne_one

end RGFlow
