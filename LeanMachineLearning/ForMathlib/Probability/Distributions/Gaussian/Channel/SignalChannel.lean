/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Bayes.Estimation
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedMeasurable
public import TauCeti.MeasureTheory.Measure.PiWithDensity
public import TauCeti.Probability.Distributions.Gaussian.Basic
public import TauCeti.Probability.Kernel.Posterior
public import Mathlib.MeasureTheory.Measure.Tilted
public import TauCeti.MeasureTheory.Measure.Tilted

/-!
# Additive unit-variance Gaussian channels: posterior and Nishimori identity

For a signal map `g : α → κ → ℝ` into a finite family of coordinates, the channel observes
`Y k = g x k + z k` with `z` i.i.d. `N(0, 1)`. The spike-Wigner and spike-Wishart models of
Chapter 8 and the scalar denoising channel of Chapter 7 are instances.

## Main definitions

* `ProbabilityTheory.gaussianSignalKernel`: the channel `x ↦ ∏ k, N(g x k, 1)`.

## Main results

* `ProbabilityTheory.ae_eq_posterior_gaussianSignal`: the posterior of a prior `ν` given the
  observation is `ν.tilted (fun x => ∑ k, (y k * g x k - g x k ^ 2 / 2))`.
* `ProbabilityTheory.integral_tilted_gaussianSignal_pair_eq`: the two-replica Nishimori identity
  for this posterior, in the coordinates `(x₀, z)` of the planted model.

## References

* F. Krzakala and L. Zdeborová, *Statistical physics of inference*, Chapter 8, Section 8.2.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

/-! ### General posterior for additive unit-variance Gaussian channels -/

section GaussianSignalPosterior

variable {α κ : Type*} [MeasurableSpace α] [Fintype κ]

omit [MeasurableSpace α] in
/-- Factorization of the unit-variance product Gaussian density `∏ k, N(g x k, 1)(y k)`. -/
theorem prod_gaussianPDFReal_signal_eq (g : α → κ → ℝ) (x : α) (y : κ → ℝ) :
    (∏ k : κ, gaussianPDFReal (g x k) 1 (y k)) =
      (√(2 * π))⁻¹ ^ Fintype.card κ * exp (-(∑ k : κ, y k ^ 2) / 2) *
        exp (∑ k, (y k * g x k - g x k ^ 2 / 2)) := by
  have hpt (k : κ) : gaussianPDFReal (g x k) 1 (y k) =
      (√(2 * π))⁻¹ * exp (-(y k ^ 2) / 2) * exp (y k * g x k - g x k ^ 2 / 2) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, mul_assoc]
    rw [← exp_add]
    congr 2
    ring
  simp_rw [hpt, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum,
    ← Finset.sum_div, ← Finset.sum_neg_distrib]

omit [MeasurableSpace α] in
/-- Completing the square bounds the energy by half the squared norm of the observation. -/
theorem gaussianSignalEnergy_le (g : α → κ → ℝ) (y : κ → ℝ) (x : α) :
    (∑ k, (y k * g x k - g x k ^ 2 / 2)) ≤ ∑ k : κ, y k ^ 2 / 2 :=
  Finset.sum_le_sum fun k _ => by linarith [sq_nonneg (g x k - y k)]

/-- **General posterior for an additive unit-variance Gaussian channel:** let `ν` be a
probability prior on a standard Borel space `α`, `g : α → κ → ℝ` measurable, and
`κ_ch x = ∏ k, N(g x k, 1)`. If a Markov kernel `η` satisfies
`η y = ν.tilted (gaussianSignalEnergy g y)` for every `y`, then `η =ᵐ[κ_ch ∘ₘ ν] κ_ch†ν`. -/
theorem ae_eq_posterior_gaussianSignal [StandardBorelSpace α] [Nonempty α] {ν : Measure α}
    [IsProbabilityMeasure ν] {g : α → κ → ℝ} (hg : Measurable g)
    {κ_ch : Kernel α (κ → ℝ)} [IsMarkovKernel κ_ch]
    (hκ : ∀ x, κ_ch x = Measure.pi fun k : κ => gaussianReal (g x k) 1)
    {η : Kernel (κ → ℝ) α} [IsMarkovKernel η]
    (hη : ∀ y, η y = ν.tilted ((fun x => ∑ k, (y k * g x k - g x k ^ 2 / 2)))) :
    η =ᵐ[κ_ch ∘ₘ ν] κ_ch†ν := by
  let L : α → (κ → ℝ) → ℝ≥0∞ := fun x y =>
    ENNReal.ofReal (∏ k : κ, gaussianPDFReal (g x k) 1 (y k))
  let pre : (κ → ℝ) → ℝ≥0∞ := fun y =>
    ENNReal.ofReal ((√(2 * π))⁻¹ ^ Fintype.card κ * exp (-(∑ k : κ, y k ^ 2) / 2))
  let Z : (κ → ℝ) → ℝ := fun y => ∫ x, exp (∑ k, (y k * g x k - g x k ^ 2 / 2)) ∂ν
  have hgk (k : κ) : Measurable fun x => g x k := (measurable_pi_apply k).comp hg
  have hEm (y : κ → ℝ) : Measurable fun x => ∑ k, (y k * g x k - g x k ^ 2 / 2) := by fun_prop
  have hL_meas : Measurable (Function.uncurry L) := by
    refine Measurable.ennreal_ofReal (Finset.measurable_prod Finset.univ fun k _ => ?_)
    have h1 : Measurable fun p : α × (κ → ℝ) => g p.1 k := (hgk k).comp measurable_fst
    have h2 : Measurable fun p : α × (κ → ℝ) => p.2 k :=
      (measurable_pi_apply k).comp measurable_snd
    exact measurable_const.mul (Measurable.exp
      ((((h2.sub h1).pow_const 2).neg).div_const (2 * (1 : ℝ≥0))))
  have hκ_dens (x : α) : κ_ch x = volume.withDensity (L x) := by
    have hpi : Measure.pi (fun k : κ => gaussianReal (g x k) 1) =
        volume.withDensity fun y : κ → ℝ => ∏ k : κ, gaussianPDF (g x k) 1 (y k) := by
      have hsf (k : κ) : SigmaFinite ((volume : Measure ℝ).withDensity
          (gaussianPDF (g x k) 1)) := by
        rw [← gaussianReal_of_var_ne_zero (g x k) one_ne_zero]; infer_instance
      rw [show (fun k : κ => gaussianReal (g x k) 1) =
          fun k : κ => volume.withDensity (gaussianPDF (g x k) 1)
          from funext fun k => gaussianReal_of_var_ne_zero (g x k) one_ne_zero]
      exact TauCeti.pi_withDensity (fun _ : κ => (volume : Measure ℝ))
        (fun k : κ => measurable_gaussianPDF (g x k) 1)
    rw [hκ x, hpi]
    refine congrArg (volume.withDensity ·) (funext fun y => ?_)
    exact (ENNReal.ofReal_prod_of_nonneg fun k _ => gaussianPDFReal_nonneg (g x k) 1 (y k)).symm
  have hZ_pos (y : κ → ℝ) : 0 < Z y :=
    integral_exp_pos_of_ae_le (hEm y).aemeasurable (ae_of_all _ (gaussianSignalEnergy_le g y))
  have hη_dens (y : κ → ℝ) :
      η y = ν.withDensity fun x =>
        ENNReal.ofReal (exp (∑ k, (y k * g x k - g x k ^ 2 / 2)) / Z y) := by
    ext s hs
    rw [hη y, tilted_apply' ν ((fun x => ∑ k, (y k * g x k - g x k ^ 2 / 2))) hs,
        withDensity_apply _ hs]
  refine ae_eq_posterior_of_mul_eq_mul (μ := ν) (ν := ν) (ρ := volume)
    (p := fun _ => 1) (L := L)
    (f := fun y x => ENNReal.ofReal (exp (∑ k, (y k * g x k - g x k ^ 2 / 2)) / Z y))
    (q := fun y => pre y * ENNReal.ofReal (Z y))
    aemeasurable_const hL_meas.aemeasurable (by simp) (.of_forall hκ_dens) (.of_forall hη_dens)
    (.of_forall fun y => .of_forall fun x => ?_)
  have hpre : 0 ≤ (√(2 * π))⁻¹ ^ Fintype.card κ * exp (-(∑ k : κ, y k ^ 2) / 2) := by
    positivity
  simp only [one_mul, L, prod_gaussianPDFReal_signal_eq g x y, pre]
  rw [ENNReal.ofReal_mul hpre, mul_assoc, ← ENNReal.ofReal_mul (hZ_pos y).le,
    mul_div_cancel₀ _ (hZ_pos y).ne']

/-- The additive unit-variance Gaussian channel kernel `x ↦ ∏ k, N(g x k, 1)`. -/
def gaussianSignalKernel (g : α → κ → ℝ) : Kernel α (κ → ℝ) :=
  (Kernel.id ×ₖ Kernel.const α (Measure.pi fun _ : κ => gaussianReal 0 1)).map
    fun p k => g p.1 k + p.2 k

/-- Unfolding lemma for `gaussianSignalKernel`. -/
theorem gaussianSignalKernel_def (g : α → κ → ℝ) :
    gaussianSignalKernel g =
      (Kernel.id ×ₖ Kernel.const α (Measure.pi fun _ : κ => gaussianReal 0 1)).map
        fun p k => g p.1 k + p.2 k :=
  (rfl)

omit [Fintype κ] in
theorem measurable_signal_add_noise {g : α → κ → ℝ} (hg : Measurable g) :
    Measurable fun p : α × (κ → ℝ) => fun k : κ => g p.1 k + p.2 k :=
  Measurable.of_eval fun k =>
    ((measurable_pi_apply k).comp (hg.comp measurable_fst)).add
      ((measurable_pi_apply k).comp measurable_snd)

/-- Applying `gaussianSignalKernel g` at `x` yields `∏ k, N(g x k, 1)`. -/
theorem gaussianSignalKernel_apply {g : α → κ → ℝ} (hg : Measurable g) (x : α) :
    gaussianSignalKernel g x = Measure.pi fun k : κ => gaussianReal (g x k) 1 := by
  simp only [gaussianSignalKernel_def, Kernel.map_apply _ (measurable_signal_add_noise hg),
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply]
  rw [Measure.dirac_prod, Measure.map_map (measurable_signal_add_noise hg) measurable_prodMk_left]
  conv_rhs => rw [pi_gaussianReal_one_eq_map_add fun k => g x k]
  rfl

theorem isMarkovKernel_gaussianSignalKernel {g : α → κ → ℝ} (hg : Measurable g) :
    IsMarkovKernel (gaussianSignalKernel g) :=
  ⟨fun x => by rw [gaussianSignalKernel_apply hg]; infer_instance⟩

theorem measurable_gaussianSignalEnergy {g : α → κ → ℝ} (hg : Measurable g) :
    Measurable (Function.uncurry fun (y : κ → ℝ) (x : α) => (∑ k, (y k * g x k - g x k ^ 2 / 2))) :=
  Finset.measurable_sum Finset.univ fun k _ =>
    (((measurable_pi_apply k).comp measurable_fst).mul
        ((measurable_pi_apply k).comp (hg.comp measurable_snd))).sub
      ((((measurable_pi_apply k).comp (hg.comp measurable_snd)).pow_const 2).div_const 2)

theorem isProbabilityMeasure_tilted_gaussianSignalEnergy {ν : Measure α} [IsFiniteMeasure ν]
    [NeZero ν]
    {g : α → κ → ℝ} (hg : Measurable g) (y : κ → ℝ) :
    IsProbabilityMeasure (ν.tilted ((fun x => ∑ k, (y k * g x k - g x k ^ 2 / 2)))) :=
  isProbabilityMeasure_tilted_of_ae_le (C := ∑ k : κ, y k ^ 2 / 2)
    (measurable_gaussianSignalEnergy hg |>.comp (measurable_const.prodMk measurable_id)
      |>.aemeasurable)
    (.of_forall (gaussianSignalEnergy_le g y))

/-- The posterior kernel `y ↦ ν.tilted (fun x => ∑ k, (y k * g x k - g x k ^ 2 / 2))`. -/
def gaussianSignalPosteriorKernel (ν : Measure α) {g : α → κ → ℝ}
    (hg : Measurable g) : Kernel (κ → ℝ) α where
  toFun y := ν.tilted ((fun x => ∑ k, (y k * g x k - g x k ^ 2 / 2)))
  measurable' := ν.measurable_tilted (measurable_gaussianSignalEnergy hg)

theorem gaussianSignalPosteriorKernel_apply (ν : Measure α)
    {g : α → κ → ℝ} (hg : Measurable g) (y : κ → ℝ) :
    gaussianSignalPosteriorKernel ν hg y = ν.tilted ((fun x => ∑ k, (y k * g x k - g x k ^ 2 /
        2))) :=
  rfl

instance isMarkovKernel_gaussianSignalPosteriorKernel (ν : Measure α) [IsProbabilityMeasure ν]
    {g : α → κ → ℝ} (hg : Measurable g) : IsMarkovKernel (gaussianSignalPosteriorKernel ν hg) :=
  ⟨fun y => isProbabilityMeasure_tilted_gaussianSignalEnergy hg y⟩

/-- **The joint law of the planted model**: the signal `x ∼ ν` and the observation `g x + z`, with
independent standard Gaussian noise `z`, have the joint law `ν ⊗ₘ gaussianSignalKernel g`. -/
theorem measurePreserving_signal_add_noise {ν : Measure α} [IsProbabilityMeasure ν]
    {g : α → κ → ℝ} (hg : Measurable g) :
    MeasurePreserving (fun p : α × (κ → ℝ) => (p.1, fun k => g p.1 k + p.2 k))
      (ν.prod (Measure.pi fun _ : κ => gaussianReal 0 1)) (ν ⊗ₘ gaussianSignalKernel g) := by
  have hm : Measurable fun p : α × (κ → ℝ) => (p.1, fun k : κ => g p.1 k + p.2 k) :=
    measurable_fst.prodMk (measurable_signal_add_noise hg)
  have := isMarkovKernel_gaussianSignalKernel hg
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply hm hs, Measure.prod_apply (hm hs)]
  refine lintegral_congr fun x => ?_
  rw [gaussianSignalKernel_apply hg x, pi_gaussianReal_one_eq_map_add fun k => g x k,
    Measure.map_apply (f := fun z : κ → ℝ => fun j => g x j + z j)
      (Measurable.of_eval fun k => measurable_const.add (measurable_pi_apply k))
      (measurable_prodMk_left hs)]
  rfl

/-- The joint law of the planted model: integrating against `ν ⊗ₘ gaussianSignalKernel g` is
integrating against `ν × (∏ k, N(0, 1))` with `y k = g x k + z k`. -/
theorem integral_compProd_gaussianSignalKernel {ν : Measure α} [IsProbabilityMeasure ν]
    {g : α → κ → ℝ} (hg : Measurable g) {f : α × (κ → ℝ) → ℝ} (hf : StronglyMeasurable f) :
    ∫ p, f p ∂(ν ⊗ₘ gaussianSignalKernel g) =
      ∫ p : α × (κ → ℝ), f (p.1, fun k => g p.1 k + p.2 k)
        ∂ν.prod (Measure.pi fun _ : κ => gaussianReal 0 1) := by
  have h := measurePreserving_signal_add_noise (ν := ν) hg
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]

/-- Integrals against a kernel evaluated at a measurable function of the parameter are strongly
measurable in the parameter. -/
theorem stronglyMeasurable_integral_kernel_comp {β γ : Type*} [MeasurableSpace β]
    [MeasurableSpace γ] (K : Kernel β α) [IsSFiniteKernel K] {φ : γ → β} (hφ : Measurable φ)
    {F : γ → α → ℝ} (hF : StronglyMeasurable (Function.uncurry F)) :
    StronglyMeasurable fun c => ∫ x, F c x ∂K (φ c) :=
  StronglyMeasurable.integral_kernel_prod_right (κ := K.comap φ hφ) hF

/-- The pair of an observation and a sample of its posterior law has the same joint law as the pair
of an observation and the signal. -/
private theorem compProd_gaussianSignalPosteriorKernel [StandardBorelSpace α] [Nonempty α]
    {ν : Measure α} [IsProbabilityMeasure ν] {g : α → κ → ℝ} (hg : Measurable g) :
    (gaussianSignalKernel g ∘ₘ ν) ⊗ₘ gaussianSignalPosteriorKernel ν hg =
      (ν ⊗ₘ gaussianSignalKernel g).map Prod.swap := by
  have := isMarkovKernel_gaussianSignalKernel hg
  rw [Measure.compProd_congr (ae_eq_posterior_gaussianSignal hg (gaussianSignalKernel_apply hg)
    fun y => rfl), compProd_posterior_eq_map_swap]

/-- **Nishimori identity for any additive unit-variance Gaussian channel**: under the planted
model, the signal `x₀` can be replaced by a posterior sample `x`, also in functions of the
observation `y = g x₀ + z`: `𝔼 F(x₀, y) = 𝔼 ⟨F(x, y)⟩`. The function `F` is measurable, and
`F(x₀, y)` is integrable in the planted model. Then `⟨F(x, y)⟩` is integrable too. -/
theorem integrable_and_integral_tilted_gaussianSignal_eq [StandardBorelSpace α] [Nonempty α]
    {ν : Measure α} [IsProbabilityMeasure ν] {g : α → κ → ℝ} (hg : Measurable g)
    {F : α → (κ → ℝ) → ℝ} (hF : Measurable (Function.uncurry F))
    (hFi : Integrable (fun p : α × (κ → ℝ) => F p.1 fun k => g p.1 k + p.2 k)
      (ν.prod (Measure.pi fun _ : κ => gaussianReal 0 1))) :
    Integrable (fun p : α × (κ → ℝ) => ∫ x, F x (fun k => g p.1 k + p.2 k)
        ∂ν.tilted ((fun y x => ∑ k, (y k * g x k - g x k ^ 2 / 2)) fun k => g p.1 k + p.2 k))
      (ν.prod (Measure.pi fun _ : κ => gaussianReal 0 1)) ∧
    ∫ p : α × (κ → ℝ), F p.1 (fun k => g p.1 k + p.2 k)
        ∂ν.prod (Measure.pi fun _ : κ => gaussianReal 0 1) =
      ∫ p : α × (κ → ℝ),
        (∫ x, F x (fun k => g p.1 k + p.2 k)
          ∂ν.tilted ((fun y x => ∑ k, (y k * g x k - g x k ^ 2 / 2))
            fun k => g p.1 k + p.2 k))
        ∂ν.prod (Measure.pi fun _ : κ => gaussianReal 0 1) := by
  have := isMarkovKernel_gaussianSignalKernel hg
  set κ_ch := gaussianSignalKernel g with hκ_ch
  set η := gaussianSignalPosteriorKernel ν hg with hη
  have hT := measurePreserving_signal_add_noise (ν := ν) hg
  have hsnd : (ν ⊗ₘ κ_ch).map Prod.snd = κ_ch ∘ₘ ν := Measure.snd_compProd ν κ_ch
  have hswap : (κ_ch ∘ₘ ν) ⊗ₘ η = (ν ⊗ₘ κ_ch).map Prod.swap :=
    compProd_gaussianSignalPosteriorKernel hg
  have hFs : StronglyMeasurable fun q : (κ → ℝ) × α => F q.2 q.1 :=
    (hF.comp measurable_swap).stronglyMeasurable
  have hG : StronglyMeasurable fun y : κ → ℝ => ∫ x, F x y ∂η y :=
    stronglyMeasurable_integral_kernel_comp η measurable_id (F := fun y x => F x y) hFs
  have hi : Integrable (fun q : (κ → ℝ) × α => F q.2 q.1) ((κ_ch ∘ₘ ν) ⊗ₘ η) := by
    rw [hswap, integrable_map_measure hFs.aestronglyMeasurable measurable_swap.aemeasurable]
    exact (hT.integrable_comp hF.stronglyMeasurable.aestronglyMeasurable).1 hFi
  have hGi : Integrable (fun p : α × (κ → ℝ) => ∫ x, F x p.2 ∂η p.2) (ν ⊗ₘ κ_ch) :=
    (integrable_map_measure hG.aestronglyMeasurable measurable_snd.aemeasurable).1
      (hsnd ▸ hi.integral_compProd)
  refine ⟨(hT.integrable_comp hGi.aestronglyMeasurable).2 hGi, ?_⟩
  have hjoint : ∫ p, F p.1 p.2 ∂(ν ⊗ₘ κ_ch) = ∫ p, (∫ x, F x p.2 ∂η p.2) ∂(ν ⊗ₘ κ_ch) := by
    have h1 : ∫ p, F p.1 p.2 ∂(ν ⊗ₘ κ_ch) = ∫ q, F q.2 q.1 ∂((κ_ch ∘ₘ ν) ⊗ₘ η) := by
      rw [hswap, integral_map measurable_swap.aemeasurable hFs.aestronglyMeasurable]
      rfl
    rw [h1, Measure.integral_compProd hi, ← hsnd]
    exact integral_map measurable_snd.aemeasurable hG.aestronglyMeasurable
  have e1 := integral_compProd_gaussianSignalKernel (ν := ν) hg (f := fun p => F p.1 p.2)
    hF.stronglyMeasurable
  have e2 := integral_compProd_gaussianSignalKernel (ν := ν) hg
    (f := fun p => ∫ x, F x p.2 ∂η p.2) (hG.comp_measurable measurable_snd)
  exact e1.symm.trans (hjoint.trans e2)

/-- **Two-replica Nishimori identity for any additive unit-variance Gaussian channel**
(Krzakala--Zdeborová, Corollary 1 of Section 8.4): for a probability prior `ν` on a standard Borel
space `α`, a measurable signal map `g` and a bounded measurable `f : α → α → ℝ`,
`𝔼_{(x₀, z)} ⟨f x₀ x⟩ = 𝔼_{(x₀, z)} ⟨⟨f x₁ x₂⟩⟩`, where `⟨·⟩` is the posterior
`ν.tilted (fun x => ∑ k, ((g x₀ + z) k * g x k - g x k ^ 2 / 2))` and `z` is i.i.d. `N(0, 1)`. -/
theorem integral_tilted_gaussianSignal_pair_eq [StandardBorelSpace α] [Nonempty α]
    {ν : Measure α} [IsProbabilityMeasure ν] {g : α → κ → ℝ} (hg : Measurable g)
    {f : α → α → ℝ} (hf : Measurable (Function.uncurry f)) {B : ℝ}
    (hB : ∀ x₁ x₂, |f x₁ x₂| ≤ B) :
    ∫ p : α × (κ → ℝ),
        (∫ x, f p.1 x ∂ν.tilted ((fun y x => ∑ k, (y k * g x k - g x k ^ 2 / 2)) fun k => g p.1 k
            + p.2 k))
        ∂ν.prod (Measure.pi fun _ : κ => gaussianReal 0 1) =
      ∫ p : α × (κ → ℝ),
        (∫ x₁, ∫ x₂, f x₁ x₂ ∂ν.tilted ((fun y x => ∑ k, (y k * g x k - g x k ^ 2 / 2)) fun k => g
            p.1 k + p.2 k)
          ∂ν.tilted ((fun y x => ∑ k, (y k * g x k - g x k ^ 2 / 2)) fun k => g p.1 k + p.2 k))
        ∂ν.prod (Measure.pi fun _ : κ => gaussianReal 0 1) := by
  have hE : Measurable fun q : (α × (κ → ℝ)) × α =>
      ∑ k, (q.1.2 k * g q.2 k - g q.2 k ^ 2 / 2) := by
    refine Finset.measurable_sum _ fun k _ => ?_
    have h1 : Measurable fun q : (α × (κ → ℝ)) × α => g q.2 k :=
      ((measurable_pi_apply k).comp hg).comp measurable_snd
    exact (((measurable_pi_apply k).comp (measurable_snd.comp measurable_fst)).mul h1).sub
      ((h1.pow_const 2).div_const 2)
  set F := fun (x₀ : α) (y : κ → ℝ) =>
    ∫ x, f x₀ x ∂ν.tilted (fun x => ∑ k, (y k * g x k - g x k ^ 2 / 2)) with hFdef
  have hF : Measurable (Function.uncurry F) :=
    measurable_integral_tilted_dep (μ := ν)
      (e := fun (p : α × (κ → ℝ)) x => ∑ k, (p.2 k * g x k - g x k ^ 2 / 2))
      (Y := fun p x => f p.1 x) hE
      (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hFb (x₀ : α) (y : κ → ℝ) : |F x₀ y| ≤ B := by
    have := isProbabilityMeasure_tilted_gaussianSignalEnergy (ν := ν) hg y
    exact abs_integral_le_of_forall_abs_le _ fun x => hB _ _
  exact (integrable_and_integral_tilted_gaussianSignal_eq hg hF (.of_bound
    (hF.comp (measurable_fst.prodMk (measurable_signal_add_noise hg))).aestronglyMeasurable B
    (ae_of_all _ fun p => (Real.norm_eq_abs _).le.trans (hFb _ _)))).2

end GaussianSignalPosterior

end ProbabilityTheory
