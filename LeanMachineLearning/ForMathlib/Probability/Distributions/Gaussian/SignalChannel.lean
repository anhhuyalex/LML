/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Bayes.Estimation
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BoundedTilted
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedMeasurable
public import TauCeti.MeasureTheory.Measure.PiWithDensity
public import TauCeti.Probability.Distributions.Gaussian.Basic
public import TauCeti.Probability.Kernel.Posterior

/-!
# Additive unit-variance Gaussian channels: posterior and Nishimori identity

For a signal map `g : α → κ → ℝ` into a finite family of coordinates, the channel observes
`Y k = g x k + z k` with `z` i.i.d. `N(0, 1)`. The spike-Wigner and spike-Wishart models of
Chapter 8 and the scalar denoising channel of Chapter 7 are instances.

## Main definitions

* `ProbabilityTheory.gaussianSignalEnergy`: the log-likelihood ratio
  `∑ k, (y k g x k - g x k² / 2)`.
* `ProbabilityTheory.gaussianSignalKernel`: the channel `x ↦ ∏ k, N(g x k, 1)`.

## Main results

* `ProbabilityTheory.ae_eq_posterior_gaussianSignal`: the posterior of a prior `ν` given the
  observation is `ν.tilted (gaussianSignalEnergy g y)`.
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

/-- Joint log-likelihood energy `∑ k, (y k * g x k - g x k ^ 2 / 2)` for observations
`Y k ∼ N(g x k, 1)`. -/
def gaussianSignalEnergy (g : α → κ → ℝ) (y : κ → ℝ) (x : α) : ℝ :=
  ∑ k : κ, (y k * g x k - g x k ^ 2 / 2)

omit [MeasurableSpace α] in
/-- Unfolding lemma for `gaussianSignalEnergy`. -/
theorem gaussianSignalEnergy_def (g : α → κ → ℝ) (y : κ → ℝ) (x : α) :
    gaussianSignalEnergy g y x = ∑ k : κ, (y k * g x k - g x k ^ 2 / 2) :=
  (rfl)

omit [MeasurableSpace α] in
/-- Factorization of the unit-variance product Gaussian density `∏ k, N(g x k, 1)(y k)`. -/
theorem prod_gaussianPDFReal_signal_eq (g : α → κ → ℝ) (x : α) (y : κ → ℝ) :
    (∏ k : κ, gaussianPDFReal (g x k) 1 (y k)) =
      (√(2 * π))⁻¹ ^ Fintype.card κ * exp (-(∑ k : κ, y k ^ 2) / 2) *
        exp (gaussianSignalEnergy g y x) := by
  have hpt (k : κ) : gaussianPDFReal (g x k) 1 (y k) =
      (√(2 * π))⁻¹ * exp (-(y k ^ 2) / 2) * exp (y k * g x k - g x k ^ 2 / 2) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, mul_assoc]
    rw [← exp_add]
    congr 2
    ring
  simp_rw [hpt, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum,
    ← Finset.sum_div, ← Finset.sum_neg_distrib]
  rw [gaussianSignalEnergy_def]

/-- **General posterior for an additive unit-variance Gaussian channel:** let `ν` be a
probability prior on a standard Borel space `α`, `g : α → κ → ℝ` measurable, and
`κ_ch x = ∏ k, N(g x k, 1)`. If a Markov kernel `η` satisfies
`η y = ν.tilted (gaussianSignalEnergy g y)` for every `y`, then `η =ᵐ[κ_ch ∘ₘ ν] κ_ch†ν`. -/
theorem ae_eq_posterior_gaussianSignal [StandardBorelSpace α] [Nonempty α] {ν : Measure α}
    [IsProbabilityMeasure ν] {g : α → κ → ℝ} (hg : Measurable g)
    {κ_ch : Kernel α (κ → ℝ)} [IsMarkovKernel κ_ch]
    (hκ : ∀ x, κ_ch x = Measure.pi fun k : κ => gaussianReal (g x k) 1)
    {η : Kernel (κ → ℝ) α} [IsMarkovKernel η]
    (hη : ∀ y, η y = ν.tilted (gaussianSignalEnergy g y)) :
    η =ᵐ[κ_ch ∘ₘ ν] κ_ch†ν := by
  let L : α → (κ → ℝ) → ℝ≥0∞ := fun x y =>
    ENNReal.ofReal (∏ k : κ, gaussianPDFReal (g x k) 1 (y k))
  let pre : (κ → ℝ) → ℝ≥0∞ := fun y =>
    ENNReal.ofReal ((√(2 * π))⁻¹ ^ Fintype.card κ * exp (-(∑ k : κ, y k ^ 2) / 2))
  let Z : (κ → ℝ) → ℝ := fun y => ∫ x, exp (gaussianSignalEnergy g y x) ∂ν
  have hgk (k : κ) : Measurable fun x => g x k := (measurable_pi_apply k).comp hg
  have hEm (y : κ → ℝ) : Measurable (gaussianSignalEnergy g y) :=
    Finset.measurable_sum Finset.univ fun k _ =>
      (measurable_const.mul (hgk k)).sub (((hgk k).pow_const 2).div_const 2)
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
  have hf_meas (y : κ → ℝ) :
      Measurable fun x => ENNReal.ofReal (exp (gaussianSignalEnergy g y x) / Z y) :=
    ((hEm y).exp.div_const _).ennreal_ofReal
  have hZ_pos (y : κ → ℝ) : 0 < Z y := by
    have hle (x : α) : gaussianSignalEnergy g y x ≤ ∑ k : κ, y k ^ 2 / 2 :=
      Finset.sum_le_sum fun k _ => by linarith [sq_nonneg (g x k - y k)]
    have hint : Integrable (fun x => exp (gaussianSignalEnergy g y x)) ν :=
      (integrable_const (exp (∑ k : κ, y k ^ 2 / 2))).mono' (hEm y).exp.aestronglyMeasurable
        (.of_forall fun x => by
          rw [Real.norm_of_nonneg (exp_pos _).le]; exact exp_le_exp.2 (hle x))
    rw [show Z y = ∫ x, exp (gaussianSignalEnergy g y x) ∂ν from rfl,
      integral_pos_iff_support_of_nonneg (fun _ => (exp_pos _).le) hint]
    have hsupp : Function.support (fun x => exp (gaussianSignalEnergy g y x)) = Set.univ := by
      ext x; simp [(exp_pos _).ne']
    rw [hsupp, measure_univ]
    exact zero_lt_one
  have hη_dens (y : κ → ℝ) :
      η y = ν.withDensity fun x => ENNReal.ofReal (exp (gaussianSignalEnergy g y x) / Z y) := by
    ext s hs
    have hle (x : α) : gaussianSignalEnergy g y x ≤ ∑ k : κ, y k ^ 2 / 2 :=
      Finset.sum_le_sum fun k _ => by linarith [sq_nonneg (g x k - y k)]
    have hint : Integrable (fun x => exp (gaussianSignalEnergy g y x)) ν :=
      (integrable_const (exp (∑ k : κ, y k ^ 2 / 2))).mono' (hEm y).exp.aestronglyMeasurable
        (.of_forall fun x => by
          rw [Real.norm_of_nonneg (exp_pos _).le]; exact exp_le_exp.2 (hle x))
    rw [hη y, tilted_apply' ν (gaussianSignalEnergy g y) hs, withDensity_apply _ hs]
  refine ae_eq_posterior_of_mul_eq_mul (μ := ν) (ν := ν) (ρ := volume)
    (p := fun _ => 1) (L := L)
    (f := fun y x => ENNReal.ofReal (exp (gaussianSignalEnergy g y x) / Z y))
    (q := fun y => pre y * ENNReal.ofReal (Z y))
    measurable_const hL_meas hf_meas (by simp) hκ_dens hη_dens fun y => .of_forall fun x => ?_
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
  rw [gaussianSignalKernel_def, Kernel.map_apply _ (measurable_signal_add_noise hg),
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (measurable_signal_add_noise hg) measurable_prodMk_left]
  conv_rhs => rw [pi_gaussianReal_one_eq_map_add fun k => g x k]
  rfl

theorem isMarkovKernel_gaussianSignalKernel {g : α → κ → ℝ} (hg : Measurable g) :
    IsMarkovKernel (gaussianSignalKernel g) :=
  ⟨fun x => by rw [gaussianSignalKernel_apply hg]; infer_instance⟩

theorem measurable_gaussianSignalEnergy {g : α → κ → ℝ} (hg : Measurable g) :
    Measurable (Function.uncurry fun (y : κ → ℝ) (x : α) => gaussianSignalEnergy g y x) :=
  Finset.measurable_sum Finset.univ fun k _ =>
    (((measurable_pi_apply k).comp measurable_fst).mul
        ((measurable_pi_apply k).comp (hg.comp measurable_snd))).sub
      ((((measurable_pi_apply k).comp (hg.comp measurable_snd)).pow_const 2).div_const 2)

omit [MeasurableSpace α] in
theorem gaussianSignalEnergy_le (g : α → κ → ℝ) (y : κ → ℝ) (x : α) :
    gaussianSignalEnergy g y x ≤ ∑ k : κ, y k ^ 2 / 2 :=
  Finset.sum_le_sum fun k _ => by linarith [sq_nonneg (g x k - y k)]

theorem isProbabilityMeasure_tilted_gaussianSignalEnergy {ν : Measure α} [IsProbabilityMeasure ν]
    {g : α → κ → ℝ} (hg : Measurable g) (y : κ → ℝ) :
    IsProbabilityMeasure (ν.tilted (gaussianSignalEnergy g y)) :=
  isProbabilityMeasure_tilted_of_ae_le (C := ∑ k : κ, y k ^ 2 / 2)
    (measurable_gaussianSignalEnergy hg |>.comp (measurable_const.prodMk measurable_id)
      |>.aemeasurable)
    (.of_forall (gaussianSignalEnergy_le g y))

/-- The posterior kernel `y ↦ ν.tilted (gaussianSignalEnergy g y)`. -/
def gaussianSignalPosteriorKernel (ν : Measure α) [IsProbabilityMeasure ν] {g : α → κ → ℝ}
    (hg : Measurable g) : Kernel (κ → ℝ) α where
  toFun y := ν.tilted (gaussianSignalEnergy g y)
  measurable' := ν.measurable_tilted (measurable_gaussianSignalEnergy hg)

theorem gaussianSignalPosteriorKernel_apply (ν : Measure α) [IsProbabilityMeasure ν]
    {g : α → κ → ℝ} (hg : Measurable g) (y : κ → ℝ) :
    gaussianSignalPosteriorKernel ν hg y = ν.tilted (gaussianSignalEnergy g y) :=
  rfl

instance isMarkovKernel_gaussianSignalPosteriorKernel (ν : Measure α) [IsProbabilityMeasure ν]
    {g : α → κ → ℝ} (hg : Measurable g) : IsMarkovKernel (gaussianSignalPosteriorKernel ν hg) :=
  ⟨fun y => isProbabilityMeasure_tilted_gaussianSignalEnergy hg y⟩

/-- The joint law of the planted model: integrating against `ν ⊗ₘ gaussianSignalKernel g` is
integrating against `ν × (∏ k, N(0, 1))` with `y k = g x k + z k`. -/
theorem integral_compProd_gaussianSignalKernel {ν : Measure α} [IsProbabilityMeasure ν]
    {g : α → κ → ℝ} (hg : Measurable g) {f : α × (κ → ℝ) → ℝ} (hf : StronglyMeasurable f) :
    ∫ p, f p ∂(ν ⊗ₘ gaussianSignalKernel g) =
      ∫ p : α × (κ → ℝ), f (p.1, fun k => g p.1 k + p.2 k)
        ∂ν.prod (Measure.pi fun _ : κ => gaussianReal 0 1) := by
  have hm : Measurable fun p : α × (κ → ℝ) => (p.1, fun k : κ => g p.1 k + p.2 k) :=
    measurable_fst.prodMk (measurable_signal_add_noise hg)
  have := isMarkovKernel_gaussianSignalKernel hg
  have hlaw : ν ⊗ₘ gaussianSignalKernel g =
      (ν.prod (Measure.pi fun _ : κ => gaussianReal 0 1)).map
        fun p : α × (κ → ℝ) => (p.1, fun k => g p.1 k + p.2 k) := by
    ext s hs
    rw [Measure.compProd_apply hs, Measure.map_apply hm hs, Measure.prod_apply (hm hs)]
    refine lintegral_congr fun x => ?_
    rw [gaussianSignalKernel_apply hg x, pi_gaussianReal_one_eq_map_add fun k => g x k,
      Measure.map_apply (f := fun z : κ → ℝ => fun j => g x j + z j)
        (Measurable.of_eval fun k => measurable_const.add (measurable_pi_apply k))
        (measurable_prodMk_left hs)]
    rfl
  rw [hlaw, integral_map hm.aemeasurable (hlaw ▸ hf.aestronglyMeasurable)]

omit [Fintype κ] [MeasurableSpace α] in
theorem abs_integral_le_of_abs_le {β : Type*} [MeasurableSpace β] {P : Measure β}
    [IsProbabilityMeasure P] {h : β → ℝ} {B : ℝ} (hh : ∀ x, |h x| ≤ B) :
    |∫ x, h x ∂P| ≤ B := by
  have := norm_integral_le_of_norm_le_const (μ := P) (f := h) (C := B)
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hh x)
  simpa [Real.norm_eq_abs] using this

/-- Integrals against a kernel evaluated at a measurable function of the parameter are strongly
measurable in the parameter. -/
theorem stronglyMeasurable_integral_kernel_comp {β γ : Type*} [MeasurableSpace β]
    [MeasurableSpace γ] (K : Kernel β α) [IsSFiniteKernel K] {φ : γ → β} (hφ : Measurable φ)
    {F : γ → α → ℝ} (hF : StronglyMeasurable (Function.uncurry F)) :
    StronglyMeasurable fun c => ∫ x, F c x ∂K (φ c) :=
  StronglyMeasurable.integral_kernel_prod_right (κ := K.comap φ hφ) hF

/-- **Two-replica Nishimori identity for any additive unit-variance Gaussian channel**
(Krzakala--Zdeborová, Corollary 1 of Section 8.4): for a probability prior `ν` on a standard Borel
space `α`, a measurable signal map `g` and a bounded measurable `f : α → α → ℝ`,
`𝔼_{(x₀, z)} ⟨f x₀ x⟩ = 𝔼_{(x₀, z)} ⟨⟨f x₁ x₂⟩⟩`, where `⟨·⟩` is the posterior
`ν.tilted (gaussianSignalEnergy g (g x₀ + z))` and `z` is i.i.d. `N(0, 1)`. -/
theorem integral_tilted_gaussianSignal_pair_eq [StandardBorelSpace α] [Nonempty α]
    {ν : Measure α} [IsProbabilityMeasure ν] {g : α → κ → ℝ} (hg : Measurable g)
    {f : α → α → ℝ} (hf : Measurable (Function.uncurry f)) {B : ℝ}
    (hB : ∀ x₁ x₂, |f x₁ x₂| ≤ B) :
    ∫ p : α × (κ → ℝ),
        (∫ x, f p.1 x ∂ν.tilted (gaussianSignalEnergy g fun k => g p.1 k + p.2 k))
        ∂ν.prod (Measure.pi fun _ : κ => gaussianReal 0 1) =
      ∫ p : α × (κ → ℝ),
        (∫ x₁, ∫ x₂, f x₁ x₂ ∂ν.tilted (gaussianSignalEnergy g fun k => g p.1 k + p.2 k)
          ∂ν.tilted (gaussianSignalEnergy g fun k => g p.1 k + p.2 k))
        ∂ν.prod (Measure.pi fun _ : κ => gaussianReal 0 1) := by
  have := isMarkovKernel_gaussianSignalKernel hg
  set κ_ch := gaussianSignalKernel g with hκ_ch
  set η := gaussianSignalPosteriorKernel ν hg with hη
  have hpost : η =ᵐ[κ_ch ∘ₘ ν] κ_ch†ν :=
    ae_eq_posterior_gaussianSignal hg (gaussianSignalKernel_apply hg) fun y => rfl
  have hsnd : (ν ⊗ₘ κ_ch).map Prod.snd = κ_ch ∘ₘ ν := Measure.snd_compProd ν κ_ch
  have hae : ∀ᵐ p ∂(ν ⊗ₘ κ_ch), η p.2 = (κ_ch†ν) p.2 :=
    ae_of_ae_map (f := Prod.snd) measurable_snd.aemeasurable (by rw [hsnd]; exact hpost)
  have hfs : StronglyMeasurable (Function.uncurry f) := hf.stronglyMeasurable
  -- the two integrands, as functions on the joint law, are strongly measurable and bounded
  have hmap1 : Measurable fun r : (α × (κ → ℝ)) × α => (r.1.1, r.2) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hmap2 : Measurable fun r : ((κ → ℝ) × α) × α => (r.1.2, r.2) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hm1 : StronglyMeasurable fun p : α × (κ → ℝ) => ∫ x, f p.1 x ∂η p.2 :=
    stronglyMeasurable_integral_kernel_comp η measurable_snd (F := fun p x => f p.1 x)
      (hfs.comp_measurable hmap1)
  have hH : StronglyMeasurable fun q : (κ → ℝ) × α => ∫ x₂, f q.2 x₂ ∂η q.1 :=
    stronglyMeasurable_integral_kernel_comp η measurable_fst (F := fun q x => f q.2 x)
      (hfs.comp_measurable hmap2)
  have hG : StronglyMeasurable fun y : κ → ℝ => ∫ x₁, ∫ x₂, f x₁ x₂ ∂η y ∂η y :=
    stronglyMeasurable_integral_kernel_comp η measurable_id
      (F := fun y x₁ => ∫ x₂, f x₁ x₂ ∂η y) (by exact hH)
  have hK : StronglyMeasurable fun q : (κ → ℝ) × α => ∫ x, f q.2 x ∂(κ_ch†ν) q.1 :=
    stronglyMeasurable_integral_kernel_comp (κ_ch†ν) measurable_fst (F := fun q x => f q.2 x)
      (hfs.comp_measurable hmap2)
  have hint : Integrable (fun q : (κ → ℝ) × α => ∫ x, Function.uncurry f (q.2, x) ∂(κ_ch†ν) q.1)
      ((ν ⊗ₘ κ_ch).map Prod.swap) :=
    Integrable.of_bound hK.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun q => by
        simpa [Real.norm_eq_abs] using abs_integral_le_of_abs_le (P := (κ_ch†ν) q.1)
          (h := fun x => f q.2 x) fun x => hB _ _)
  have h1 : ∫ p, (∫ x, f p.1 x ∂η p.2) ∂(ν ⊗ₘ κ_ch) =
      ∫ p, (∫ x, f p.1 x ∂(κ_ch†ν) p.2) ∂(ν ⊗ₘ κ_ch) :=
    integral_congr_ae (hae.mono fun p hp => by dsimp only; rw [hp])
  have hnish := integral_posterior_pair_eq_integral_prod (μ := ν) (κ := κ_ch)
    (f := Function.uncurry f) hint
  have h2 : ∫ y, (∫ x₁, ∫ x₂, f x₁ x₂ ∂(κ_ch†ν) y ∂(κ_ch†ν) y) ∂(κ_ch ∘ₘ ν) =
      ∫ y, (∫ x₁, ∫ x₂, f x₁ x₂ ∂η y ∂η y) ∂(κ_ch ∘ₘ ν) :=
    integral_congr_ae (hpost.mono fun y hy => by dsimp only; rw [hy])
  have h3 : ∫ y, (∫ x₁, ∫ x₂, f x₁ x₂ ∂η y ∂η y) ∂(κ_ch ∘ₘ ν) =
      ∫ p, (∫ x₁, ∫ x₂, f x₁ x₂ ∂η p.2 ∂η p.2) ∂(ν ⊗ₘ κ_ch) := by
    rw [← hsnd]
    exact integral_map measurable_snd.aemeasurable hG.aestronglyMeasurable
  calc _ = ∫ p, (∫ x, f p.1 x ∂η p.2) ∂(ν ⊗ₘ κ_ch) :=
        (integral_compProd_gaussianSignalKernel hg hm1).symm
    _ = ∫ p, (∫ x, f p.1 x ∂(κ_ch†ν) p.2) ∂(ν ⊗ₘ κ_ch) := h1
    _ = ∫ y, (∫ x₁, ∫ x₂, f x₁ x₂ ∂(κ_ch†ν) y ∂(κ_ch†ν) y) ∂(κ_ch ∘ₘ ν) := hnish
    _ = ∫ p, (∫ x₁, ∫ x₂, f x₁ x₂ ∂η p.2 ∂η p.2) ∂(ν ⊗ₘ κ_ch) := h2.trans h3
    _ = _ := integral_compProd_gaussianSignalKernel hg (hG.comp_measurable measurable_snd)

end GaussianSignalPosterior

end ProbabilityTheory
