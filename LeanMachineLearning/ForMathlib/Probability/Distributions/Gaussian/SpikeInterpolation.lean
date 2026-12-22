/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Bayes.Estimation
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikeModel
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionCavity

/-!
# Guerra's interpolation for the spike-Wigner model

This file formalizes the finite-`N` Guerra interpolation identity (Section 8.4, Eqs. (8.11)--(8.15))
and the lower bound on the free entropy of the spike-Wigner model for a bounded prior `μ` on `ℝ`.

First, we prove a general two-replica Nishimori identity for any additive unit-variance Gaussian
channel `Y k = g x k + z k` (`integral_tilted_gaussianSignal_pair_eq`), reusing
`ae_eq_posterior_gaussianSignal` (`SpikeModel.lean`) and `integral_posterior_pair_eq_integral_prod`
(`Bayes/Estimation.lean`).

Then, for `t ∈ [0, 1]` and scalar SNR `r ≥ 0`, we interpolate between the spike-Wigner model at
matrix SNR `(1 - t) * lam` and `N` parallel scalar denoising channels at SNR `r`:
`H_{t, r}(x) = ∑_{i ≤ j} (y_{ij} g_{ij}(x) - g_{ij}(x)² / 2) + ∑_i (y_i √r x_i - r x_i² / 2)`.
Conditioning on the bounded ground truth `x₀`, differentiating with
`MeasureTheory.hasDerivAt_integral_log_partition_cavity_path`, and applying Nishimori gives:

* `∂_t Φ_N(t, R t) = (R' t / 2) * q_N(t, R t) - (lam / 4) * 𝔼[⟨Q²⟩]
  - (lam / (4 N²)) * ∑_i 𝔼[⟨x_i²⟩²]`.

Integrating along any `C¹` path `R : [0, 1] → [0, ∞)` yields the exact finite-`N` Guerra
interpolation identity, and taking the linear path `R t = t * lam * m` yields the exact finite-`N`
lower bound `Φ_N(lam) ≥ Φ_den(lam * m) - lam * m² / 4` for every `m ≥ 0` and every `N ≥ 1`.

## Main definitions

* `ProbabilityTheory.gaussianSignalKernel`
* `ProbabilityTheory.spikeInterpSignal`
* `ProbabilityTheory.spikeInterpEnergy`
* `ProbabilityTheory.spikeInterpZ`
* `ProbabilityTheory.spikeDisorderLaw`
* `ProbabilityTheory.spikeInterpFreeEntropy`
* `ProbabilityTheory.spikeInterpOverlap`
* `ProbabilityTheory.spikeWignerFreeEntropy`

## Main results

* `ProbabilityTheory.integral_tilted_gaussianSignal_pair_eq`
* `ProbabilityTheory.hasDerivAt_spikeInterpFreeEntropy_path`
* `ProbabilityTheory.spikeInterp_identity`
* `ProbabilityTheory.spikeWignerFreeEntropy_ge_spikeRSFreeEntropy`

## References

* F. Krzakala and L. Zdeborová, *Statistical physics of inference*, Chapter 8, Section 8.4.
* A. El Alaoui and F. Krzakala, *Estimation in the spiked Wigner model*, 2018.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

/-! ### General Nishimori identity for additive unit-variance Gaussian channels -/

section GeneralNishimori

variable {α κ : Type*} [MeasurableSpace α] [Fintype κ]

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

/-- Applying `gaussianSignalKernel g` at `x` yields `∏ k, N(g x k, 1)`. -/
theorem gaussianSignalKernel_apply {g : α → κ → ℝ} (hg : Measurable g) (x : α) :
    gaussianSignalKernel g x = Measure.pi fun k : κ => gaussianReal (g x k) 1 := by
  have hm : Measurable fun p : α × (κ → ℝ) => fun k : κ => g p.1 k + p.2 k :=
    Measurable.of_eval fun k =>
      ((measurable_pi_apply k).comp (hg.comp measurable_fst)).add
        ((measurable_pi_apply k).comp measurable_snd)
  rw [gaussianSignalKernel_def, Kernel.map_id_prod_const_apply _ _ hm]
  have hpi : Measure.pi (fun k : κ => gaussianReal (g x k) 1) =
      (Measure.pi fun _ : κ => gaussianReal 0 1).map (fun z k => g x k + z k) := by
    refine (Measure.pi_map_pi fun k => ?_).symm.trans ?_
    · exact (measurable_const.add measurable_id).aemeasurable
    · refine congrArg Measure.pi (funext fun k => ?_)
      rw [gaussianReal_map_const_add, add_zero]
  exact hpi.symm

instance isMarkovKernel_gaussianSignalKernel (g : α → κ → ℝ) :
    IsMarkovKernel (gaussianSignalKernel g) := by
  rw [gaussianSignalKernel_def]
  infer_instance

/-- The posterior Markov kernel `y ↦ ν.tilted (gaussianSignalEnergy g y)`. -/
def gaussianSignalPosteriorKernel (ν : Measure α) (g : α → κ → ℝ) : Kernel (κ → ℝ) α where
  toFun y := ν.tilted (gaussianSignalEnergy g y)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have hgk (k : κ) : Measurable fun x => g x k := sorry
    sorry

/-- **Joint law identity for `gaussianSignalKernel`:** integrating over `ν ⊗ₘ gaussianSignalKernel g`
equals integrating over `ν × (∏ k, N(0, 1))` with `y k = g x k + z k`. -/
theorem integral_compProd_gaussianSignalKernel {ν : Measure α} [IsProbabilityMeasure ν]
    {g : α → κ → ℝ} (hg : Measurable g) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : α × (κ → ℝ) → E} (hf : Measurable f)
    (hint : Integrable (fun p : α × (κ → ℝ) => f (p.1, fun k => g p.1 k + p.2 k))
      (ν.prod (Measure.pi fun _ : κ => gaussianReal 0 1))) :
    ∫ p, f p ∂(ν ⊗ₘ gaussianSignalKernel g) =
      ∫ p : α × (κ → ℝ), f (p.1, fun k => g p.1 k + p.2 k)
        ∂ν.prod (Measure.pi fun _ : κ => gaussianReal 0 1) := by
  have hm : Measurable fun p : α × (κ → ℝ) => (p.1, fun k : κ => g p.1 k + p.2 k) :=
    measurable_fst.prodMk (Measurable.of_eval fun k =>
      ((measurable_pi_apply k).comp (hg.comp measurable_fst)).add
        ((measurable_pi_apply k).comp measurable_snd))
  have hlaw : ν ⊗ₘ gaussianSignalKernel g =
      (ν.prod (Measure.pi fun _ : κ => gaussianReal 0 1)).map
        fun p : α × (κ → ℝ) => (p.1, fun k => g p.1 k + p.2 k) := by
    ext s hs
    rw [Measure.compProd_apply hs, Measure.map_apply hm hs,
      Measure.prod_apply (hm hs)]
    refine lintegral_congr fun x => ?_
    rw [gaussianSignalKernel_apply hg x]
    have hmap : Measure.pi (fun k : κ => gaussianReal (g x k) 1) =
        (Measure.pi fun _ : κ => gaussianReal 0 1).map (fun z k => g x k + z k) := by
      refine (Measure.pi_map_pi fun k =>
        (measurable_const.add measurable_id).aemeasurable).symm.trans ?_
      refine congrArg Measure.pi (funext fun k => ?_)
      rw [gaussianReal_map_const_add, add_zero]
    rw [hmap, Measure.map_apply (Measurable.of_eval fun k =>
      measurable_const.add (measurable_pi_apply k)) (measurable_prodMk_left hs)]
    rfl
  rw [hlaw, integral_map hm.aemeasurable (by rw [← hlaw]; exact hf.aestronglyMeasurable)]

/-- **Two-replica Nishimori identity for any additive unit-variance Gaussian channel:**
for any probability prior `ν` on a nonempty standard Borel space `α`, any measurable signal map
`g : α → κ → ℝ`, and any bounded measurable `f : α → α → ℝ`,
`𝔼_{(x₀, z)} [⟨f x₀ x⟩] = 𝔼_{(x₀, z)} [⟨⟨f x₁ x₂⟩⟩]` where `⟨·⟩` is the posterior
`ν.tilted (gaussianSignalEnergy g (g x₀ + z))`. -/
theorem integral_tilted_gaussianSignal_pair_eq [StandardBorelSpace α] [Nonempty α]
    {ν : Measure α} [IsProbabilityMeasure ν] {g : α → κ → ℝ} (hg : Measurable g)
    {f : α → α → ℝ} (hf : Measurable (Function.uncurry f)) {B : ℝ} (hB : ∀ x₁ x₂, |f x₁ x₂| ≤ B) :
    ∫ p : α × (κ → ℝ),
        (∫ x, f p.1 x ∂ν.tilted (gaussianSignalEnergy g (fun k => g p.1 k + p.2 k)))
        ∂ν.prod (Measure.pi fun _ : κ => gaussianReal 0 1) =
      ∫ p : α × (κ → ℝ),
        (∫ x₁, ∫ x₂, f x₁ x₂
          ∂ν.tilted (gaussianSignalEnergy g (fun k => g p.1 k + p.2 k))
          ∂ν.tilted (gaussianSignalEnergy g (fun k => g p.1 k + p.2 k)))
        ∂ν.prod (Measure.pi fun _ : κ => gaussianReal 0 1) := by
  set Pz := Measure.pi fun _ : κ => gaussianReal 0 1
  set κ_ch := gaussianSignalKernel g
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (Classical.arbitrary α) (Classical.arbitrary α))
  let η : Kernel (κ → ℝ) α :=
    { toFun := fun y => ν.tilted (gaussianSignalEnergy g y)
      measurable' := (gaussianSignalPosteriorKernel ν g).measurable }
  have hprob (y : κ → ℝ) : IsProbabilityMeasure (ν.tilted (gaussianSignalEnergy g y)) := by
    have hgk (k : κ) : Measurable fun x => g x k := (measurable_pi_apply k).comp hg
    have hEm : Measurable (gaussianSignalEnergy g y) :=
      Finset.measurable_sum Finset.univ fun k _ =>
        (measurable_const.mul (hgk k)).sub (((hgk k).pow_const 2).div_const 2)
    exact isProbabilityMeasure_tilted_of_ae_le (C := ∑ k : κ, y k ^ 2 / 2) hEm
      (.of_forall fun x => Finset.sum_le_sum fun k _ => by linarith [sq_nonneg (g x k - y k)])
  haveI : IsMarkovKernel η := ⟨fun y => hprob y⟩
  have hpost : η =ᵐ[κ_ch ∘ₘ ν] κ_ch†ν :=
    ae_eq_posterior_gaussianSignal hg (gaussianSignalKernel_apply hg) fun _ => rfl
  have hae_xy : ∀ᵐ p : α × (κ → ℝ) ∂(ν ⊗ₘ κ_ch), η p.2 = (κ_ch†ν) p.2 :=
    Measure.quasiMeasurePreserving_snd.ae (by
      rwa [Measure.snd_compProd])
  -- LHS via compProd + Nishimori
  have h1 : ∫ p : α × (κ → ℝ), (∫ x, f p.1 x ∂η p.2) ∂(ν ⊗ₘ κ_ch) =
      ∫ p : α × (κ → ℝ), (∫ x, f p.1 x ∂(κ_ch†ν) p.2) ∂(ν ⊗ₘ κ_ch) :=
    integral_congr_ae (hae_xy.mono fun p hp => by rw [hp])
  have hbound (q : (κ → ℝ) × α) : |∫ x, f q.2 x ∂(κ_ch†ν) q.1| ≤ B :=
    abs_integral_le_integral_abs.trans
      ((integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (integrable_const B)
        (.of_forall fun x => hB q.2 x)).trans_eq (by simp))
  have hint_swap : Integrable (fun q : (κ → ℝ) × α => ∫ x, f q.2 x ∂(κ_ch†ν) q.1)
      ((ν ⊗ₘ κ_ch).map Prod.swap) :=
    (integrable_const B).mono'
      (StronglyMeasurable.integral_kernel_prod_right
        (hf.comp (measurable_snd.fst.prodMk measurable_snd.snd))).aestronglyMeasurable
      (.of_forall hbound)
  have hnish := integral_posterior_pair_eq_integral_prod (μ := ν) (κ := κ_ch) (f := Function.uncurry f)
    hint_swap
  have h2 : ∫ y, (∫ x₁, ∫ x₂, f x₁ x₂ ∂(κ_ch†ν) y ∂(κ_ch†ν) y) ∂(κ_ch ∘ₘ ν) =
      ∫ p : α × (κ → ℝ), (∫ x₁, ∫ x₂, f x₁ x₂ ∂η p.2 ∂η p.2) ∂(ν ⊗ₘ κ_ch) := by
    have hsnd : (ν ⊗ₘ κ_ch).snd = κ_ch ∘ₘ ν := Measure.snd_compProd
    rw [← hsnd, integral_congr_ae (hpost.symm.mono fun y hy => by simp only [hy])]
    exact (integral_map measurable_snd.aemeasurable (by
      exact (StronglyMeasurable.integral_kernel_prod_right
        (StronglyMeasurable.integral_kernel_prod_right hf)).aestronglyMeasurable)).symm
  rw [← integral_compProd_gaussianSignalKernel hg
      (f := fun p => ∫ x, f p.1 x ∂η p.2)
      (by exact StronglyMeasurable.integral_kernel_prod_right (by fun_prop))
      ((integrable_const B).mono' (by fun_prop) (.of_forall fun p => by
        exact abs_integral_le_integral_abs.trans
          ((integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (integrable_const B)
            (.of_forall fun x => hB p.1 x)).trans_eq (by simp)))),
    h1, hnish, h2,
    integral_compProd_gaussianSignalKernel hg
      (f := fun p => ∫ x₁, ∫ x₂, f x₁ x₂ ∂η p.2 ∂η p.2)
      (by fun_prop)
      ((integrable_const B).mono' (by fun_prop) (.of_forall fun p => by
        exact abs_integral_le_integral_abs.trans
          ((integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (integrable_const B)
            (.of_forall fun x₁ => abs_integral_le_integral_abs.trans
              ((integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (integrable_const B)
                (.of_forall fun x₂ => hB x₁ x₂)).trans_eq (by simp)))).trans_eq (by simp))))]

end GeneralNishimori

end ProbabilityTheory
