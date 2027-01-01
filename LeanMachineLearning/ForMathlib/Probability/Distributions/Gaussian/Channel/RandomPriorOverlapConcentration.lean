/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.OverlapSideChannel
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.RandomFeatureOverlapConcentration
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableChannelProduct
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEquivariance
import LeanMachineLearning.ForMathlib.Probability.Kernel.CodingLemma
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Kernel.Representation
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Overlap concentration for a prior which depends on the disorder

A signal `ξ` has the conditional law `κ ω` given a random variable `ω`, which is known to the
observer. The observer also sees the side observations `√t v_j(ω, ξ) + z_j`, `j ∈ ι`, with
independent standard Gaussian noise. If the log-partition function of the side channel has
variance at most `V` over `ω`, the signal and the noise, then the overlap
`∑_j v_j(ω, ξ) v_j(ω, x)` of the signal and a sample `x` from the posterior concentrates around its
mean over everything, on average over `t ∈ [s, 2 s]`.

This covers every inference problem with a Gaussian side channel, whatever the other observations
are: put them into `ω`, and let `κ ω` be the posterior law given them. An example is a generalized
linear model, where the observations depend on the signal through an arbitrary channel.

The theorem follows from the one for a fixed prior. A Markov kernel into a standard Borel space is
the family of images of the uniform law on `[0, 1]` under functions `h ω`, so the prior can be
fixed if the features depend on `ω`.

## Main results

* `ProbabilityTheory.measurePreserving_separablePosterior`: the posterior under a measure-preserving
  map of the signal space.
* `ProbabilityTheory.separablePosterior_comp_equiv`, `ProbabilityTheory.separableLogZ_comp_equiv`:
  relabelling the observations.
* `ProbabilityTheory.quenchedPosterior_comp_of_measurePreserving`: both changes for the posterior
  averages.
* `ProbabilityTheory.measurable_separableLogZ_kernel`: measurability of the log-partition function.
* `ProbabilityTheory.intervalIntegral_integral_quenchedPosterior_kernel_sq_sideOverlap_sub_mean_le`:
  overlap concentration.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395.
* J. Barbier, *Overlap matrix concentration in optimal Bayesian inference*, Inf. Inference
  (2020), arXiv:1904.02808.
-/

@[expose] public section

open MeasureTheory Real Set

namespace ProbabilityTheory

section Transport

variable {α β K K' : Type*} [MeasurableSpace α] [MeasurableSpace β] [Fintype K] [Fintype K']
  {μ : Measure α} {ν : Measure β} {T : α → β} {u : K → β → ℝ}

/-- **The posterior under a measure-preserving map of the signal space**: if `T` maps the prior `μ`
to `ν`, then it maps the posterior of the channel with features `u k ∘ T` to the one with features
`u k`. -/
theorem measurePreserving_separablePosterior (hT : MeasurePreserving T μ ν)
    (hu : ∀ k, Measurable (u k)) (a : K → ℝ) (ξ : α) (z : K → ℝ) :
    MeasurePreserving T (separablePosterior μ a (fun k x => u k (T x)) ξ z)
      (separablePosterior ν a u (T ξ) z) := by
  have h := map_tilted_comp_of_aemeasurable hT.aemeasurable (e := fun y =>
    ∑ j, ((a j * u j (T ξ) + z j) * (a j * u j y) - (a j * u j y) ^ 2 / 2))
    (by fun_prop : Measurable _).aemeasurable
  rw [hT.map_eq] at h
  exact ⟨hT.measurable, by simpa only [separablePosterior_def] using! h⟩

/-- Relabelling the observations does not change the posterior. -/
theorem separablePosterior_comp_equiv (ν : Measure β) (a : K → ℝ) (u : K → β → ℝ) (e : K' ≃ K)
    (ξ : β) (z : K → ℝ) :
    separablePosterior ν (fun k => a (e k)) (fun k => u (e k)) ξ (fun k => z (e k)) =
      separablePosterior ν a u ξ z := by
  simp only [separablePosterior_def]
  congr! 2 with x
  exact e.sum_comp fun j => (a j * u j ξ + z j) * (a j * u j x) - (a j * u j x) ^ 2 / 2

/-- Relabelling the observations does not change the log-partition function. -/
theorem separableLogZ_comp_equiv (ν : Measure β) (a : K → ℝ) (u : K → β → ℝ) (e : K' ≃ K)
    (ξ : β) (z : K → ℝ) :
    separableLogZ ν (fun k => a (e k)) (fun k => u (e k)) ξ (fun k => z (e k)) =
      separableLogZ ν a u ξ z := by
  simp only [separableLogZ_def]
  congr! 4 with x
  exact e.sum_comp fun j => (a j * u j ξ + z j) * (a j * u j x) - (a j * u j x) ^ 2 / 2

/-- **Transport of posterior averages** along a measure-preserving map `T` of the signal space and a
relabelling `e` of the observations, for an observable `G` of the signal and the sample. -/
theorem quenchedPosterior_comp_of_measurePreserving [SFinite μ]
    (hT : MeasurePreserving T μ ν) (hu : ∀ k, Measurable (u k))
    (a : K → ℝ) (e : K' ≃ K) {G : β → β → ℝ} (hG : Measurable (Function.uncurry G)) :
    quenchedPosterior μ (fun k => a (e k)) (fun k x => u (e k) (T x))
      (fun p x => G (T p.1) (T x)) = quenchedPosterior ν a u fun p x => G p.1 x := by
  have hR : MeasurePreserving (fun p : α × (K → ℝ) => (T p.1, p.2))
      (μ.prod (Measure.pi fun _ : K => gaussianReal 0 1))
      (ν.prod (Measure.pi fun _ : K => gaussianReal 0 1)) :=
    hT.prod (MeasurePreserving.id _)
  have hE : MeasurePreserving (fun p : α × (K → ℝ) => (p.1, fun k => p.2 (e k)))
      (μ.prod (Measure.pi fun _ : K => gaussianReal 0 1))
      (μ.prod (Measure.pi fun _ : K' => gaussianReal 0 1)) :=
    (MeasurePreserving.id μ).prod
      (TauCeti.measurePreserving_pi_comp_equiv (fun _ : K => gaussianReal 0 1) e)
  have hm : Measurable fun p : β × (K → ℝ) => ∫ x, G p.1 x ∂separablePosterior ν a u p.1 p.2 :=
    measurable_integral_separablePosterior_joint hu a (G := fun p x => G p.1 x)
      (hG.comp (f := fun q : (β × (K → ℝ)) × β => (q.1.1, q.2)) (by fun_prop))
  have hm' : Measurable fun p : α × (K' → ℝ) => ∫ x, G (T p.1) (T x)
      ∂separablePosterior μ (fun k => a (e k)) (fun k x => u (e k) (T x)) p.1 p.2 :=
    measurable_integral_separablePosterior_joint
      (fun k => (hu (e k)).comp hT.measurable) _
      (G := fun p x => G (T p.1) (T x))
      (hG.comp (f := fun q : (α × (K' → ℝ)) × α => (T q.1.1, T q.2))
        ((hT.measurable.comp (by fun_prop)).prodMk (hT.measurable.comp measurable_snd)))
  rw [quenchedPosterior_def, quenchedPosterior_def,
    ← hR.integral_comp_of_aestronglyMeasurable hm.aestronglyMeasurable,
    ← hE.integral_comp_of_aestronglyMeasurable hm'.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  rw [separablePosterior_comp_equiv μ a (fun k x => u k (T x)) e p.1 p.2]
  exact (measurePreserving_separablePosterior hT hu a p.1 p.2).integral_comp_of_aestronglyMeasurable
    (g := fun y => G (T p.1) y) (hG.of_uncurry_left).aestronglyMeasurable

end Transport

section RandomPrior

variable {Ω α ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [Fintype ι] {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {κ : Kernel Ω α} [IsMarkovKernel κ]
  {v : ι → Ω → α → ℝ} {B : ℝ}

omit [StandardBorelSpace α] [Nonempty α] in
/-- The log-partition function of a channel whose prior `κ ω` and features `v j ω` depend on a
parameter `ω` is jointly measurable in `ω`, the signal and the noise. -/
theorem measurable_separableLogZ_kernel (hv : ∀ j, Measurable (Function.uncurry (v j)))
    (a : ι → ℝ) : Measurable fun q : (Ω × α) × (ι → ℝ) =>
      separableLogZ (κ q.1.1) a (fun j => v j q.1.1) q.1.2 q.2 := by
  have h1 (j : ι) : Measurable fun r : ((Ω × α) × (ι → ℝ)) × α => v j r.1.1.1 r.1.1.2 :=
    (hv j).comp (f := fun r : ((Ω × α) × (ι → ℝ)) × α => r.1.1) (by fun_prop)
  have h2 (j : ι) : Measurable fun r : ((Ω × α) × (ι → ℝ)) × α => v j r.1.1.1 r.2 :=
    (hv j).comp (f := fun r : ((Ω × α) × (ι → ℝ)) × α => (r.1.1.1, r.2)) (by fun_prop)
  have h : Measurable fun r : ((Ω × α) × (ι → ℝ)) × α =>
      exp (∑ j, ((a j * v j r.1.1.1 r.1.1.2 + r.1.2 j) * (a j * v j r.1.1.1 r.2) -
        (a j * v j r.1.1.1 r.2) ^ 2 / 2)) := by fun_prop
  simp only [separableLogZ_def]
  exact (h.stronglyMeasurable.integral_kernel_prod_right' (κ := κ.comap
    (fun q : (Ω × α) × (ι → ℝ) => q.1.1) (by fun_prop))).measurable.log

/-- **Overlap concentration for a prior which depends on the disorder.** Given `ω ∼ P₀`, which is
known to the observer, the signal has the law `κ ω`. The observer sees the side observations
`√t v j ω ξ + z j` of a signal `ξ`, whose features `v j` are measurable and bounded by `B`. Suppose
that the log-partition function of this channel has variance at most `V` for
`t ∈ [s - δ, 2 s + δ]`, over `ω`, the signal and the noise. Then the mean square distance of the
overlap `∑ j, v j ω ξ * v j ω x` to its mean over everything, averaged over `t ∈ [s, 2 s]`, has the
bound of `intervalIntegral_integral_quenchedPosterior_sq_sideOverlap_sub_mean_le`. With
`N = card ι`, `V = O(N)` and `δ = N ^ (-1 / 3)` this is `o(N ^ 2)`. -/
theorem intervalIntegral_integral_quenchedPosterior_kernel_sq_sideOverlap_sub_mean_le
    (hv : ∀ j, Measurable (Function.uncurry (v j))) (hB : 0 ≤ B) (hvb : ∀ j ω x, |v j ω x| ≤ B)
    {s δ V : ℝ} (hδ : 0 < δ) (hδs : δ ≤ s / 2)
    (hV : ∀ t ∈ Icc (s - δ) (2 * s + δ), Var[fun q : (Ω × α) × (ι → ℝ) =>
        separableLogZ (κ q.1.1) (fun _ => √t) (fun j => v j q.1.1) q.1.2 q.2;
        (P₀ ⊗ₘ κ).prod (Measure.pi fun _ : ι => gaussianReal 0 1)] ≤ V) :
    ∫ t in s..2 * s, ∫ ω, quenchedPosterior (κ ω) (fun _ => √t) (fun j => v j ω)
        (fun p x => ((∑ j, v j ω p.1 * v j ω x) -
          ∫ ω', quenchedPosterior (κ ω') (fun _ => √t) (fun j => v j ω')
            (fun p x => ∑ j, v j ω' p.1 * v j ω' x) ∂P₀) ^ 2) ∂P₀ ≤
      4 * (Fintype.card ι * (3 * B ^ 2 + 2 * B / √(s / 2)) +
        8 * δ * (Fintype.card ι * (3 * B ^ 2 + 2 * B / √(s / 2))) ^ 2 +
        36 * (2 * V + 5 * B ^ 2 * s * Fintype.card ι) * s / δ ^ 2 +
        B ^ 2 * Fintype.card ι / 2) +
      (4 * δ * (Fintype.card ι * B ^ 2) ^ 2 + 72 * V * s / δ ^ 2) := by
  obtain ⟨g, hg, hgκ⟩ := κ.exists_measurable_map_eq_unitInterval
  have hT (ω : Ω) : MeasurePreserving (g ω) volume (κ ω) := ⟨hg.of_uncurry_left, hgκ ω⟩
  have hv' (ω : Ω) (j : ι) : Measurable (v j ω) := (hv j).of_uncurry_left
  let e : Empty ⊕ ι ≃ ι := Equiv.emptySum Empty ι
  have ha (t : ℝ) : (Sum.elim (fun _ : Empty => (0 : ℝ)) fun _ : ι => √t) = fun _ => √t := by
    funext k
    rcases k with k | j
    exacts [k.elim, rfl]
  have hu (ω : Ω) : (Sum.elim (fun (k : Empty) (_ : unitInterval) => k.elim) fun j u =>
      v j ω (g ω u)) = fun k u => v (e k) ω (g ω u) := by
    funext k
    rcases k with k | j
    exacts [k.elim, rfl]
  have hq (t : ℝ) (ω : Ω) (G : α → α → ℝ) (hG : Measurable (Function.uncurry G)) :
      quenchedPosterior (volume : Measure unitInterval)
        (Sum.elim (fun _ : Empty => (0 : ℝ)) fun _ : ι => √t)
        (Sum.elim (fun (k : Empty) (_ : unitInterval) => k.elim) fun j u => v j ω (g ω u))
        (fun p x => G (g ω p.1) (g ω x)) =
      quenchedPosterior (κ ω) (fun _ => √t) (fun j => v j ω) fun p x => G p.1 x := by
    rw [ha, hu]
    exact quenchedPosterior_comp_of_measurePreserving (hT ω) (hv' ω) (fun _ => √t) e hG
  have hm (ω : Ω) : Measurable (Function.uncurry fun ξ x => ∑ j, v j ω ξ * v j ω x) :=
    Finset.measurable_sum _ fun j _ => ((hv' ω j).comp measurable_fst).mul
      ((hv' ω j).comp measurable_snd)
  have h := intervalIntegral_integral_quenchedPosterior_sq_sideOverlap_sub_mean_le (P₀ := P₀)
    (ν := (volume : Measure unitInterval)) (b := fun _ : Empty => (0 : ℝ))
    (W := fun (k : Empty) _ _ => k.elim) (U := fun j ω u => v j ω (g ω u)) (V := V)
    (fun k => k.elim) (fun j => (hv j).comp (measurable_fst.prodMk hg)) hB (fun k => k.elim)
    (fun j ω u => hvb j ω _) (fun k => k.elim) hδ hδs fun t ht => ?_
  · have h1 (t : ℝ) (ω : Ω) := hq t ω _ (hm ω)
    have h2 (t : ℝ) (ω : Ω) (c : ℝ) := hq t ω (fun ξ x => ((∑ j, v j ω ξ * v j ω x) - c) ^ 2)
      (((hm ω).sub_const c).pow_const 2)
    simpa only [h1, h2] using h
  · have hR := ((Kernel.measurePreserving_prodMk_compProd P₀ hg hgκ).prod
      (TauCeti.measurePreserving_pi_comp_equiv (fun _ : Empty ⊕ ι => gaussianReal 0 1)
        e.symm)).comp (measurePreserving_prodAssoc P₀ volume
          (Measure.pi fun _ : Empty ⊕ ι => gaussianReal 0 1)).symm
    have hL : Measurable fun q : (Ω × α) × (ι → ℝ) =>
        separableLogZ (κ q.1.1) (fun _ => √t) (fun j => v j q.1.1) q.1.2 q.2 :=
      measurable_separableLogZ_kernel hv _
    refine (le_of_eq ?_).trans (hV t ht)
    rw [← hR.variance_fun_comp hL.aemeasurable]
    refine congrArg (Var[·; _]) (funext fun q => ?_)
    rw [ha, hu]
    have h3 := (separableLogZ_comp_equiv volume (fun _ => √t) (fun j u => v j q.1 (g q.1 u)) e q.2.1
      fun j => q.2.2 (e.symm j)).trans
      (separableLogZ_comp_of_measurePreserving (hT q.1) (hv' q.1) _ q.2.1 _)
    simp only [Equiv.symm_apply_apply] at h3
    exact h3

end RandomPrior

end ProbabilityTheory
