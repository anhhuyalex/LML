/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.KacChaos
public import TauCeti.MeasureTheory.Integral.Bind
public import TauCeti.MeasureTheory.Integral.Pi
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
public import TauCeti.MeasureTheory.Measure.ProductKernel
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound

/-!
# Chaos of conditionally almost independent particles

Let the particles of each system be random in two steps. First a parameter `θ k` is drawn for each
particle `k`. Then, given the parameters, the particles are drawn, and any `m` of them are almost
independent, with laws `K (θ k)` that depend on the parameter only. If the parameters are chaotic
with limit law `ρ`, then the particles are chaotic, and their limit law is the mixture `∫ K dρ`.

In a disordered system the first step is the disorder, the second step is the Gibbs measure, and the
law of the particles is the disorder-averaged Gibbs measure.

## Main statements

* `MeasureTheory.Measure.pi_bind`: a product of mixtures is a mixture of products.
* `ProbabilityTheory.isKacChaotic_of_conditional`: chaos of the particles from chaos of the
  parameters.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology BoundedContinuousFunction ENNReal

namespace MeasureTheory

/-- **A product of mixtures is a mixture of products.** Draw independent parameters `t j` with laws
`ρ j`, and then independent variables with laws `K j (t j)`. The result is a family of independent
variables whose laws are the mixtures `∫ K j dρ j`. -/
theorem Measure.pi_bind {J : Type*} [Fintype J] {Θ X : J → Type*} [∀ j, MeasurableSpace (Θ j)]
    [∀ j, MeasurableSpace (X j)] (ρ : ∀ j, Measure (Θ j)) [∀ j, IsProbabilityMeasure (ρ j)]
    {K : ∀ j, Θ j → ProbabilityMeasure (X j)} (hK : ∀ j, Measurable (K j)) :
    (Measure.pi ρ).bind (fun t => (ProbabilityMeasure.pi fun j => K j (t j)).toMeasure) =
      Measure.pi fun j => (ρ j).bind fun t => (K j t : Measure (X j)) := by
  have hKm (j : J) : Measurable fun t => (K j t : Measure (X j)) :=
    measurable_subtypeVal.comp (hK j)
  have (j : J) : IsProbabilityMeasure ((ρ j).bind fun t => (K j t : Measure (X j))) :=
    isProbabilityMeasure_bind (hKm j).aemeasurable (.of_forall fun t => inferInstance)
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [TauCeti.MeasureTheory.bind_probabilityMeasure_pi_pi (fun j (t : ∀ j, Θ j) => K j (t j))
    (fun j => ((hK j).comp (measurable_pi_apply j)).aemeasurable) s hs,
    TauCeti.lintegral_fintype_prod_eq_prod ρ
      (f := fun j t => (K j t : Measure (X j)) (s j))
      fun j => (Measure.measurable_coe (hs j)).comp (hKm j)]
  exact Finset.prod_congr rfl fun j _ => (Measure.bind_apply (hs j) (hKm j).aemeasurable).symm

end MeasureTheory

namespace ProbabilityTheory

variable {ι X Θ : Type*} {κ : ι → Type*} {Ω S : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  [∀ i, MeasurableSpace (S i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  {l : Filter ι} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [TopologicalSpace.PseudoMetrizableSpace X] [BorelSpace X] [TopologicalSpace Θ]
  [SecondCountableTopology Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]

/-- **Chaos of conditionally almost independent particles.** Let the parameters `θ i k` be chaotic
with limit law `ρ`, and let `K` be a continuous family of laws. Given `ω`, let the particles `Y i k`
be drawn from `G i ω`. Suppose that for every `m`, on average over `ω`, the joint law of any `m`
distinct particles given `ω` is asymptotically the product of the laws `K (θ i k ω)`. Then under the
averaged law `∫ G i ω dP(ω)` the particles are chaotic, and their limit law is the mixture
`∫ K dρ`. -/
theorem isKacChaotic_of_conditional {G : ∀ i, Kernel (Ω i) (S i)} [∀ i, IsMarkovKernel (G i)]
    {θ : ∀ i, κ i → Ω i → Θ} {ρ : ProbabilityMeasure Θ} (hθ : IsKacChaotic P θ l ρ)
    {K : Θ → ProbabilityMeasure X} (hK : Continuous K) {Y : ∀ i, κ i → S i → X}
    (hY : ∀ i k, Measurable (Y i k))
    (h : ∀ (m : ℕ) (F : (Fin m → X) →ᵇ ℝ), Tendsto (fun p : Σ i, Fin m ↪ κ i =>
      ∫ ω, |∫ s, F (fun j => Y p.1 (p.2 j) s) ∂(G p.1 ω) -
        ∫ y, F y ∂(Measure.pi fun j => (K (θ p.1 (p.2 j) ω) : Measure X))| ∂P p.1)
      (l.comap Sigma.fst) (𝓝 0))
    {ν : ProbabilityMeasure X}
    (hν : (ν : Measure X) = (ρ : Measure Θ).bind fun t => (K t : Measure X)) :
    IsKacChaotic (fun i => G i ∘ₘ P i) Y l ν := by
  refine (isKacChaotic_iff_tendsto_integral fun i k => (hY i k).aemeasurable).2 fun m F => ?_
  -- the integral of `F` against the product of the laws, as a function of the parameters
  have hKm : Measurable K := hK.measurable_probabilityMeasure
  let Φ : (Fin m → Θ) →ᵇ ℝ := .ofNormedAddCommGroup
    (fun t => ∫ y, F y ∂(ProbabilityMeasure.pi fun j => K (t j)).toMeasure)
    ((ProbabilityMeasure.continuous_integral F).comp
      (ProbabilityMeasure.continuous_pi.comp (by fun_prop))) ‖F‖
    fun _ => abs_integral_le_of_forall_abs_le _ F.norm_coe_le_norm
  have hΦ (t : Fin m → Θ) : Φ t = ∫ y, F y ∂(Measure.pi fun j => (K (t j) : Measure X)) := rfl
  have hlim : ∫ t, Φ t ∂(Measure.pi fun _ : Fin m => (ρ : Measure Θ)) =
      ∫ y, F y ∂(Measure.pi fun _ : Fin m => (ν : Measure X)) := by
    have hpi : (Measure.pi fun _ : Fin m => (ν : Measure X)) =
        (Measure.pi fun _ : Fin m => (ρ : Measure Θ)).bind
          fun t => (ProbabilityMeasure.pi fun j => K (t j)).toMeasure := by
      rw [Measure.pi_bind _ fun _ => hKm, hν]
    have hm : Measurable fun t : Fin m → Θ => (ProbabilityMeasure.pi fun j => K (t j)).toMeasure :=
      TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure
        (fun j (t : Fin m → Θ) => K (t j)) fun j =>
        hKm.comp (measurable_pi_apply j)
    have hF := F.integrable (Measure.pi fun _ : Fin m => (ν : Measure X))
    rw [hpi] at hF ⊢
    exact (Measure.integral_bind hm.aemeasurable hF).symm
  have hmain := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (hθ m).forall_aemeasurable (hθ m).aemeasurable_limit).1 (hθ m) Φ
  simp only [id, hlim] at hmain
  refine tendsto_of_tendsto_of_dist hmain
    (squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) (h m F))
  have hFm : Measurable fun s => F (fun j => Y p.1 (p.2 j) s) :=
    F.continuous.measurable.comp (by fun_prop)
  have h1 : Integrable (fun ω => ∫ s, F (fun j => Y p.1 (p.2 j) s) ∂(G p.1 ω)) (P p.1) :=
    .of_bound hFm.stronglyMeasurable.integral_kernel.aestronglyMeasurable ‖F‖
      (.of_forall fun _ => abs_integral_le_of_forall_abs_le _ fun _ => F.norm_coe_le_norm _)
  have h2 : Integrable (fun ω => Φ fun j => θ p.1 (p.2 j) ω) (P p.1) :=
    .of_bound (Φ.continuous.measurable.comp_aemeasurable
      ((hθ m).forall_aemeasurable p)).aestronglyMeasurable ‖Φ‖
      (.of_forall fun _ => Φ.norm_coe_le_norm _)
  rw [Measure.integral_bind (G p.1).aemeasurable (.of_bound hFm.aestronglyMeasurable ‖F‖
    (.of_forall fun _ => F.norm_coe_le_norm _)), dist_comm, Real.dist_eq,
    ← integral_sub h1 h2]
  exact abs_integral_le_integral_abs

end ProbabilityTheory
