/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.RandomMeasureTight
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.KacChaos
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.TendstoInDistributionConst

/-!
# Empirical measures and chaos: tightness, and maps which are continuous almost everywhere

Sznitman's complements to the equivalence of chaos and the convergence of the empirical measures.
The empirical measures of systems of particles are tight if and only if the laws of one particle
are tight. Chaos passes to the images of the particles under a map which is continuous at almost
every point for the limit law. The same holds for the convergence in law of random measures.

## Main statements

* `ProbabilityTheory.isTightMeasureSet_empiricalMeasure_iff`: tightness of the empirical measures.
* `ProbabilityTheory.IsKacChaotic.comp_of_ae_continuousAt`: chaos of the images.
* `MeasureTheory.TendstoInDistribution.probabilityMeasure_map`: images of random measures.
* `ProbabilityTheory.ae_map_eq_of_isKacChaotic`: if the images are chaotic, then almost every
  limit of the empirical measures has the same image.

## References

* A.-S. Sznitman, *Topics in propagation of chaos*, Lecture Notes in Mathematics 1464 (1991),
  Chapter I, Propositions 2.2 and 2.4.
-/

@[expose] public section

open MeasureTheory Filter TauCeti.Probability TopologicalSpace Set
open scoped Topology BoundedContinuousFunction ENNReal

namespace MeasureTheory

variable {X X' : Type*} [TopologicalSpace X] [PseudoMetrizableSpace X] [MeasurableSpace X]
  [BorelSpace X] [TopologicalSpace X'] [MeasurableSpace X'] [BorelSpace X']

/-- The image of a probability measure under `f` depends continuously on the measure at every
measure for which `f` is continuous at almost every point. -/
theorem ProbabilityMeasure.continuousAt_map {f : X → X'} (hf : Measurable f)
    {m : ProbabilityMeasure X} (hm : ∀ᵐ x ∂(m : Measure X), ContinuousAt f x) :
    ContinuousAt (fun m : ProbabilityMeasure X => m.map f) m :=
  tendsto_map_of_ae_continuousAt tendsto_id (fun _ => hf.aemeasurable) hm

variable [SecondCountableTopology X] [PseudoMetrizableSpace X'] [SecondCountableTopology X']
  {ι Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] [MeasurableSpace Ω']
  {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] {P' : Measure Ω'}
  [IsProbabilityMeasure P'] {l : Filter ι}
  [OpensMeasurableSpace (ProbabilityMeasure X)]
  {μ : ∀ i, Ω i → ProbabilityMeasure X} {η : Ω' → ProbabilityMeasure X}

/-- **Images of random measures.** If random probability measures converge in law to `η`, and `f` is
continuous at almost every point for almost every value of `η`, then their images under `f` converge
in law to the image of `η`. -/
theorem TendstoInDistribution.probabilityMeasure_map [BorelSpace (ProbabilityMeasure X')]
    (h : TendstoInDistribution μ l η P P')
    {f : X → X'} (hf : Measurable f)
    (hη : ∀ᵐ ω ∂P', ∀ᵐ x ∂(η ω : Measure X), ContinuousAt f x) :
    TendstoInDistribution (fun i ω => (μ i ω).map f) l (fun ω => (η ω).map f) P P' := by
  have hm : Measurable fun m : ProbabilityMeasure X => m.map f :=
    ((Measure.measurable_map f hf).comp measurable_subtypeVal).subtype_mk
  let := pseudoMetrizableSpacePseudoMetric (ProbabilityMeasure X')
  refine h.comp_of_ae_continuousAt (fun _ => hm.aemeasurable) ?_
  refine (ae_map_iff h.aemeasurable_limit (measurableSet_of_continuousAt _)).2 ?_
  exact hη.mono fun ω hω => ProbabilityMeasure.continuousAt_map hf hω

/-- **Integrals of an almost everywhere continuous function against random measures.** If random
probability measures converge in law to `η`, and the bounded function `f` is continuous at almost
every point for almost every value of `η`, then the integrals of `f` converge in law. -/
theorem TendstoInDistribution.integral_probabilityMeasure (h : TendstoInDistribution μ l η P P')
    {f : X → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (hη : ∀ᵐ ω ∂P', ∀ᵐ x ∂(η ω : Measure X), ContinuousAt f x) :
    TendstoInDistribution (fun i ω => ∫ x, f x ∂(μ i ω : Measure X)) l
      (fun ω => ∫ x, f x ∂(η ω : Measure X)) P P' := by
  let g : ℝ →ᵇ ℝ := .ofNormedAddCommGroup (fun t => max (-C) (min C t)) (by fun_prop) |C| fun t =>
    abs_le.2 ⟨by have := neg_abs_le C; have := le_abs_self C; grind,
      by have := neg_abs_le C; have := le_abs_self C; grind⟩
  have hg (m : ProbabilityMeasure X) :
      ∫ t, g t ∂((m.map f : ProbabilityMeasure ℝ) : Measure ℝ) = ∫ x, f x ∂(m : Measure X) := by
    rw [ProbabilityMeasure.toMeasure_map, integral_map hf.aemeasurable
      g.continuous.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have := abs_le.1 (hC x)
    simp [g, this]
  simpa only [Function.comp_def, hg] using
    (h.probabilityMeasure_map hf hη).continuous_comp (ProbabilityMeasure.continuous_integral g)

end MeasureTheory

namespace ProbabilityTheory

section Tight

variable {ι X : Type*} {κ : ι → Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] [MeasurableSpace X]
  {Y : ∀ i, κ i → Ω i → X} [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)]

/-- The intensity of the empirical measure of identically distributed particles is the law of one
particle. -/
theorem bind_map_empiricalMeasureOfFintype {κ Ω : Type*} [Fintype κ] [Nonempty κ]
    [MeasurableSpace Ω] {P : Measure Ω} {Y : κ → Ω → X} (hY : ∀ k, AEMeasurable (Y k) P) (k₀ : κ)
    (hlaw : ∀ k, P.map (Y k) = P.map (Y k₀)) :
    (P.map fun ω => empiricalMeasureOfFintype fun k => Y k ω).bind
      (fun m => (m : Measure X)) = P.map (Y k₀) := by
  have hE : AEMeasurable (fun ω => empiricalMeasureOfFintype fun k => Y k ω) P :=
    measurable_empiricalMeasureOfFintype.comp_aemeasurable (by fun_prop)
  ext s hs
  have hc : Measurable fun m : ProbabilityMeasure X => (m : Measure X) := measurable_subtypeVal
  have hms := (Measure.measurable_coe hs).comp hc
  have hi (k : κ) : AEMeasurable (fun ω => s.indicator (1 : X → ℝ≥0∞) (Y k ω)) P :=
    (measurable_one.indicator hs).comp_aemeasurable (hY k)
  have hk (k : κ) : ∫⁻ ω, s.indicator (1 : X → ℝ≥0∞) (Y k ω) ∂P = P.map (Y k₀) s := by
    rw [← lintegral_map' (measurable_one.indicator hs).aemeasurable (hY k), hlaw k,
      lintegral_indicator_one hs]
  refine (Measure.bind_apply hs hc.aemeasurable).trans
    ((lintegral_map' hms.aemeasurable hE).trans ?_)
  simp only [Function.comp_apply, ← lintegral_indicator_one hs,
    lintegral_empiricalMeasureOfFintype (measurable_one.indicator hs)]
  rw [lintegral_const_mul'' _ (by fun_prop), lintegral_finsetSum' _ fun k _ => hi k]
  simp only [hk, lintegral_indicator_one hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

/-- **Tightness of the empirical measures.** On a Polish space, the laws of the empirical measures
of systems of identically distributed particles are tight if and only if the laws of one particle
of each system are tight. -/
theorem isTightMeasureSet_empiricalMeasure_iff [TopologicalSpace X] [PolishSpace X] [BorelSpace X]
    (hY : ∀ i k, AEMeasurable (Y i k) (P i)) (k₀ : ∀ i, κ i)
    (hlaw : ∀ i k, (P i).map (Y i k) = (P i).map (Y i (k₀ i))) :
    IsTightMeasureSet
        (range fun i => (P i).map fun ω => empiricalMeasureOfFintype fun k => Y i k ω) ↔
      IsTightMeasureSet (range fun i => (P i).map (Y i (k₀ i))) := by
  rw [← isTightMeasureSet_bind_iff]
  · rw [← range_comp]
    simp only [Function.comp_def,
      fun i => bind_map_empiricalMeasureOfFintype (hY i) (k₀ i) (hlaw i)]
  · rintro _ ⟨i, rfl⟩
    infer_instance

end Tight

section Map

variable {ι X X' : Type*} {κ : ι → Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] {l : Filter ι} [TopologicalSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace X']
  [SecondCountableTopology X'] [MeasurableSpace X'] [BorelSpace X']
  {Y : ∀ i, κ i → Ω i → X} {f : X → X'}

/-- **Chaos passes to images under a map which is continuous almost everywhere** for the limit law.
The particles need not be exchangeable. -/
theorem IsKacChaotic.comp_of_ae_continuousAt [PseudoMetrizableSpace X] {ν : ProbabilityMeasure X}
    (h : IsKacChaotic P Y l ν) (hf : Measurable f)
    (hν : ∀ᵐ x ∂(ν : Measure X), ContinuousAt f x) :
    IsKacChaotic P (fun i k ω => f (Y i k ω)) l (ν.map f) := fun m => by
  have hF : Measurable fun (y : Fin m → X) j => f (y j) := by fun_prop
  have hc : ∀ᵐ y ∂(Measure.pi fun _ : Fin m => (ν : Measure X)).map id,
      ContinuousAt (fun (y : Fin m → X) j => f (y j)) y := by
    rw [Measure.map_id]
    filter_upwards [ae_all_iff.2 fun j => (measurePreserving_eval
      (fun _ : Fin m => (ν : Measure X)) j).quasiMeasurePreserving.ae hν] with y hy
    exact continuousAt_pi.2 fun j => (hy j).comp (continuous_apply j).continuousAt
  exact ((h m).comp_of_ae_continuousAt (fun _ => hF.aemeasurable) hc).congr_map
    (fun p => hF.comp_aemeasurable ((h m).forall_aemeasurable p)) aemeasurable_id
    (.of_forall fun _ => rfl) <| by simp [Measure.pi_map_pi fun _ => hf.aemeasurable]

/-- **Chaotic images determine the images of the random limits.** Suppose that the empirical
measures converge in law to a random measure `η`, and that `f` is continuous at almost every point
for almost every value of `η`. If the systems of the images `f (Y i k)` are chaotic with limit law
`ν`, then almost every value of `η` has the image `ν` under `f`. -/
theorem ae_map_eq_of_isKacChaotic [PseudoMetrizableSpace X] [PseudoMetrizableSpace X']
    [OpensMeasurableSpace (ProbabilityMeasure X)] [BorelSpace (ProbabilityMeasure X')] [l.NeBot]
    [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (hY : ∀ i k, AEMeasurable (Y i k) (P i))
    (hcard : Tendsto (fun i => Fintype.card (κ i)) l atTop) {η : Ω' → ProbabilityMeasure X}
    (h : TendstoInDistribution (fun i ω => empiricalMeasureOfFintype fun k => Y i k ω) l η P P')
    (hf : Measurable f) (hη : ∀ᵐ ω ∂P', ∀ᵐ x ∂(η ω : Measure X), ContinuousAt f x)
    {ν : ProbabilityMeasure X'} (hν : IsKacChaotic P (fun i k ω => f (Y i k ω)) l ν) :
    ∀ᵐ ω ∂P', (η ω).map f = ν := by
  have hfY (i : ι) (k : κ i) : AEMeasurable (fun ω => f (Y i k ω)) (P i) :=
    hf.comp_aemeasurable (hY i k)
  have h1 := h.probabilityMeasure_map hf hη
  simp only [map_empiricalMeasureOfFintype hf, Function.comp_def] at h1
  have h2 : TendstoInDistribution (fun i ω => empiricalMeasureOfFintype fun k => f (Y i k ω)) l
      (fun _ : Ω' => ν) P P' := (tendstoInDistribution_const_iff_forall_nhds fun i =>
    measurable_empiricalMeasureOfFintype.comp_aemeasurable (by fun_prop)).2
    (tendsto_measure_empiricalMeasure_notMem_nhds_of_pair hfY hcard (hν 2))
  have h3 := tendstoInDistribution_unique _ h1 h2
  have h4 : ∀ᵐ m ∂P'.map (fun ω => (η ω).map f), m = ν := by
    rw [h3, Measure.map_const, measure_univ, one_smul]
    exact (ae_dirac_iff (measurableSet_singleton ν)).2 rfl
  exact ae_of_ae_map h1.aemeasurable_limit h4

end Map

end ProbabilityTheory
