/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors, Anh Nguyen
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# Slutsky's theorem for deterministic sequences

Mathlib's Slutsky theorem asks for all the random variables to live on one probability space.
For a deterministic second variable this is not needed, as for the rows of a triangular array.

## Main results

* `MeasureTheory.TendstoInDistribution.continuous_comp_prodMk_tendsto`: if `Xᵢ → Z` in
  distribution, `cᵢ → c` and `f` is continuous, then `f (Xᵢ, cᵢ) → f (Z, c)` in distribution.
* `MeasureTheory.TendstoInDistribution.add_tendsto_const`: the case of a deterministic shift.
-/

public section

open Filter TopologicalSpace
open scoped Topology

namespace MeasureTheory

variable {ι E T F Ω' : Type*} {l : Filter ι} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
  {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  {m' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
  [TopologicalSpace E] [MeasurableSpace E] {X : (i : ι) → Ω i → E} {Z : Ω' → E}

private lemma map_comp_prodMk_const [OpensMeasurableSpace E] [SecondCountableTopology E]
    [MeasurableSpace T] [TopologicalSpace T] [OpensMeasurableSpace T] [SecondCountableTopology T]
    [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F] {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (ν : Measure Ω₀) [IsProbabilityMeasure ν] {Y : Ω₀ → E} (hY : AEMeasurable Y ν) (t : T)
    {f : E × T → F} (hf : Continuous f) :
    ν.map (fun ω => f (Y ω, t)) = ((ν.map Y).prod (Measure.dirac t)).map f := by
  have : IsProbabilityMeasure (ν.map Y) := (Measure.isProbabilityMeasure_map_iff hY).2 ‹_›
  have hfm := hf.measurable
  rw [Measure.prod_dirac, Measure.map_map hfm (by fun_prop),
    AEMeasurable.map_map_of_aemeasurable (by fun_prop) hY]
  rfl

/-- **Slutsky's theorem** with a deterministic second variable, for random variables on varying
probability spaces. -/
theorem TendstoInDistribution.continuous_comp_prodMk_tendsto [SecondCountableTopology E]
    [PseudoMetrizableSpace E] [OpensMeasurableSpace E] [TopologicalSpace T]
    [SecondCountableTopology T] [PseudoMetrizableSpace T] [MeasurableSpace T]
    [OpensMeasurableSpace T] [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
    (h : TendstoInDistribution X l Z μ μ') {c : ι → T} {c₀ : T} (hc : Tendsto c l (𝓝 c₀))
    {f : E × T → F} (hf : Continuous f) :
    TendstoInDistribution (fun i ω => f (X i ω, c i)) l (fun ω => f (Z ω, c₀)) μ μ' := by
  have hfm (i : ι) : AEMeasurable (fun ω => f (X i ω, c i)) (μ i) :=
    hf.measurable.comp_aemeasurable ((h.forall_aemeasurable i).prodMk aemeasurable_const)
  refine ⟨hfm, hf.measurable.comp_aemeasurable (h.aemeasurable_limit.prodMk aemeasurable_const), ?_⟩
  have hδ : Tendsto (fun i => diracProba (c i)) l (𝓝 (diracProba c₀)) :=
    (continuous_diracProba.tendsto _).comp hc
  have hprod := (ProbabilityMeasure.continuous_prod.tendsto _).comp (h.tendsto.prodMk_nhds hδ)
  have := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hprod hf
  refine (this.congr fun i => ?_).trans_eq (congrArg 𝓝 ?_)
  · refine Subtype.ext ?_
    exact (map_comp_prodMk_const (μ i) (h.forall_aemeasurable i) (c i) hf).symm
  · refine Subtype.ext ?_
    exact (map_comp_prodMk_const μ' h.aemeasurable_limit c₀ hf).symm

/-- If `Xᵢ → Z` in distribution and `aᵢ → c`, then `Xᵢ + aᵢ → Z + c` in distribution. -/
theorem TendstoInDistribution.add_tendsto_const [AddCommMonoid E] [ContinuousAdd E]
    [SecondCountableTopology E] [PseudoMetrizableSpace E] [BorelSpace E]
    (h : TendstoInDistribution X l Z μ μ') {a : ι → E} {c : E} (ha : Tendsto a l (𝓝 c)) :
    TendstoInDistribution (fun i ω => X i ω + a i) l (fun ω => Z ω + c) μ μ' :=
  h.continuous_comp_prodMk_tendsto ha continuous_add

end MeasureTheory
