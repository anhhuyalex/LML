/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# Convergence in distribution on product spaces

If `X i → Z` and `Y i → W` in distribution and the variables `X i`, `Y i` are independent, then the
pairs converge in distribution. Independence is expressed by a product of the sample spaces, which
may depend on the index.

## Main results

* `MeasureTheory.TendstoInDistribution.prodMap`: the joint limit of independent variables.
* `MeasureTheory.TendstoInDistribution.const_prodMk`: the joint limit with a convergent family of
  constants.
-/

public section

open Filter
open scoped Topology

namespace MeasureTheory

variable {ι E F : Type*} {l : Filter ι} [TopologicalSpace E] [MeasurableSpace E]
  [TopologicalSpace F] [MeasurableSpace F] [SecondCountableTopology E] [SecondCountableTopology F]
  [TopologicalSpace.PseudoMetrizableSpace E] [TopologicalSpace.PseudoMetrizableSpace F]
  {Ω Ψ : ι → Type*} {Ω' Ψ' : Type*} {mΩ : ∀ i, MeasurableSpace (Ω i)}
  {mΨ : ∀ i, MeasurableSpace (Ψ i)} {mΩ' : MeasurableSpace Ω'} {mΨ' : MeasurableSpace Ψ'}
  {μ : ∀ i, Measure (Ω i)} {ν : ∀ i, Measure (Ψ i)} {μ' : Measure Ω'} {ν' : Measure Ψ'}
  [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] [IsProbabilityMeasure μ']
  [IsProbabilityMeasure ν'] {X : ∀ i, Ω i → E} {Y : ∀ i, Ψ i → F} {Z : Ω' → E} {W : Ψ' → F}

/-- **Independent variables converge jointly in distribution** if each of them converges. The sample
spaces may depend on the index. -/
theorem TendstoInDistribution.prodMap [OpensMeasurableSpace E] [OpensMeasurableSpace F]
    (hX : TendstoInDistribution X l Z μ μ') (hY : TendstoInDistribution Y l W ν ν') :
    TendstoInDistribution (fun i z => (X i z.1, Y i z.2)) l (fun z => (Z z.1, W z.2))
      (fun i => (μ i).prod (ν i)) (μ'.prod ν') where
  forall_aemeasurable i := (hX.forall_aemeasurable i).comp_fst.prodMk
    (hY.forall_aemeasurable i).comp_snd
  aemeasurable_limit := hX.aemeasurable_limit.comp_fst.prodMk hY.aemeasurable_limit.comp_snd
  tendsto := by
    have h := (ProbabilityMeasure.continuous_prod.tendsto _).comp
      (hX.tendsto.prodMk_nhds hY.tendsto)
    refine (h.congr fun i => ?_).trans (le_of_eq (congrArg 𝓝 ?_))
    · exact Subtype.ext (Measure.map_prod_map_of_aemeasurable _ _ (hX.forall_aemeasurable i)
        (hY.forall_aemeasurable i))
    · exact Subtype.ext (Measure.map_prod_map_of_aemeasurable _ _ hX.aemeasurable_limit
        hY.aemeasurable_limit)

/-- If `X i → Z` in distribution and the constants `c i` converge to `a`, then `(c i, X i)` tends to
`(a, Z)` in distribution. -/
theorem TendstoInDistribution.const_prodMk [OpensMeasurableSpace E] [OpensMeasurableSpace F]
    (hY : TendstoInDistribution Y l W ν ν') {c : ι → E} {a : E} (hc : Tendsto c l (𝓝 a)) :
    TendstoInDistribution (fun i z => (c i, Y i z)) l (fun z => (a, W z)) ν ν' where
  forall_aemeasurable i := aemeasurable_const.prodMk (hY.forall_aemeasurable i)
  aemeasurable_limit := aemeasurable_const.prodMk hY.aemeasurable_limit
  tendsto := by
    have h := (ProbabilityMeasure.continuous_prod.tendsto _).comp
      (((continuous_diracProba.tendsto a).comp hc).prodMk_nhds hY.tendsto)
    refine (h.congr fun i => ?_).trans (le_of_eq (congrArg 𝓝 ?_))
    · refine Subtype.ext ((Measure.dirac_prod _).trans ?_)
      exact AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hY.forall_aemeasurable i)
    · refine Subtype.ext ((Measure.dirac_prod _).trans ?_)
      exact AEMeasurable.map_map_of_aemeasurable (by fun_prop) hY.aemeasurable_limit

end MeasureTheory

end
