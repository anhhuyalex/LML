/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Semigroups.InvariantMap
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.MeasureTheory.Integral.Bind
public import TauCeti.Analysis.Semigroups.Generator.Basic

/-!
# Stationary measures of Feller semigroups

Let `E` be a locally compact space with a countable base and let `(κ t)` be Markov kernels on `E`
that act on the space `C₀(E, ℝ)` of continuous functions vanishing at infinity as a strongly
continuous semigroup `(P t)`. A finite measure `μ` is invariant under every `κ t` if and only if
`∫ A f dμ = 0` for every `f` in the domain of the generator `A`.

## Main results

* `MeasureTheory.Measure.ext_of_integral_eq_on_zeroAtInfty`: the integrals of the functions in
  `C₀(E, ℝ)` determine a finite regular measure.
* `ProbabilityTheory.Kernel.forall_invariant_iff_integral_generator_eq_zero`

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 9.6(b).
-/

public section

open MeasureTheory TauCeti.Semigroups
open scoped NNReal ZeroAtInfty CompactlySupported

variable {E : Type*} [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- Two finite regular measures are equal if every continuous function vanishing at infinity has
the same integral for both. -/
theorem MeasureTheory.Measure.ext_of_integral_eq_on_zeroAtInfty {μ ν : Measure E}
    [μ.Regular] [ν.Regular] (h : ∀ f : C₀(E, ℝ), ∫ x, f x ∂μ = ∫ x, f x ∂ν) : μ = ν :=
  Measure.ext_of_integral_eq_on_compactlySupported fun f =>
    h ⟨f.toContinuousMap, zero_at_infty f⟩

namespace ProbabilityTheory.Kernel

variable [SecondCountableTopology E]

/-- **Stationary measures and the generator**: for a Feller semigroup, a finite measure is invariant
at all times if and only if the integral of `A f` vanishes for every `f` in the domain of the
generator `A`. -/
theorem forall_invariant_iff_integral_generator_eq_zero {κ : ℝ≥0 → Kernel E E}
    [∀ t, IsFiniteKernel (κ t)] {S : StronglyContinuousSemigroup C₀(E, ℝ)}
    (hS : ∀ t f x, S t f x = ∫ y, f y ∂κ t x) (μ : Measure E) [IsFiniteMeasure μ] :
    (∀ t, (κ t).Invariant μ) ↔ ∀ f : S.generator.domain, ∫ x, S.generator f x ∂μ = 0 := by
  have hint (ν : Measure E) [IsFiniteMeasure ν] (f : C₀(E, ℝ)) : Integrable f ν :=
    f.toBCF.integrable ν
  let φ : C₀(E, ℝ) →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun f := ∫ x, f x ∂μ
      map_add' f g := integral_add (hint μ f) (hint μ g)
      map_smul' c f := integral_const_mul c f } (μ.real Set.univ) fun f => by
        simpa using f.toBCF.norm_integral_le_mul_norm μ
  refine Iff.trans (forall_congr' fun t => ?_) (S.comp_eq_iff_forall_generator φ)
  have hbind (f : C₀(E, ℝ)) : φ (S t f) = ∫ x, f x ∂μ.bind (κ t) := by
    rw [Measure.integral_bind (κ t).measurable.aemeasurable (hint _ f)]
    exact integral_congr_ae (.of_forall (hS t f))
  refine ⟨fun h => ?_, fun h => ?_⟩
  · ext f
    exact (hbind f).trans (by rw [h.def]; rfl)
  · exact Measure.ext_of_integral_eq_on_zeroAtInfty fun f =>
      (hbind f).symm.trans (DFunLike.congr_fun h f)

end ProbabilityTheory.Kernel
