/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors, Anh Nguyen
-/
module

public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Slutsky

/-!
# Adding a convergent deterministic sequence to a sequence converging in distribution

Mathlib's Slutsky theorem asks for all the random variables to live on one probability space.
For a deterministic shift this is not needed, as for the rows of a triangular array; it follows
from Tau Ceti's Slutsky lemma on varying spaces.

## Main results

* `MeasureTheory.TendstoInDistribution.add_tendsto_const`.
-/

public section

open Filter TauCeti
open scoped Topology

namespace MeasureTheory

variable {ι E Ω' : Type*} {l : Filter ι} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
  {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  {m' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
  [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  [AddCommMonoid E] [ContinuousAdd E] {X : (i : ι) → Ω i → E} {Z : Ω' → E}

/-- If `Xᵢ → Z` in distribution and `aᵢ → c`, then `Xᵢ + aᵢ → Z + c` in distribution. -/
theorem TendstoInDistribution.add_tendsto_const (h : TendstoInDistribution X l Z μ μ')
    {a : ι → E} {c : E} (ha : Tendsto a l (𝓝 c)) :
    TendstoInDistribution (fun i ω => X i ω + a i) l (fun ω => Z ω + c) μ μ' := by
  have hW : TendstoInProbability μ (fun i (_ : Ω i) => a i) l c :=
    TendstoInProbability.of_tendsto_center ha fun ε hε => by simp [hε.not_ge, tendsto_const_nhds]
  exact (h.prodMk_of_tendstoInProbability (fun i => aemeasurable_const) hW).continuous_comp
    continuous_add

end MeasureTheory
