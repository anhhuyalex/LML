/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ProbabilityMeasureMeasurable
import LeanMachineLearning.ForMathlib.Probability.EmpiricalConvergence
import LeanMachineLearning.ForMathlib.Probability.Kernel.RadonNikodym
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Empirical measures of a conditionally i.i.d. sample

Let `η` be a random probability measure on a Polish space `X`, that is, a Markov kernel from a
measure space `(Ω, P)` to `X`, and let the sequence `x` be i.i.d. from `η ω` given `ω`.  The
empirical measures of `x` converge weakly to `η ω` almost surely (for the joint law of `ω` and `x`).
For fixed `ω` this is Varadarajan's theorem `ProbabilityTheory.ae_tendsto_empiricalMeasure`; the
joint statement needs in addition that the event is measurable in `(ω, x)`
(`ProbabilityTheory.Kernel.measurableSet_eq`).

## Main declarations

* `ProbabilityTheory.ae_compProd_tendsto_empiricalMeasure`: the convergence for a random measure.
-/

@[expose] public section

open TauCeti.Probability

open MeasureTheory Filter
open scoped Topology

namespace ProbabilityTheory

/-- **Varadarajan's theorem for a random measure.**  Let `ω ∼ P` and, given `ω`, let `x` be an
i.i.d. sequence with law `η ω` on a Polish space, so that `(ω, x)` has the law `P ⊗ₘ K` with
`K ω = (η ω)^{⊗ ℕ}`.  Then the empirical measures of `x` converge weakly to `η ω` almost surely. -/
theorem ae_compProd_tendsto_empiricalMeasure {Ω X : Type*} [MeasurableSpace Ω] [MetricSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] (P : Measure Ω) (η : Kernel Ω X)
    [IsMarkovKernel η] {K : Kernel Ω (ℕ → X)} (hK : ∀ ω, K ω = Measure.infinitePi fun _ => η ω) :
    ∀ᵐ p ∂(P ⊗ₘ K),
      Tendsto (TauCeti.Probability.empiricalMeasure p.2)
        atTop (𝓝 (η p.1).toProbabilityMeasure) := by
  obtain ⟨hC, g, hgm, hg⟩ := exists_measurable_tendsto_empiricalMeasure
    (y := fun i (x : ℕ → X) => x i) fun i => measurable_pi_apply i
  let κ : Kernel (Ω × (ℕ → X)) X :=
    ⟨fun p => g p.2, measurable_subtypeVal.comp (hgm.comp measurable_snd)⟩
  have : IsMarkovKernel κ := ⟨fun p => inferInstanceAs (IsProbabilityMeasure (g p.2 : Measure X))⟩
  have hE := (measurable_snd (α := Ω) hC).inter
    (Kernel.measurableSet_eq κ (η.comap Prod.fst measurable_fst))
  refine (Measure.ae_compProd_of_ae_ae hE (ae_of_all _ fun ω => ?_)).mono fun p hp => ?_
  · rw [hK]
    filter_upwards [ae_tendsto_empiricalMeasure (η ω)] with x hx
    exact ⟨⟨_, hx⟩, congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique (hg x ⟨_, hx⟩) hx)⟩
  · have h : g p.2 = (η p.1).toProbabilityMeasure := ProbabilityMeasure.toMeasure_injective hp.2
    exact h ▸ hg p.2 hp.1

end ProbabilityTheory
