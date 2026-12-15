/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ProbabilityMeasureMeasurable
public import LeanMachineLearning.ForMathlib.Probability.EmpiricalConvergence
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Empirical measures of a conditionally i.i.d. sample

Let `η` be a random probability measure on a Polish space `X`, that is, a Markov kernel from a
measure space `(Ω, P)` to `X`, and let the sequence `x` be i.i.d. from `η ω` given `ω`.  The
empirical measures of `x` converge weakly to `η ω` almost surely (for the joint law of `ω` and `x`).
For fixed `ω` this is Varadarajan's theorem `ProbabilityTheory.ae_tendsto_empiricalMeasure`; the
joint statement needs in addition that the event is measurable in `(ω, x)`.

## Main declarations

* `MeasureTheory.measurableSet_setOf_measure_eq`: `{a | μ a = ν a}` is measurable for two measurable
  families of finite measures on a second countable Borel space.
* `ProbabilityTheory.ae_compProd_tendsto_empiricalMeasure`: the convergence for a random measure.
-/

@[expose] public section

open MeasureTheory Filter Set TopologicalSpace
open scoped Topology

namespace MeasureTheory

/-- The set of parameters at which two measurable families of finite measures agree is measurable:
two finite measures on a second countable space are equal as soon as they agree on the countably
many finite unions of basic open sets. -/
theorem measurableSet_setOf_measure_eq {α X : Type*} [MeasurableSpace α] [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {μ ν : α → Measure X}
    [∀ a, IsFiniteMeasure (μ a)] (hμ : Measurable μ) (hν : Measurable ν) :
    MeasurableSet {a | μ a = ν a} := by
  have : Countable (countableBasis X) := (countable_countableBasis X).to_subtype
  have hiff : {a | μ a = ν a} = ⋂ F : Finset (countableBasis X),
      {a | μ a (⋃ b ∈ F, (b : Set X)) = ν a (⋃ b ∈ F, (b : Set X))} := by
    ext a
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun h F => by rw [h], fun h => ?_⟩
    have hopen : ∀ G : Set X, IsOpen G → μ a G = ν a G := fun G hG => by
      simp only [measure_isOpen_eq_iSup_finset_biUnion _ hG, h]
    exact ext_of_generate_finite _ (BorelSpace.measurable_eq (α := X)) isPiSystem_isOpen hopen
      (hopen _ isOpen_univ)
  rw [hiff]
  refine MeasurableSet.iInter fun F => ?_
  have hF : MeasurableSet (⋃ b ∈ F, (b : Set X)) :=
    (isOpen_biUnion fun b _ => isOpen_of_mem_countableBasis b.2).measurableSet
  exact measurableSet_eq_fun ((Measure.measurable_coe hF).comp hμ)
    ((Measure.measurable_coe hF).comp hν)

end MeasureTheory

namespace ProbabilityTheory

/-- **Varadarajan's theorem for a random measure.**  Let `ω ∼ P` and, given `ω`, let `x` be an
i.i.d. sequence with law `η ω` on a Polish space, so that `(ω, x)` has the law `P ⊗ₘ K` with
`K ω = (η ω)^{⊗ ℕ}`.  Then the empirical measures of `x` converge weakly to `η ω` almost surely. -/
theorem ae_compProd_tendsto_empiricalMeasure {Ω X : Type*} [MeasurableSpace Ω] [MetricSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] (P : Measure Ω) (η : Kernel Ω X)
    [IsMarkovKernel η] {K : Kernel Ω (ℕ → X)} (hK : ∀ ω, K ω = Measure.infinitePi fun _ => η ω) :
    ∀ᵐ p ∂(P ⊗ₘ K),
      Tendsto (fun n : ℕ => (empiricalMeasure fun i : Fin (n + 1) => p.2 i).toProbabilityMeasure)
        atTop (𝓝 (η p.1).toProbabilityMeasure) := by
  obtain ⟨hC, g, hgm, hg⟩ := exists_measurable_tendsto_empiricalMeasure
    (y := fun i (x : ℕ → X) => x i) fun i => measurable_pi_apply i
  have hE := (measurable_snd (α := Ω) hC).inter (measurableSet_setOf_measure_eq
    (μ := fun p : Ω × (ℕ → X) => (g p.2 : Measure X)) (ν := fun p => η p.1)
    (measurable_subtype_coe.comp (hgm.comp measurable_snd)) (η.measurable.comp measurable_fst))
  refine (Measure.ae_compProd_of_ae_ae hE (ae_of_all _ fun ω => ?_)).mono fun p hp => ?_
  · rw [hK]
    filter_upwards [ae_tendsto_empiricalMeasure (η ω)] with x hx
    exact ⟨⟨_, hx⟩, congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique (hg x ⟨_, hx⟩) hx)⟩
  · have h : g p.2 = (η p.1).toProbabilityMeasure := ProbabilityMeasure.toMeasure_injective hp.2
    exact h ▸ hg p.2 hp.1

end ProbabilityTheory
