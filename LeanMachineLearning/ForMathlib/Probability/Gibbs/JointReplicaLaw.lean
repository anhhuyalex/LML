/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# The joint law of the disorder and the replicas

The expectation `𝔼 ⟨G⟩` of a replica observable is an iterated integral: first over the replicas,
which have the Gibbs law `μ.tilted (E ω)`, then over the disorder `ω`. For bounded observables it is
the integral over one finite measure on pairs `(ω, σ)`. General inequalities for moments on one
measure space then apply to `𝔼 ⟨·⟩`.
-/

public section

namespace MeasureTheory

open ProbabilityTheory

/-- **The disorder and the replicas have a joint law:** one finite measure `Q` on `Ω × (ι → α)`
represents `𝔼 ⟨G⟩` for all bounded measurable observables `G`. No normalization of the Gibbs
measures is needed. -/
theorem exists_forall_integral_integral_pi_tilted_eq {Ω α ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Fintype ι] {μ : Measure α} [SigmaFinite μ] {E : Ω → α → ℝ}
    (hE : Measurable fun p : Ω × α => E p.1 p.2) (P : Measure Ω) [IsFiniteMeasure P] :
    ∃ Q : Measure (Ω × (ι → α)), IsFiniteMeasure Q ∧
      ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : Ω → (ι → α) → V} {C : ℝ},
        StronglyMeasurable (fun p : Ω × (ι → α) => G p.1 p.2) → (∀ ω σ, ‖G ω σ‖ ≤ C) →
        ∫ ω, ∫ σ, G ω σ ∂(Measure.pi fun _ : ι => μ.tilted (E ω)) ∂P = ∫ p, G p.1 p.2 ∂Q := by
  have hJ : Measurable fun p : Ω × (ι → α) => ∑ i, E p.1 (p.2 i) :=
    Finset.measurable_sum _ fun i _ => hE.comp (measurable_fst.prodMk
      ((measurable_pi_apply i).comp measurable_snd))
  let κ : Kernel Ω (ι → α) :=
    ⟨fun ω => (Measure.pi fun _ : ι => μ).tilted fun σ => ∑ i, E ω (σ i),
      Measure.measurable_tilted _ hJ⟩
  have : IsFiniteKernel κ := ⟨1, ENNReal.one_lt_top, fun ω =>
    prob_le_one (μ := (Measure.pi fun _ : ι => μ).tilted fun σ => ∑ i, E ω (σ i))⟩
  refine ⟨P.compProd κ, inferInstance, fun {V} _ _ {G C} hG hC => ?_⟩
  have hint : Integrable (fun p => G p.1 p.2) (P.compProd κ) :=
    .of_bound hG.aestronglyMeasurable C (.of_forall fun p => hC p.1 p.2)
  simp_rw [pi_tilted_eq_tilted_pi]
  exact (Measure.integral_compProd hint).symm

end MeasureTheory
