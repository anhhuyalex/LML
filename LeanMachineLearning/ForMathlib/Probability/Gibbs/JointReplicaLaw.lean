/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedPi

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

/-- The joint law of `exists_forall_integral_integral_pi_tilted_eq` is a probability measure if the
law of the disorder and all Gibbs measures are. This form is for real-valued observables. -/
theorem exists_isProbabilityMeasure_forall_integral_integral_pi_tilted_eq {Ω α ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [Fintype ι] {μ : Measure α} [SigmaFinite μ]
    {E : Ω → α → ℝ} (hE : Measurable fun p : Ω × α => E p.1 p.2) (P : Measure Ω)
    [IsProbabilityMeasure P] (hprob : ∀ ω, IsProbabilityMeasure (μ.tilted (E ω))) :
    ∃ Q : Measure (Ω × (ι → α)), IsProbabilityMeasure Q ∧ ∀ {G : Ω → (ι → α) → ℝ} {C : ℝ},
      Measurable (fun p : Ω × (ι → α) => G p.1 p.2) → (∀ ω σ, |G ω σ| ≤ C) →
      ∫ ω, ∫ σ, G ω σ ∂(Measure.pi fun _ : ι => μ.tilted (E ω)) ∂P = ∫ p, G p.1 p.2 ∂Q := by
  obtain ⟨Q, hQ, hQi⟩ := exists_forall_integral_integral_pi_tilted_eq (ι := ι) (μ := μ) hE P
  refine ⟨Q, ⟨(ENNReal.toReal_eq_one_iff _).1 ?_⟩, fun hG hC => hQi hG.stronglyMeasurable hC⟩
  have h := hQi (G := fun (_ : Ω) (_ : ι → α) => (1 : ℝ)) (C := 1) stronglyMeasurable_const
    fun _ _ => norm_one.le
  simpa [Measure.real] using h.symm

/-- The average of `(A - c) F` in two parts, for bounded observables `A` and `F` of the disorder and
the replicas. -/
theorem integral_integral_pi_tilted_sub_const_mul {Ω α ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Fintype ι] {μ : Measure α} [SigmaFinite μ] {E : Ω → α → ℝ}
    (hE : Measurable fun p : Ω × α => E p.1 p.2) (P : Measure Ω) [IsFiniteMeasure P]
    {A F : Ω → (ι → α) → ℝ} (hA : Measurable fun p : Ω × (ι → α) => A p.1 p.2)
    (hF : Measurable fun p : Ω × (ι → α) => F p.1 p.2) {a C : ℝ} (hAb : ∀ ω σ, |A ω σ| ≤ a)
    (hFb : ∀ ω σ, |F ω σ| ≤ C) (c : ℝ) :
    ∫ ω, ∫ σ, (A ω σ - c) * F ω σ ∂(Measure.pi fun _ : ι => μ.tilted (E ω)) ∂P =
      ∫ ω, ∫ σ, F ω σ * A ω σ ∂(Measure.pi fun _ : ι => μ.tilted (E ω)) ∂P -
        c * ∫ ω, ∫ σ, F ω σ ∂(Measure.pi fun _ : ι => μ.tilted (E ω)) ∂P := by
  obtain ⟨Q, hQ, hQi⟩ := exists_forall_integral_integral_pi_tilted_eq (ι := ι) (μ := μ) hE P
  have hFA (ω σ) : |F ω σ * A ω σ| ≤ C * a := abs_mul_le_mul_of_abs_le (hFb ω σ) (hAb ω σ)
  have hi : Integrable (fun p : Ω × (ι → α) => F p.1 p.2 * A p.1 p.2) Q :=
    .of_bound (hF.mul hA).aestronglyMeasurable _ (.of_forall fun p => hFA p.1 p.2)
  have hiF : Integrable (fun p : Ω × (ι → α) => F p.1 p.2) Q :=
    .of_bound hF.aestronglyMeasurable _ (.of_forall fun p => hFb p.1 p.2)
  calc _ = ∫ p, (A p.1 p.2 - c) * F p.1 p.2 ∂Q :=
        hQi (G := fun ω σ => (A ω σ - c) * F ω σ) ((hA.sub_const c).mul hF).stronglyMeasurable
          fun ω σ => abs_mul_le_mul_of_abs_le ((abs_sub _ _).trans (add_le_add (hAb ω σ) le_rfl))
            (hFb ω σ)
    _ = ∫ p, (F p.1 p.2 * A p.1 p.2 - c * F p.1 p.2) ∂Q :=
        congrArg (integral Q) (funext fun p => by ring)
    _ = ∫ p, F p.1 p.2 * A p.1 p.2 ∂Q - c * ∫ p, F p.1 p.2 ∂Q := by
        rw [integral_sub hi (hiF.const_mul c), integral_const_mul]
    _ = _ := by
        rw [hQi (G := fun ω σ => F ω σ * A ω σ) (hF.mul hA).stronglyMeasurable hFA,
          hQi (G := F) hF.stronglyMeasurable hFb]

end MeasureTheory
