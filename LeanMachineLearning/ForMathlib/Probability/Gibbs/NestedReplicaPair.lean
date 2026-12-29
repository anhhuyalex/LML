/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeProduct
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExpSumReplicas
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FiniteGibbsMeasure
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.InterpolationReplica
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AddConst
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Nested two-replica Gibbs averages

For a random energy `E η ω` depending on two independent sources of disorder, the three-level
average `∫ η, ∫ ω, ∫ p, Θ p.1 p.2 ∂(tilted (E η ω) ⊗ tilted (E η ω))` of a deterministic
two-replica observable is monotone and affine in `Θ`.  These are the finite-measure
bookkeeping steps used by every interpolation estimate that compares two such averages.
-/

@[expose] public section

open ProbabilityTheory

namespace MeasureTheory

section Nested

variable {Ω₀ Ω α : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω] [Finite α] [Nonempty α]
  [MeasurableSpace α] [MeasurableSingletonClass α]
  (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (P : Measure Ω) [IsProbabilityMeasure P]
  (E : Ω₀ → Ω → α → ℝ) (hE : ∀ a, Measurable (fun x : Ω₀ × Ω => E x.1 x.2 a))

include hE in
/-- Integrability of the inner levels of a nested two-replica average of a deterministic
observable. -/
theorem integrable_nested_prod_gibbs (Θ : α → α → ℝ) :
    (∀ η, Integrable (fun ω => ∫ p : α × α, Θ p.1 p.2
      ∂((Measure.count.tilted (E η ω)).prod (Measure.count.tilted (E η ω)))) P) ∧
    Integrable (fun η => ∫ ω, ∫ p : α × α, Θ p.1 p.2
      ∂((Measure.count.tilted (E η ω)).prod (Measure.count.tilted (E η ω))) ∂P) P₀ := by
  refine ⟨fun η => integrable_integral_prod_count_tilted_det (P := P)
    (A := fun ω a => E η ω a) (fun a => (hE a).comp measurable_prodMk_left) Θ, ?_⟩
  exact (integrable_integral_prod_count_tilted_det (P := P₀.prod P)
    (A := fun (x : Ω₀ × Ω) a => E x.1 x.2 a) hE Θ).integral_prod_left

include hE in
/-- **Domination of a nested two-replica average.** -/
theorem abs_integral_nested_prod_gibbs_le {G H : α → α → ℝ} (hGH : ∀ a b, |G a b| ≤ H a b) :
    |∫ η, ∫ ω, ∫ p : α × α, G p.1 p.2
        ∂((Measure.count.tilted (E η ω)).prod (Measure.count.tilted (E η ω))) ∂P ∂P₀| ≤
      ∫ η, ∫ ω, ∫ p : α × α, H p.1 p.2
        ∂((Measure.count.tilted (E η ω)).prod (Measure.count.tilted (E η ω))) ∂P ∂P₀ := by
  obtain ⟨h2, h3⟩ := integrable_nested_prod_gibbs P₀ P E hE H
  exact abs_integral_integral_integral_le P₀ P
    (fun η ω => (Measure.count.tilted (E η ω)).prod (Measure.count.tilted (E η ω)))
    (G := fun _ _ p => G p.1 p.2) (H := fun _ _ p => H p.1 p.2) (fun _ _ p => hGH p.1 p.2)
    (fun _ _ => Integrable.of_finite) h2 h3

include hE in
/-- **Affine maps pass through a nested two-replica average.** -/
theorem integral_nested_prod_gibbs_affine (f : α → α → ℝ) (c₁ c₂ : ℝ) :
    ∫ η, ∫ ω, ∫ p : α × α, (c₁ * f p.1 p.2 + c₂)
        ∂((Measure.count.tilted (E η ω)).prod (Measure.count.tilted (E η ω))) ∂P ∂P₀ =
      c₁ * (∫ η, ∫ ω, ∫ p : α × α, f p.1 p.2
        ∂((Measure.count.tilted (E η ω)).prod (Measure.count.tilted (E η ω))) ∂P ∂P₀) + c₂ := by
  obtain ⟨h2, h3⟩ := integrable_nested_prod_gibbs P₀ P E hE f
  have e1 (η : Ω₀) (ω : Ω) : (∫ p : α × α, (c₁ * f p.1 p.2 + c₂)
        ∂((Measure.count.tilted (E η ω)).prod (Measure.count.tilted (E η ω)))) =
      c₁ * (∫ p : α × α, f p.1 p.2
        ∂((Measure.count.tilted (E η ω)).prod (Measure.count.tilted (E η ω)))) + c₂ := by
    rw [integral_add_const_of_isProbabilityMeasure _ _ _ .of_finite, integral_const_mul]
  have e2 (η : Ω₀) : (∫ ω, (c₁ * (∫ p : α × α, f p.1 p.2
        ∂((Measure.count.tilted (E η ω)).prod (Measure.count.tilted (E η ω)))) + c₂) ∂P) =
      c₁ * (∫ ω, ∫ p : α × α, f p.1 p.2
        ∂((Measure.count.tilted (E η ω)).prod (Measure.count.tilted (E η ω))) ∂P) + c₂ := by
    rw [integral_add_const_of_isProbabilityMeasure _ _ _ ((h2 η).const_mul c₁), integral_const_mul]
  simp_rw [e1, e2]
  rw [integral_add_const_of_isProbabilityMeasure _ _ _ (h3.const_mul c₁), integral_const_mul]

end Nested

section TwoReplica

variable {α β : Type*} [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]

/-- **Reindexing two replicas along an equivalence.** -/
theorem integral_prod_count_tilted_equiv (e : β ≃ α) (f : α → ℝ) (Θ : α → α → ℝ) :
    ∫ p : α × α, Θ p.1 p.2 ∂((Measure.count.tilted f).prod (Measure.count.tilted f)) =
      ∫ p : β × β, Θ (e p.1) (e p.2)
        ∂((Measure.count.tilted fun b => f (e b)).prod
          (Measure.count.tilted fun b => f (e b))) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [integral_prod_count_tilted_eq_double_sum f Θ,
    integral_prod_count_tilted_eq_double_sum (fun b => f (e b)) (fun a b => Θ (e a) (e b)),
    ← e.sum_comp (fun a => Real.exp (f a))]
  congr 1
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← e.sum_comp]

end TwoReplica

end MeasureTheory
