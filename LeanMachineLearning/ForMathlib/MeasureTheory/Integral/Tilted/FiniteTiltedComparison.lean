/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Comparison of the Gibbs masses of two sets of a finite space

* `MeasureTheory.real_count_tilted_le_exp_neg_of_sum_le`: let `G` be the Gibbs measure of the energy
  `U` on a finite space. If `U` is not much larger than `V₁` on `B ⊆ C₁` and much larger than `V₀`
  on `C₀`, and the restricted partition sum of `V₁` on `C₁` is not much larger than the one of `V₀`
  on `C₀`, then `G B` is small.
* `MeasureTheory.real_count_tilted_le_card_mul_exp_neg`: if `U ≤ U a₀ - g` on `B`, then `G B` is at
  most `exp (-g)` times the number of points.
-/

public section

namespace MeasureTheory

/-- **Comparison of restricted partition sums.** Let `U, V₀, V₁ : α → ℝ` be functions on a finite
set, let `B ⊆ C₁` and `C₀` be sets, and let `x` be a real number. If `U ≤ x + V₁` on `B`,
`3 x + V₀ ≤ U` on `C₀` and `∑_{C₁} exp V₁ ≤ exp x ∑_{C₀} exp V₀`, then the measure proportional to
`exp U` gives to `B` at most the mass `exp (-x)`. -/
theorem real_count_tilted_le_exp_neg_of_sum_le {α : Type*} [Finite α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (U V₀ V₁ : α → ℝ) {B C₀ C₁ : Finset α}
    {x : ℝ} (hBC : B ⊆ C₁) (hB : ∀ a ∈ B, U a ≤ x + V₁ a) (hC : ∀ a ∈ C₀, 3 * x + V₀ a ≤ U a)
    (hS : ∑ a ∈ C₁, Real.exp (V₁ a) ≤ Real.exp x * ∑ a ∈ C₀, Real.exp (V₀ a)) :
    (Measure.count.tilted U).real (B : Set α) ≤ Real.exp (-x) := by
  cases nonempty_fintype α
  rw [real_count_tilted_finset, div_le_iff₀
    (Finset.sum_pos (fun a _ => Real.exp_pos _) Finset.univ_nonempty)]
  have h1 : ∑ a ∈ B, Real.exp (U a) ≤ Real.exp x * ∑ a ∈ C₁, Real.exp (V₁ a) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun a ha => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hBC fun _ _ _ => by positivity)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (hB a ha)
  have h2 : Real.exp (3 * x) * ∑ a ∈ C₀, Real.exp (V₀ a) ≤ ∑ a, Real.exp (U a) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun a ha => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (hC a ha)
  calc _ ≤ Real.exp x * (Real.exp x * ∑ a ∈ C₀, Real.exp (V₀ a)) :=
        h1.trans (mul_le_mul_of_nonneg_left hS (Real.exp_pos _).le)
    _ = Real.exp (-x) * (Real.exp (3 * x) * ∑ a ∈ C₀, Real.exp (V₀ a)) := by
        rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
        ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le

/-- **A set of low energy has small Gibbs mass.** If `U ≤ U a₀ - g` on the set `B`, then the measure
proportional to `exp U` gives to `B` at most the mass `card α * exp (-g)`. -/
theorem real_count_tilted_le_card_mul_exp_neg {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (U : α → ℝ) {B : Set α} {a₀ : α} {g : ℝ}
    (hB : ∀ a ∈ B, U a ≤ U a₀ - g) :
    (Measure.count.tilted U).real B ≤ Fintype.card α * Real.exp (-g) := by
  have h (a : α) (ha : a ∈ B.toFinite.toFinset) :
      Real.exp (U a) ≤ Real.exp (U a₀) * Real.exp (-g) := by
    rw [← Real.exp_add, ← sub_eq_add_neg]
    exact Real.exp_le_exp.2 (hB a (by simpa using ha))
  rw [← B.toFinite.coe_toFinset, real_count_tilted_finset, div_le_iff₀
    (Finset.sum_pos (fun a _ => Real.exp_pos _) ⟨a₀, Finset.mem_univ a₀⟩)]
  calc ∑ a ∈ B.toFinite.toFinset, Real.exp (U a)
      ≤ Fintype.card α * (Real.exp (U a₀) * Real.exp (-g)) := by
        refine (Finset.sum_le_card_nsmul _ _ _ h).trans ?_
        rw [nsmul_eq_mul]
        gcongr
        exact Finset.card_le_univ _
    _ = Fintype.card α * Real.exp (-g) * Real.exp (U a₀) := by ring
    _ ≤ Fintype.card α * Real.exp (-g) * ∑ a, Real.exp (U a) := by
        gcongr
        exact Finset.single_le_sum (f := fun a => Real.exp (U a)) (fun _ _ => (Real.exp_pos _).le)
          (Finset.mem_univ a₀)

end MeasureTheory
