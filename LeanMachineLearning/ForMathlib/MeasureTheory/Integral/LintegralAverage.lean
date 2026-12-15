/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Averages of functions with values in `[0, ∞]`

* `MeasureTheory.exists_and_le_lintegral_add`: the first moment method for a function that need not
  be measurable. Mathlib has `MeasureTheory.exists_notMem_null_le_lintegral` for measurable ones.
* `MeasureTheory.lintegral_inv_card_mul_sum_le`: the mean of a finite average is at most a common
  bound of the means.
* `MeasureTheory.lintegral_const_mul_lintegral_eq_prod`: an iterated integral with a constant factor
  as an integral over a product measure.
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A function is at most its lower integral plus `ε` at some point of every set of full measure. -/
theorem exists_and_le_lintegral_add [IsProbabilityMeasure P] {p : Ω → Prop} (hp : ∀ᵐ ω ∂P, p ω)
    (f : Ω → ℝ≥0∞) {ε : ℝ≥0∞} (hε : ε ≠ 0) : ∃ ω, p ω ∧ f ω ≤ ∫⁻ ω, f ω ∂P + ε := by
  rcases eq_or_ne (∫⁻ ω, f ω ∂P) ⊤ with h | h
  · exact hp.exists.imp fun ω hω => ⟨hω, by simp [h]⟩
  by_contra! hlt
  have h1 := lintegral_mono_ae (hp.mono fun ω hω => (hlt ω hω).le)
  rw [lintegral_const, measure_univ, mul_one] at h1
  exact (ENNReal.lt_add_right h hε).not_ge h1

/-- The mean of an average of nonnegative functions is at most a common bound of their means. -/
theorem lintegral_inv_card_mul_sum_le {ι : Type*} [Fintype ι] [Nonempty ι] {F : ι → Ω → ℝ≥0∞}
    (hF : ∀ k, AEMeasurable (F k) P) {δ : ℝ≥0∞} (hδ : ∀ k, ∫⁻ a, F k a ∂P ≤ δ) :
    ∫⁻ a, (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ k, F k a ∂P ≤ δ := by
  have hn : (Fintype.card ι : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hn), lintegral_finsetSum' _ fun k _ => hF k]
  refine (mul_le_mul_right (Finset.sum_le_sum fun k _ => hδ k) _).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel hn (ENNReal.natCast_ne_top _), one_mul]

/-- The mean over `a` of `C ∫⁻ D(a, b) dQ(b)` is `C` times the mean of `D` over the product
measure. -/
theorem lintegral_const_mul_lintegral_eq_prod {Λ : Type*} [MeasurableSpace Λ] {Q : Measure Λ}
    [SFinite Q] {D : Ω × Λ → ℝ≥0∞} (hD : AEMeasurable D (P.prod Q)) (C : ℝ≥0∞) :
    ∫⁻ a, C * ∫⁻ b, D (a, b) ∂Q ∂P = C * ∫⁻ p, D p ∂(P.prod Q) := by
  rw [lintegral_const_mul'' _ hD.lintegral_prod_right', lintegral_prod _ hD]

end MeasureTheory
