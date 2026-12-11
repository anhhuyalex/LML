/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.OffDiag
public import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Triple sums with `b, c ≠ a`

* `Finset.abs_sum_sum_erase_sum_erase_sub_le`: if the terms with three distinct indices are all
  within `B` of `x`, the triple sum is within `#s (#s - 1) (#s - 2) B` of the sum of the terms with
  `b = c`, plus `#s (#s - 1) (#s - 2) x`. This is the approximate version of
  `Finset.sum_sum_erase_sum_erase_eq_of_eq_of_distinct`.
* `MeasureTheory.integral_sum_sum_erase_sum_erase`: the integral of such a triple sum of
  integrable functions is the triple sum of the integrals.
-/

@[expose] public section

open Finset MeasureTheory

/-- **Approximately constant terms of a triple sum.** In `∑_a ∑_{b ≠ a} ∑_{c ≠ a} f a b c`, if the
terms with `a, b, c` pairwise distinct are all within `B` of `x`, the sum differs from the terms
with `b = c` plus `#s (#s - 1) (#s - 2)` copies of `x` by at most `#s (#s - 1) (#s - 2) B`. -/
theorem Finset.abs_sum_sum_erase_sum_erase_sub_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ι → ι → ℝ) (x B : ℝ)
    (h : ∀ a ∈ s, ∀ b ∈ s.erase a, ∀ c ∈ (s.erase a).erase b, |f a b c - x| ≤ B) :
    |∑ a ∈ s, ∑ b ∈ s.erase a, ∑ c ∈ s.erase a, f a b c -
        ∑ a ∈ s, ∑ b ∈ s.erase a, f a b b -
        ((s.card * (s.card - 1) * (s.card - 2) : ℕ) : ℝ) * x| ≤
      ((s.card * (s.card - 1) * (s.card - 2) : ℕ) : ℝ) * B := by
  have hcard : ∀ a ∈ s, ∀ b ∈ s.erase a, ((s.erase a).erase b).card = s.card - 2 :=
    fun a ha b hb => by
      rw [card_erase_of_mem hb, card_erase_of_mem ha]; omega
  have hcount (y : ℝ) : ∑ a ∈ s, ∑ b ∈ s.erase a, ∑ c ∈ (s.erase a).erase b, y =
      ((s.card * (s.card - 1) * (s.card - 2) : ℕ) : ℝ) * y := by
    have e1 : ∀ a ∈ s, ∑ b ∈ s.erase a, ∑ c ∈ (s.erase a).erase b, y =
        ((s.card - 1 : ℕ) : ℝ) * (((s.card - 2 : ℕ) : ℝ) * y) := fun a ha => by
      rw [sum_congr rfl fun b hb => by rw [sum_const, hcard a ha b hb, nsmul_eq_mul], sum_const,
        card_erase_of_mem ha, nsmul_eq_mul]
    rw [sum_congr rfl e1, sum_const, nsmul_eq_mul]
    push_cast
    ring
  have hline (a : ι) (b : ι) (hb : b ∈ s.erase a) :
      ∑ c ∈ s.erase a, f a b c = f a b b + ∑ c ∈ (s.erase a).erase b, f a b c := by
    rw [← add_sum_erase _ _ hb]
  have hi : ∑ a ∈ s, ∑ b ∈ s.erase a, ∑ c ∈ s.erase a, f a b c =
      ∑ a ∈ s, ∑ b ∈ s.erase a, f a b b +
        ∑ a ∈ s, ∑ b ∈ s.erase a, ∑ c ∈ (s.erase a).erase b, f a b c := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a ha => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun b hb => hline a b hb
  have hii : ∑ a ∈ s, ∑ b ∈ s.erase a, ∑ c ∈ (s.erase a).erase b, (f a b c - x) =
      ∑ a ∈ s, ∑ b ∈ s.erase a, ∑ c ∈ (s.erase a).erase b, f a b c -
        ((s.card * (s.card - 1) * (s.card - 2) : ℕ) : ℝ) * x := by
    rw [← hcount x]
    simp only [sum_sub_distrib]
  have hE : ∑ a ∈ s, ∑ b ∈ s.erase a, ∑ c ∈ s.erase a, f a b c -
        ∑ a ∈ s, ∑ b ∈ s.erase a, f a b b -
        ((s.card * (s.card - 1) * (s.card - 2) : ℕ) : ℝ) * x =
      ∑ a ∈ s, ∑ b ∈ s.erase a, ∑ c ∈ (s.erase a).erase b, (f a b c - x) := by
    rw [hii]; linarith
  rw [hE, ← hcount B]
  refine (abs_sum_le_sum_of_abs_le s (g := fun a => ∑ b ∈ s.erase a,
    ∑ c ∈ (s.erase a).erase b, B) fun a ha => ?_).trans ?_
  · refine (abs_sum_le_sum_of_abs_le (s.erase a) (g := fun b => ∑ c ∈ (s.erase a).erase b, B)
      fun b hb => ?_).trans ?_
    · exact abs_sum_le_sum_of_abs_le _ fun c hc => h a ha b hb c hc
    · exact le_rfl
  · exact le_rfl

/-- The integral of the triple sum `∑_a ∑_{b ≠ a} ∑_{c ≠ a}` of integrable functions, valued in
any real normed space, is the triple sum of the integrals. -/
theorem MeasureTheory.integral_sum_sum_erase_sum_erase {Ω ι E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} [DecidableEq ι] (s : Finset ι)
    (g : ι → ι → ι → Ω → E)
    (hg : ∀ a b c, Integrable (g a b c) μ) :
    ∫ ω, ∑ a ∈ s, ∑ b ∈ s.erase a, ∑ c ∈ s.erase a, g a b c ω ∂μ =
      ∑ a ∈ s, ∑ b ∈ s.erase a, ∑ c ∈ s.erase a, ∫ ω, g a b c ω ∂μ := by
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    integrable_finsetSum _ fun c _ => hg a b c]
  refine sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ => hg a b c]
  refine sum_congr rfl fun b _ => ?_
  rw [integral_finsetSum _ fun c _ => hg a b c]
