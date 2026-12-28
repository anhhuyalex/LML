/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# The smallest mass in a disjoint family

Of finitely many disjoint sets one has at most the average share of the total mass.

## Main results

* `MeasureTheory.exists_measure_le_measure_univ_div_card`: among finitely many almost disjoint sets
  `t i` there is one with `μ (t i) ≤ μ univ / card ι`.
-/

open MeasureTheory Set

public section

namespace MeasureTheory

/-- **Pigeonhole for masses**: among finitely many almost disjoint null measurable sets there is one
whose mass is at most the total mass divided by the number of the sets. -/
theorem exists_measure_le_measure_univ_div_card {α ι : Type*} {mα : MeasurableSpace α}
    [Fintype ι] [Nonempty ι] {μ : Measure α} {t : ι → Set α}
    (ht : ∀ i, NullMeasurableSet (t i) μ)
    (hd : Pairwise (Function.onFun (AEDisjoint μ) t)) :
    ∃ i, μ (t i) ≤ μ univ / Fintype.card ι := by
  have hsum : ∑ i, μ (t i) ≤ ∑ _i : ι, μ univ / Fintype.card ι := by
    refine (sum_measure_le_measure_univ (fun i _ => ht i) fun i _ j _ hij => hd hij).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact (ENNReal.mul_div_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)).symm
  obtain ⟨i, -, hi⟩ := ENNReal.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨i, hi⟩

end MeasureTheory

end
