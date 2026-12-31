/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
# Supremum of the norms of a family of sums, with one summand left out

Let `a i t` be vectors of a real normed space, for `i` in a finite set and `t` in any set, and let
`Z = ⨆ t, ‖∑ i, a i t‖`. Let `Z' i` be the same supremum without the summand `i`. Then the sum of
the differences `Z - Z' i` is at most `Z`, and each difference is at most every bound for the norms
of the vectors `a i t`. These are the two estimates for self-bounding functions.

## Main results

* `sum_iSup_norm_sum_sub_erase_le`: the sum of the differences is at most the supremum.
* `iSup_norm_sum_sub_erase_le`: the bound for one difference.
-/

public section

open Set

variable {ι T E : Type*} [NormedAddCommGroup E] {a : ι → T → E}

/-- If each summand is bounded in the parameter, then the norm of the sum is bounded. -/
theorem bddAbove_range_norm_sum (hb : ∀ i, BddAbove (range fun t => ‖a i t‖)) (s : Finset ι) :
    BddAbove (range fun t => ‖∑ i ∈ s, a i t‖) := by
  choose B hB using hb
  exact ⟨∑ i ∈ s, B i, forall_mem_range.2 fun t => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ => hB i (mem_range_self t))⟩

variable [Fintype ι] [DecidableEq ι]

/-- **Self-bounding property of a supremum of norms of sums.** The sum over `i` of the decreases of
`⨆ t, ‖∑ j, a j t‖` when the summand `i` is left out is at most this supremum. -/
theorem sum_iSup_norm_sum_sub_erase_le [NormedSpace ℝ E]
    (hb : ∀ i, BddAbove (range fun t => ‖a i t‖)) :
    ∑ i, ((⨆ t, ‖∑ j, a j t‖) - ⨆ t, ‖∑ j ∈ Finset.univ.erase i, a j t‖) ≤ ⨆ t, ‖∑ j, a j t‖ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have hc : 0 ≤ (Fintype.card ι : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast Fintype.card_pos)
  have h : ((Fintype.card ι : ℝ) - 1) * ⨆ t, ‖∑ j, a j t‖ ≤
      ∑ i, ⨆ t, ‖∑ j ∈ Finset.univ.erase i, a j t‖ := by
    rw [Real.mul_iSup_of_nonneg hc]
    refine Real.iSup_le (fun t => ?_) (Finset.sum_nonneg fun i _ =>
      Real.iSup_nonneg fun t => norm_nonneg _)
    refine le_trans ?_ (Finset.sum_le_sum fun i _ => le_ciSup (bddAbove_range_norm_sum hb _) t)
    refine le_of_eq_of_le ?_ (norm_sum_le _ _)
    have e : ∑ i, ∑ j ∈ Finset.univ.erase i, a j t = ((Fintype.card ι : ℝ) - 1) • ∑ j, a j t := by
      simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, sub_smul, one_smul, Nat.cast_smul_eq_nsmul]
    rw [e, norm_smul, Real.norm_of_nonneg hc]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith

/-- If the summand `i` is left out, then `⨆ t, ‖∑ j, a j t‖` decreases by at most every bound for
the norms of the vectors `a i t`. -/
theorem iSup_norm_sum_sub_erase_le (hb : ∀ i, BddAbove (range fun t => ‖a i t‖)) {i : ι} {w : ℝ}
    (hw0 : 0 ≤ w) (hw : ∀ t, ‖a i t‖ ≤ w) :
    (⨆ t, ‖∑ j, a j t‖) - ⨆ t, ‖∑ j ∈ Finset.univ.erase i, a j t‖ ≤ w := by
  rw [sub_le_iff_le_add']
  refine Real.iSup_le (fun t => ?_) (add_nonneg (Real.iSup_nonneg fun t => norm_nonneg _) hw0)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  exact (norm_add_le _ _).trans
    (add_le_add (le_ciSup (bddAbove_range_norm_sum hb _) t) (hw t))
