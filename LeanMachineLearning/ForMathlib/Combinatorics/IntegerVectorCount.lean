/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Data.Sym.Card
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The number of vectors of natural numbers with a bounded sum

The number of `n : ι → ℕ` with `∑ i, n i ≤ m` is `choose (card ι + m) m`. A generating-function
bound says that for every `0 < z < 1` it is at most `z ^ (-m) (1 - z) ^ (-card ι)`: if `m` is a
small proportion of `card ι`, a small `z` shows that the number grows with a small exponential rate.

## Main results

* `Finset.card_biUnion_range_succ_piAntidiag`: the exact number.
* `Finset.card_biUnion_piAntidiag_mul_pow_le`: the bound.

## References

* The set `(range (m + 1)).biUnion (piAntidiag univ)` of these vectors is the one of
  `Finset.card_biUnion_range_piAntidiag_le` in Tau Ceti, which bounds the number by
  `(m + 1) ^ card ι`.
-/

public section

namespace Finset

/-- **The number of vectors of natural numbers with sum at most `m`** is `choose (card ι + m) m`:
the missing amount `m - ∑ i, n i` is one extra entry of a vector with sum exactly `m`. -/
theorem card_biUnion_range_succ_piAntidiag {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ℕ) :
    #((range (m + 1)).biUnion (piAntidiag (univ : Finset ι)))
      = (Fintype.card ι + m).choose m := by
  have h : #((range (m + 1)).biUnion (piAntidiag (univ : Finset ι)))
      = #(piAntidiag (univ : Finset (Option ι)) m) := by
    have hmem (n : ι → ℕ) : n ∈ (range (m + 1)).biUnion (piAntidiag univ) ↔ ∑ i, n i ≤ m := by
      simp [mem_piAntidiag]
    have hmem' (b : Option ι → ℕ) :
        b ∈ piAntidiag univ m ↔ b none + ∑ i, b (some i) = m := by
      simp [mem_piAntidiag, Fintype.sum_option]
    refine card_nbij' (fun n o => o.elim (m - ∑ i, n i) n) (fun b i => b (some i))
      (fun n hn => ?_) (fun b hb => ?_) (fun n _ => rfl) fun b hb => ?_
    · rw [mem_coe, hmem']
      exact Nat.sub_add_cancel ((hmem n).1 hn)
    · exact (hmem _).2 (le_of_add_le_right ((hmem' b).1 hb).le)
    · funext o
      cases o with
      | none => exact Nat.sub_eq_of_eq_add ((hmem' b).1 hb).symm
      | some i => rfl
  rw [h, ← map_sym_eq_piAntidiag, card_map, sym_univ]
  simp only [card_univ, Sym.card_sym_eq_choose, Fintype.card_option]
  congr 1
  omega

/-- **Counting vectors of natural numbers with a bounded sum.** For `0 ≤ z < 1`, the number of
`n : ι → ℕ` with `∑ i, n i ≤ m` satisfies `card * z ^ m * (1 - z) ^ card ι ≤ 1`. -/
theorem card_biUnion_piAntidiag_mul_pow_le {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ℕ) {z : ℝ}
    (hz : 0 ≤ z) (hz1 : z < 1) :
    (((range (m + 1)).biUnion (piAntidiag (univ : Finset ι))).card : ℝ) * z ^ m *
      (1 - z) ^ Fintype.card ι ≤ 1 := by
  set S := (range (m + 1)).biUnion (piAntidiag (univ : Finset ι)) with hS
  have h1z : 0 < 1 - z := sub_pos.2 hz1
  have hmem {n : ι → ℕ} (hn : n ∈ S) : ∑ i, n i ≤ m := by
    obtain ⟨k, hk, hnk⟩ := mem_biUnion.1 hn
    exact (mem_piAntidiag.1 hnk).1.trans_le (Nat.lt_succ_iff.1 (mem_range.1 hk))
  have h1 : (S.card : ℝ) * z ^ m ≤ ∑ n ∈ S, ∏ i, z ^ n i := by
    rw [← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun n hn => ?_
    rw [prod_pow_eq_pow_sum]
    exact pow_le_pow_of_le_one hz hz1.le (hmem hn)
  have h2 : ∑ n ∈ S, ∏ i, z ^ n i ≤ ∑ n ∈ Fintype.piFinset fun _ : ι => range (m + 1),
      ∏ i, z ^ n i := by
    refine sum_le_sum_of_subset_of_nonneg (fun n hn => Fintype.mem_piFinset.2 fun i => ?_)
      fun n _ _ => prod_nonneg fun i _ => pow_nonneg hz _
    exact mem_range.2 (Nat.lt_succ_iff.2
      ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (hmem hn)))
  rw [← Finset.prod_univ_sum (fun _ : ι => range (m + 1)) fun _ j => z ^ j, prod_const,
    card_univ] at h2
  have h3 : (∑ j ∈ range (m + 1), z ^ j) * (1 - z) ≤ 1 := by
    have := geom_sum_mul_neg z (m + 1)
    rw [this]
    exact sub_le_self _ (pow_nonneg hz _)
  calc (S.card : ℝ) * z ^ m * (1 - z) ^ Fintype.card ι
      ≤ (∑ j ∈ range (m + 1), z ^ j) ^ Fintype.card ι * (1 - z) ^ Fintype.card ι :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (pow_nonneg h1z.le _)
    _ = ((∑ j ∈ range (m + 1), z ^ j) * (1 - z)) ^ Fintype.card ι := (mul_pow _ _ _).symm
    _ ≤ 1 := pow_le_one₀ (mul_nonneg (sum_nonneg fun _ _ => pow_nonneg hz _) h1z.le) h3

end Finset
