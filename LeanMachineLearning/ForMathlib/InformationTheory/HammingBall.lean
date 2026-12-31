/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.InformationTheory.Hamming
public import TauCeti.InformationTheory.Hamming.Ball

/-!
# Bounds for Hamming balls

Tau Ceti computes the number `Nat.hammingBallVolume q n k` of words in a Hamming ball. This file
bounds it by an exponential. It also shows that the Hamming distance to a word `x` can be changed to
any other number `m ≤ n` by changing as few letters as possible.

The bound for the ball is the exponential Markov inequality for the counting measure. The sum
`∑ i, (n choose i) (q - 1) ^ i t ^ i` over all distances is `(1 + (q - 1) t) ^ n`, and for
`0 ≤ t ≤ 1` every word in the ball of radius `k` contributes at least `t ^ k`.

## Main results

* `Nat.hammingBallVolume_mul_pow_le`: the bound for every `t ∈ [0, 1]`.
* `Nat.hammingBallVolume_le_exp`: for a radius `k ≤ t n` the ball has at most
  `exp (n t (q - 1 + log (1 / t)))` words.
* `exists_hammingDist_eq_and_hammingDist_eq`: the change of the distance to a word.

## References

* The number of words in a ball is `TauCeti.card_hammingBall`.
-/

public section

open Finset

namespace Nat

/-- **The volume of a Hamming ball,** by the exponential Markov inequality: for `t ∈ [0, 1]` the
ball of radius `k` in the words of length `n` over `q` letters has at most
`t ^ (-k) (1 + (q - 1) t) ^ n` words. -/
theorem hammingBallVolume_mul_pow_le (q n k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (hammingBallVolume q n k : ℝ) * t ^ k ≤ (1 + ((q - 1 : ℕ) : ℝ) * t) ^ n := by
  have h0 (i : ℕ) : 0 ≤ (n.choose i : ℝ) * (((q - 1 : ℕ) : ℝ) * t) ^ i := by positivity
  rw [hammingBallVolume_def, cast_sum, sum_mul]
  calc _ ≤ ∑ i ∈ range (k + 1), (n.choose i : ℝ) * (((q - 1 : ℕ) : ℝ) * t) ^ i := by
        refine sum_le_sum fun i hi => ?_
        rw [cast_mul, cast_pow, mul_pow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one ht0 ht1 (Nat.lt_succ_iff.1 (mem_range.1 hi))) (by positivity)
    _ ≤ ∑ i ∈ range (max k n + 1), (n.choose i : ℝ) * (((q - 1 : ℕ) : ℝ) * t) ^ i :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i _ _ => h0 i
    _ = ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (((q - 1 : ℕ) : ℝ) * t) ^ i := by
        refine (sum_subset (range_mono (by omega)) fun i _ hi => ?_).symm
        rw [choose_eq_zero_of_lt (by simpa using hi), cast_zero, zero_mul]
    _ = _ := by
        rw [add_comm (1 : ℝ), add_pow]
        exact sum_congr rfl fun i _ => by rw [one_pow, mul_one, mul_comm]

/-- **A Hamming ball of small radius has few words:** if `k ≤ t n` with `0 < t ≤ 1`, then the ball
of radius `k` has at most `exp (n t (q - 1 - log t))` words. -/
theorem hammingBallVolume_le_exp (q : ℕ) {n k : ℕ} {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hk : (k : ℝ) ≤ t * n) : (hammingBallVolume q n k : ℝ) ≤
      Real.exp (n * (t * ((q - 1 : ℕ) - Real.log t))) := by
  have h1 := hammingBallVolume_mul_pow_le q n k ht0.le ht1
  have h2 : (1 + ((q - 1 : ℕ) : ℝ) * t) ^ n ≤ Real.exp (n * (((q - 1 : ℕ) : ℝ) * t)) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by positivity) ((add_comm _ _).trans_le (Real.add_one_le_exp _)) _
  have h3 : t ^ k = Real.exp (k * Real.log t) := by
    rw [Real.exp_natCast_mul, Real.exp_log ht0]
  have h4 := mul_le_mul_of_nonpos_right hk (Real.log_nonpos ht0.le ht1)
  rw [h3, ← le_div_iff₀ (Real.exp_pos _)] at h1
  refine h1.trans (((div_le_div_iff_of_pos_right (Real.exp_pos _)).2 h2).trans ?_)
  rw [← Real.exp_sub]
  exact Real.exp_le_exp.2 (by linarith)

end Nat

/-- **The distance to a word can be changed to any number** `m ≤ n` by changing `|d(x, y) - m|`
letters of `y`. The alphabet needs at least two letters. For `y = x` this is
`TauCeti.exists_hammingDist_eq`. -/
theorem exists_hammingDist_eq_and_hammingDist_eq {ι A : Type*} [Fintype ι]
    [DecidableEq A] [Nontrivial A] (x y : ι → A) {m : ℕ} (hm : m ≤ Fintype.card ι) :
    ∃ z : ι → A, hammingDist x z = m ∧
      hammingDist y z = (hammingDist x y - m) + (m - hammingDist x y) := by
  classical
  rcases le_total m (hammingDist x y) with h | h
  · obtain ⟨s, hs, hcard⟩ := exists_subset_card_eq h
    refine ⟨fun i => if i ∈ s then y i else x i, ?_, ?_⟩
    · rw [← hcard]
      refine congrArg card (ext fun i => ?_)
      by_cases hi : i ∈ s
      · simpa [hi] using hs hi
      · simp [hi]
    · rw [Nat.sub_eq_zero_of_le h, add_zero, ← hcard]
      refine (congrArg card (ext fun i => ?_)).trans (card_sdiff_of_subset hs)
      by_cases hi : i ∈ s <;> simp [hi, eq_comm]
  · obtain ⟨s, hs, hsm⟩ := exists_superset_card_eq h hm
    choose a ha using fun i => exists_ne (x i)
    refine ⟨fun i => if x i ≠ y i then y i else if i ∈ s then a i else x i, ?_, ?_⟩
    · rw [← hsm]
      refine congrArg card (ext fun i => ?_)
      by_cases hi : x i = y i
      · by_cases his : i ∈ s <;> simp [hi, his]
        simpa [hi] using (ha i).symm
      · simpa [hi] using hs (by simpa using hi)
    · rw [Nat.sub_eq_zero_of_le h, zero_add, ← hsm]
      refine (congrArg card (ext fun i => ?_)).trans (card_sdiff_of_subset hs)
      by_cases hi : x i = y i
      · by_cases his : i ∈ s <;> simp [hi, his]
        simpa [hi] using (ha i).symm
      · simp [hi]
