/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Data.Nat.Pairing

/-!
# Geometric weights along the pairing of `ℕ × ℕ`

Index the pairs `p : ℕ × ℕ` by `Nat.pair p.1 p.2`, and give `p` the weight `c ^ Nat.pair p.1 p.2`.
The sum of these weights is the geometric series, since `Nat.pair` is a bijection.

* `Nat.one_le_pair`: only `(0, 0)` has index `0`;
* `summable_and_tsum_sq_le_of_abs_le_pow_pair`: amplitudes `|b p| ≤ a 2^{-⟨p⟩}` are summable, with
  `∑ b² ≤ 4 a² / 3`.
-/

@[expose] public section

open Finset

/-- Only the pair `(0, 0)` has pairing index `0`. -/
theorem Nat.one_le_pair {a b : ℕ} (h : 0 < a + b) : 1 ≤ Nat.pair a b := by
  have := Nat.left_le_pair a b
  have := Nat.right_le_pair a b
  omega

/-- Dyadic amplitudes along the pairing of `ℕ × ℕ`: if `|b p| ≤ a 2^{-⟨p⟩}`, with `⟨p⟩` the index
of `p` under `Nat.pair`, then `b` is summable and `∑ b² ≤ 4 a² / 3`. -/
theorem summable_and_tsum_sq_le_of_abs_le_pow_pair {b : ℕ × ℕ → ℝ} {a : ℝ}
    (h : ∀ p, |b p| ≤ a * (1 / 2) ^ Nat.pair p.1 p.2) :
    Summable b ∧ ∑' p, b p ^ 2 ≤ 4 / 3 * a ^ 2 := by
  have hg : ∀ c : ℝ, 0 ≤ c → c < 1 → Summable fun p : ℕ × ℕ => c ^ Nat.pair p.1 p.2 :=
    fun c h0 h1 => (Nat.pairEquiv.summable_iff (f := fun k => c ^ k)).2
      (summable_geometric_of_lt_one h0 h1)
  have hsq : ∀ p, b p ^ 2 ≤ a ^ 2 * (1 / 4) ^ Nat.pair p.1 p.2 := fun p => by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (h p) 2).trans_eq ?_
    rw [mul_pow, ← pow_mul, mul_comm (Nat.pair _ _), pow_mul]
    norm_num
  refine ⟨.of_norm_bounded ((hg (1 / 2) (by norm_num) (by norm_num)).mul_left a) h, ?_⟩
  calc ∑' p, b p ^ 2 ≤ ∑' p : ℕ × ℕ, a ^ 2 * (1 / 4) ^ Nat.pair p.1 p.2 :=
        Summable.tsum_le_tsum hsq (.of_nonneg_of_le (fun _ => sq_nonneg _) hsq
          ((hg _ (by norm_num) (by norm_num)).mul_left _))
          ((hg _ (by norm_num) (by norm_num)).mul_left _)
    _ = 4 / 3 * a ^ 2 := by
      rw [tsum_mul_left, show ∑' p : ℕ × ℕ, (1 / 4 : ℝ) ^ Nat.pair p.1 p.2 =
        ∑' k : ℕ, (1 / 4 : ℝ) ^ k from Nat.pairEquiv.tsum_eq (fun k => (1 / 4 : ℝ) ^ k),
        tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring

/-- An amplitude that is `a 2^{-⟨p⟩}` on the indices `1 ≤ ⟨p⟩ ≤ N` and `0` elsewhere is bounded by
`a 2^{-⟨p⟩}`. -/
theorem abs_le_of_eq_ite_pow_pair {a : ℝ} (ha : 0 ≤ a) {N : ℕ} {b : ℕ × ℕ → ℝ}
    (hb : ∀ p, b p = if Nat.pair p.1 p.2 ∈ Icc 1 N then a * (1 / 2) ^ Nat.pair p.1 p.2 else 0)
    (p : ℕ × ℕ) : |b p| ≤ a * (1 / 2) ^ Nat.pair p.1 p.2 := by
  rw [hb]
  split_ifs
  · exact (abs_of_nonneg (by positivity)).le
  · rw [abs_zero]; positivity
