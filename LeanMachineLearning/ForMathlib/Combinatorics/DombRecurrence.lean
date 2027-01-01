/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The recurrence of `∑ k, n.choose k ^ 2 * k.centralBinom`

The numbers `b n = ∑ k ≤ n, (n choose k)² (2k choose k)` (`1, 3, 15, 93, 639, …`, OEIS A002893)
satisfy `(n + 2)² b (n + 2) + 9 (n + 1)² b n = (10 n² + 30 n + 23) b (n + 1)`. The product
`(2n choose n) b n` counts the closed walks of length `2n` on the cubic lattice, and the
recurrence is the Picard–Fuchs equation of that walk series.

## References

* D. Zagier, *Integral solutions of Apéry-like recurrence equations*, 2009, case **C**.
* M. J. Bertin, *Mahler's measure of a family of K3 surfaces*, and Li, Li, Qi and Sun,
  arXiv:2612.02396, Appendix D.1, where this walk series is parametrized by eta quotients.

The telescoping certificate `(3k - 4n - 8) k (n + 1 choose k - 1)² (2k choose k)` was derived for
this file.
-/

public section

open Finset

namespace Nat

/-- The term of the sum. -/
local notation "F[" n ", " k "]" => ((Nat.choose n k : ℚ) ^ 2 * (Nat.centralBinom k : ℚ))

/-- The certificate of the telescoping. -/
local notation "G[" n ", " k "]" =>
  ((3 * ((k : ℕ) : ℚ) - 4 * (n : ℚ) - 8) * (Nat.choose (n + 2) k : ℚ) ^ 2 * (Nat.centralBinom k :
  ℚ) *
    ((k : ℕ) : ℚ) ^ 2 * ((k : ℕ) : ℚ) / ((n : ℚ) + 2) ^ 2)

private lemma cast_choose_mul (m k : ℕ) :
    (m.choose k : ℚ) * (m + 1) = ((m + 1).choose k : ℚ) * (m + 1 - k) := by
  rcases le_or_gt k (m + 1) with h | h
  · have := congrArg (fun x : ℕ ↦ (x : ℚ)) (Nat.choose_mul_succ_eq m k)
    simpa [Nat.cast_sub h] using this
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by lia)]
    simp

private lemma cast_choose_succ_mul (m k : ℕ) :
    (m.choose (k + 1) : ℚ) * (k + 1) = (m.choose k : ℚ) * (m - k) := by
  rcases le_or_gt k m with h | h
  · have := congrArg (fun x : ℕ ↦ (x : ℚ)) (Nat.choose_succ_right_eq m k)
    simpa [Nat.cast_sub h] using this
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by lia)]
    simp

/-- The termwise identity of the telescoping. -/
private lemma domb_term (n k : ℕ) :
    ((n : ℚ) + 2) ^ 2 * F[n + 2, k] - (10 * (n : ℚ) ^ 2 + 30 * n + 23) * F[n + 1, k] +
      9 * ((n : ℚ) + 1) ^ 2 * F[n, k] = G[n, k + 1] - G[n, k] := by
  have h0 : ((n : ℚ) + 2) ≠ 0 := by positivity
  have h1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have hb : ((n + 1).choose k : ℚ) =
      ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) / ((n : ℚ) + 2) := by
    rw [eq_div_iff h0]
    have h := cast_choose_mul (n + 1) k
    push_cast at h
    linear_combination h
  have hc : (n.choose k : ℚ) = ((n + 1).choose k : ℚ) * ((n : ℚ) + 1 - k) / ((n : ℚ) + 1) := by
    rw [eq_div_iff h1]
    exact cast_choose_mul n k
  have ha : ((n + 2).choose (k + 1) : ℚ) =
      ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) / ((k : ℚ) + 1) := by
    rw [eq_div_iff (by positivity)]
    have h := cast_choose_succ_mul (n + 2) k
    push_cast at h
    exact h
  have hz : ((k + 1).centralBinom : ℚ) = 2 * (2 * k + 1) * k.centralBinom / ((k : ℚ) + 1) := by
    rw [eq_div_iff (by positivity), mul_comm]
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  rw [hc, hb, ha, hz]
  have h2 : ((k : ℚ) + 1) ≠ 0 := by positivity
  rw [Nat.cast_add_one k]
  field_simp
  ring

/-- **The recurrence of the cubic lattice walk numbers**
`b n = ∑ k, (n.choose k)² (2k choose k)`. -/
theorem sum_choose_sq_mul_centralBinom_recurrence (n : ℕ) :
    (n + 2) ^ 2 * ∑ k ∈ range (n + 3), (n + 2).choose k ^ 2 * k.centralBinom +
        9 * (n + 1) ^ 2 * ∑ k ∈ range (n + 1), n.choose k ^ 2 * k.centralBinom =
      (10 * n ^ 2 + 30 * n + 23) *
        ∑ k ∈ range (n + 2), (n + 1).choose k ^ 2 * k.centralBinom := by
  have hext (m : ℕ) (hm : m ≤ n + 2) :
      ∑ k ∈ range (n + 3), F[m, k] = ∑ k ∈ range (m + 1), F[m, k] := by
    refine (sum_subset (range_mono (by lia)) fun k _ hk ↦ ?_).symm
    rw [Nat.choose_eq_zero_of_lt (by simpa using hk)]
    simp
  have htel := sum_range_sub (fun k ↦ G[n, k]) (n + 3)
  rw [← sum_congr rfl fun k _ ↦ domb_term n k, Nat.choose_eq_zero_of_lt (n + 2).lt_succ_self,
    sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    hext n (by lia),
    hext (n + 1) (by lia)] at htel
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_pow two_ne_zero, zero_div, sub_zero] at htel
  have h : (((n + 2) ^ 2 * ∑ k ∈ range (n + 3), (n + 2).choose k ^ 2 * k.centralBinom +
        9 * (n + 1) ^ 2 * ∑ k ∈ range (n + 1), n.choose k ^ 2 * k.centralBinom : ℕ) : ℚ) =
      (((10 * n ^ 2 + 30 * n + 23) *
        ∑ k ∈ range (n + 2), (n + 1).choose k ^ 2 * k.centralBinom : ℕ) : ℚ) := by
    push_cast
    linear_combination htel
  exact_mod_cast h

/-- **The Picard–Fuchs recurrence of the cubic lattice**: the recurrence of
`W n = (2n choose n) b n`, the number of closed walks of length `2n`. -/
theorem centralBinom_mul_sum_choose_sq_recurrence {W : ℕ → ℕ}
    (hW : ∀ n, W n = n.centralBinom * ∑ k ∈ range (n + 1), n.choose k ^ 2 * k.centralBinom)
    (n : ℕ) :
    (n + 2) ^ 3 * W (n + 2) + 36 * (n + 1) * (2 * n + 1) * (2 * n + 3) * W n =
      2 * (2 * n + 3) * (10 * n ^ 2 + 30 * n + 23) * W (n + 1) := by
  have h1 := Nat.succ_mul_centralBinom_succ n
  have h2 : (n + 2) * (n + 2).centralBinom = 2 * (2 * n + 3) * (n + 1).centralBinom :=
    Nat.succ_mul_centralBinom_succ (n + 1)
  have hb := sum_choose_sq_mul_centralBinom_recurrence n
  simp only [hW, show n + 2 + 1 = n + 3 from rfl, show n + 1 + 1 = n + 2 from rfl]
  set A := ∑ k ∈ range (n + 3), (n + 2).choose k ^ 2 * k.centralBinom
  set B := ∑ k ∈ range (n + 2), (n + 1).choose k ^ 2 * k.centralBinom
  set C := ∑ k ∈ range (n + 1), n.choose k ^ 2 * k.centralBinom
  calc (n + 2) ^ 3 * ((n + 2).centralBinom * A) +
        36 * (n + 1) * (2 * n + 1) * (2 * n + 3) * (n.centralBinom * C)
      = (n + 2) ^ 2 * ((n + 2) * (n + 2).centralBinom) * A +
          18 * (n + 1) * (2 * n + 3) * (2 * (2 * n + 1) * n.centralBinom) * C := by ring
    _ = 2 * (2 * n + 3) * (n + 1).centralBinom * ((n + 2) ^ 2 * A + 9 * (n + 1) ^ 2 * C) := by
        rw [h2, ← h1]
        ring
    _ = 2 * (2 * n + 3) * (10 * n ^ 2 + 30 * n + 23) * ((n + 1).centralBinom * B) := by
        rw [hb]
        ring

/-- A sequence with the first two values and the recurrence of the cubic lattice walk numbers
consists of the walk numbers. -/
theorem eq_of_cubicWalk_recurrence {R : Type*} [Field R] [CharZero R] {c : ℕ → R} (h0 : c 0 = 1)
    (h1 : c 1 = 6)
    (h : ∀ n : ℕ, (n + 2 : R) ^ 3 * c (n + 2) + 36 * (n + 1) * (2 * n + 1) * (2 * n + 3) * c n =
      2 * (2 * n + 3) * (10 * n ^ 2 + 30 * n + 23) * c (n + 1)) (n : ℕ) :
    c n = (n.centralBinom * ∑ k ∈ range (n + 1), n.choose k ^ 2 * k.centralBinom : ℕ) := by
  set W : ℕ → ℕ := fun n ↦
    n.centralBinom * ∑ k ∈ range (n + 1), n.choose k ^ 2 * k.centralBinom with hW
  change c n = (W n : R)
  induction n using Nat.twoStepInduction with
  | zero => simp [hW, h0]
  | one => simp [hW, h1, sum_range_succ, Nat.centralBinom_eq_two_mul_choose]
  | more n ih0 ih1 =>
    have hrec := congrArg (fun x : ℕ ↦ (x : R))
      (centralBinom_mul_sum_choose_sq_recurrence (W := W) (fun _ ↦ rfl) n)
    push_cast at hrec
    have h' := h n
    rw [ih0, ih1, ← hrec] at h'
    have hne : (n + 2 : R) ^ 3 ≠ 0 := pow_ne_zero _ (mod_cast (n + 1).succ_ne_zero)
    exact mul_left_cancel₀ hne (add_right_cancel h')

end Nat
