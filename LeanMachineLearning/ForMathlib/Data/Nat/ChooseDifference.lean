/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Nat.Cast.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Removing `k` elements changes a binomial coefficient by at most `k` shifted coefficients

Removing one element from an `M`-element set removes `C(M - 1, q - 1)` of its `C(M, q)` subsets
of size `q` (those through the element), so removing `k` elements removes at most
`k C(M - 1, q - 1)` of them.  This is the counting fact behind the rates `γ_-` and `E r` of the
cavity method with `k` removed sites (Talagrand (6.71), (6.74), (6.75)).

* `Nat.choose_le_choose_sub_add_mul_choose`: `C(M, q) ≤ C(M - k, q) + k C(M - 1, q - 1)`.
* `Nat.cast_choose_mul_succ_eq`: the adjacent-size identity with subtraction in the target ring.
* `Nat.mul_choose_le_mul_choose_sub_add`: `M C(M, q) ≤ M C(M - k, q) + k q C(M, q)`.
* `Nat.mul_sub_le_mul_mul_of_choose`, `Nat.mul_choose_sub_choose_le`: the two resulting bounds for
  the rates of Talagrand (6.75) and (6.76).
-/

@[expose] public section

namespace Nat

/-- Cast `choose_mul_succ_eq` to a ring when the subtraction does not truncate. -/
theorem cast_choose_mul_succ_eq {R : Type*} [NonAssocRing R] {n k : ℕ} (hk : k ≤ n + 1) :
    (n.choose k : R) * ((n : R) + 1) = ((n + 1).choose k : R) * ((n : R) + 1 - k) := by
  simpa only [Nat.cast_mul, Nat.cast_add_one, Nat.cast_sub hk] using
    congrArg (fun m : ℕ => (m : R)) (choose_mul_succ_eq n k)

/-- **Removing `k` elements.** `C(M, q) ≤ C(M - k, q) + k C(M - 1, q - 1)`: at most
`k C(M - 1, q - 1)` of the `q`-subsets of an `M`-set meet a given `k`-set. -/
theorem choose_le_choose_sub_add_mul_choose (M q k : ℕ) :
    M.choose q ≤ (M - k).choose q + k * (M - 1).choose (q - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases h : k + 1 ≤ M
    · obtain ⟨m, hm⟩ : ∃ m, M - k = m + 1 := ⟨M - k - 1, by omega⟩
      have hm' : M - (k + 1) = m := by omega
      have hpascal : (m + 1).choose q ≤ m.choose q + m.choose (q - 1) := by
        rcases q with _ | q
        · simp
        · rw [Nat.choose_succ_succ, Nat.add_comm]; simp
      have hmono : m.choose (q - 1) ≤ (M - 1).choose (q - 1) :=
        Nat.choose_le_choose _ (by omega)
      rw [hm] at ih
      rw [hm', Nat.succ_mul]
      omega
    · have : M - (k + 1) = M - k := by omega
      rw [this]
      rw [Nat.succ_mul]
      omega

/-- **Removing `k` elements changes `C(M, q)` by at most the fraction `k q / M`.** This is
`M (C(M, q) - C(M - k, q)) ≤ k q C(M, q)`, without subtraction. -/
theorem mul_choose_le_mul_choose_sub_add (M q k : ℕ) :
    M * M.choose q ≤ M * (M - k).choose q + k * q * M.choose q := by
  rcases q with _ | q
  · simp
  rcases M with _ | M
  · simp
  calc (M + 1) * (M + 1).choose (q + 1)
      ≤ (M + 1) * ((M + 1 - k).choose (q + 1) + k * M.choose q) :=
        Nat.mul_le_mul_left _ (choose_le_choose_sub_add_mul_choose (M + 1) (q + 1) k)
    _ = (M + 1) * (M + 1 - k).choose (q + 1) + k * ((M + 1) * M.choose q) := by ring
    _ = _ := by rw [add_one_mul_choose_eq]; ring

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **(6.71), (6.75).** Removing `k` of `N` sites lowers the rate `γ = lam C(N - 1, p - 1)` by at
most `k p γ / N`: `N (γ - γ_-) ≤ k p γ`, where `γ_- = lam C(N - k - 1, p - 1)`. -/
theorem mul_sub_le_mul_mul_of_choose {N p k : ℕ} {lam : R} (hlam : 0 ≤ lam) :
    (N : R) * (lam * (N - 1).choose (p - 1) - lam * (N - k - 1).choose (p - 1)) ≤
      k * p * (lam * (N - 1).choose (p - 1)) := by
  have h : N * (N - 1).choose (p - 1) ≤
      N * (N - k - 1).choose (p - 1) + k * p * (N - 1).choose (p - 1) := by
    rcases k with _ | k
    · simp
    rcases N with _ | M
    · simp
    rcases p with _ | q
    · simp
    have h := mul_choose_le_mul_choose_sub_add M q (k + 1)
    rw [Nat.sub_right_comm (M + 1) (k + 1) 1]
    simp only [Nat.add_sub_cancel]
    linarith [Nat.zero_le ((M - (k + 1)).choose q), Nat.zero_le (k * M.choose q)]
  have h' : (N : R) * (N - 1).choose (p - 1) ≤
      N * (N - k - 1).choose (p - 1) + k * p * (N - 1).choose (p - 1) := by exact_mod_cast h
  linarith [mul_le_mul_of_nonneg_left h' hlam]

/-- **(6.74), (6.76).** The mean number `E r = lam (C(N, p) - C(N - k, p))` of terms that meet the
`k` removed sites is at most `k γ`, where `γ = lam C(N - 1, p - 1)`. -/
theorem mul_choose_sub_choose_le {N p k : ℕ} {lam : R} (hlam : 0 ≤ lam) :
    lam * ((N.choose p : R) - ((N - k).choose p : R)) ≤ k * (lam * (N - 1).choose (p - 1)) := by
  have h : (N.choose p : R) ≤ ((N - k).choose p : R) + k * ((N - 1).choose (p - 1) : R) := by
    exact_mod_cast choose_le_choose_sub_add_mul_choose N p k
  linarith [mul_le_mul_of_nonneg_left h hlam]

end Nat
