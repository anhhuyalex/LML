/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Nat.Cast.Basic
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Removing `k` elements changes a binomial coefficient by at most `k` shifted coefficients

Removing one element from an `M`-element set removes `C(M - 1, q - 1)` of its `C(M, q)` subsets
of size `q` (those through the element), so removing `k` elements removes at most
`k C(M - 1, q - 1)` of them.  This is the counting fact behind the rates `γ_-` and `E r` of the
cavity method with `k` removed sites (Talagrand (6.71), (6.74), (6.75)).

* `Nat.choose_le_choose_sub_add_mul_choose`: `C(M, q) ≤ C(M - k, q) + k C(M - 1, q - 1)`.
* `Nat.cast_choose_mul_succ_eq`: the adjacent-size identity with subtraction in the target ring.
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

end Nat
