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
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Removing `k` elements changes a binomial coefficient by at most `k` shifted coefficients

Removing one element from an `M`-element set removes `C(M - 1, q - 1)` of its `C(M, q)` subsets
of size `q` (those through the element), so removing `k` elements removes at most
`k C(M - 1, q - 1)` of them.  This is the counting fact behind the rates `γ_-` and `E r` of the
cavity method with `k` removed sites (Talagrand (6.71), (6.74), (6.75)).

* `Nat.choose_le_choose_sub_add_mul_choose`: `C(M, q) ≤ C(M - k, q) + k C(M - 1, q - 1)`.
* `Nat.cast_choose_mul_succ_eq`: the adjacent-size identity with subtraction in the target ring.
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

/-- **(6.71), (6.75).** Removing `k` of `N ≥ 2` sites lowers the rate `γ = lam C(N - 1, p - 1)` by
at most `k p γ / N`: `N (γ - γ_-) ≤ k p γ`, where `γ_- = lam C(N - k - 1, p - 1)`. -/
theorem mul_sub_le_mul_mul_of_choose {N p k : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (hp : 1 ≤ p)
    (hN : 2 ≤ N) :
    (N : ℝ) * (lam * (N - 1).choose (p - 1) - lam * (N - k - 1).choose (p - 1)) ≤
      k * p * (lam * (N - 1).choose (p - 1)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hmono : (N - k - 1).choose (p - 1) ≤ (N - 1).choose (p - 1) :=
    Nat.choose_le_choose _ (by omega)
  have hmono' : ((N - k - 1).choose (p - 1) : ℝ) ≤ (N - 1).choose (p - 1) := by
    exact_mod_cast hmono
  have hc0 : (0 : ℝ) ≤ ((N - k - 1).choose (p - 1) : ℝ) := Nat.cast_nonneg _
  have hcc : 0 ≤ ((N - 1).choose (p - 1) : ℝ) := Nat.cast_nonneg _
  suffices h : (N : ℝ) * (((N - 1).choose (p - 1) : ℝ) - ((N - k - 1).choose (p - 1) : ℝ)) ≤
      k * p * ((N - 1).choose (p - 1) : ℝ) by
    nlinarith [mul_le_mul_of_nonneg_left h hlam]
  by_cases hp1 : p = 1
  · subst hp1
    simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, sub_self, mul_zero]
    positivity
  have h1 := Nat.choose_le_choose_sub_add_mul_choose (N - 1) (p - 1) k
  have hsub : N - 1 - k = N - k - 1 := by omega
  rw [hsub] at h1
  have h1' : ((N - 1).choose (p - 1) : ℝ) ≤ ((N - k - 1).choose (p - 1) : ℝ) +
      k * ((N - 1 - 1).choose (p - 1 - 1) : ℝ) := by exact_mod_cast h1
  have hid := Nat.add_one_mul_choose_eq (N - 1 - 1) (p - 1 - 1)
  have e1 : N - 1 - 1 + 1 = N - 1 := by omega
  have e2 : p - 1 - 1 + 1 = p - 1 := by omega
  rw [e1, e2] at hid
  have hid' : ((N - 1 : ℕ) : ℝ) * ((N - 1 - 1).choose (p - 1 - 1) : ℝ) =
      ((N - 1).choose (p - 1) : ℝ) * ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hid
  have hN1 : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hp1' : ((p - 1 : ℕ) : ℝ) = p - 1 := by rw [Nat.cast_sub hp]; simp
  rw [hN1, hp1'] at hid'
  have hN1' : (0 : ℝ) ≤ N - 1 := by rw [← hN1]; exact Nat.cast_nonneg _
  have key : ((N : ℝ) - 1) * (((N - 1).choose (p - 1) : ℝ) - ((N - k - 1).choose (p - 1) : ℝ)) ≤
      k * (p - 1) * ((N - 1).choose (p - 1) : ℝ) := by
    have := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 h1') hN1'
    nlinarith
  nlinarith

/-- **(6.74), (6.76).** The mean number `E r = lam (C(N, p) - C(N - k, p))` of terms that meet the
`k` removed sites is at most `k γ`, where `γ = lam C(N - 1, p - 1)`. -/
theorem mul_choose_sub_choose_le {N p k : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) :
    lam * ((N.choose p : ℝ) - ((N - k).choose p : ℝ)) ≤ k * (lam * (N - 1).choose (p - 1)) := by
  have h : (N.choose p : ℝ) ≤ ((N - k).choose p : ℝ) + k * ((N - 1).choose (p - 1) : ℝ) := by
    exact_mod_cast Nat.choose_le_choose_sub_add_mul_choose N p k
  nlinarith [mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 h) hlam]

end Nat
