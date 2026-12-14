/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.Nat.Choose.Basic

/-!
# A binomial coefficient is at least `n` away from the ends

* `Nat.le_choose_of_pos_of_lt`: `n ≤ C(n, k)` for `0 < k < n`.
-/

@[expose] public section

namespace Nat

/-- `n ≤ C(n, k)` for `0 < k < n`: by Pascal's rule, with the cases `k = 1` and `k = n - 1`
(where `C(n, k) = n`) separated. -/
theorem le_choose_of_pos_of_lt : ∀ {n k : ℕ}, 0 < k → k < n → n ≤ n.choose k
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k, hk, hkn => by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.choose_succ_succ]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp; omega
    · by_cases hjn : j + 1 < n
      · have h1 := le_choose_of_pos_of_lt (n := n) (k := j + 1) (by omega) hjn
        have h2 : 1 ≤ n.choose j := Nat.choose_pos (by omega)
        have h3 : n.choose j.succ = n.choose (j + 1) := rfl
        omega
      · have : j + 1 = n := by omega
        subst this
        simp [Nat.choose_self]

end Nat
