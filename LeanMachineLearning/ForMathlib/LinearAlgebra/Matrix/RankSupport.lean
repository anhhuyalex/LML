/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Rank of a matrix supported on few rows and columns

## Main results

* `Matrix.rank_le_card_add_card_of_forall_eq_zero`: a matrix that vanishes outside the rows in
  `s` and the columns in `t` has rank at most `|s| + |t|`.

## References

Standard linear algebra; no particular source.
-/

public section

namespace Matrix

variable {K m n : Type*} [Field K] [Finite m] [Finite n]

private theorem rank_diagonal_indicator {l : Type*} [Finite l] [DecidableEq l] (u : Finset l) :
    have := Fintype.ofFinite l
    (diagonal fun a => if a ∈ u then (1 : K) else 0).rank = u.card := by
  have := Fintype.ofFinite l
  classical
  rw [rank_diagonal]
  exact (Fintype.card_congr (Equiv.subtypeEquivRight fun a => by simp)).trans (Fintype.card_coe u)

/-- A matrix that vanishes outside the rows in `s` and the columns in `t` has rank at most
`|s| + |t|`. -/
theorem rank_le_card_add_card_of_forall_eq_zero {A : Matrix m n K} (s : Finset m) (t : Finset n)
    (h : ∀ a, a ∉ s → ∀ b, b ∉ t → A a b = 0) : A.rank ≤ s.card + t.card := by
  classical
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  have hsplit : A = diagonal (fun a => if a ∈ s then (1 : K) else 0) * A +
      diagonal (fun a => if a ∈ s then (0 : K) else 1) * A *
        diagonal (fun b => if b ∈ t then (1 : K) else 0) := by
    ext a b
    rw [Matrix.add_apply, mul_diagonal, diagonal_mul, diagonal_mul]
    by_cases ha : a ∈ s
    · simp [ha]
    by_cases hb : b ∈ t
    · simp [ha, hb]
    simp [ha, hb, h a ha b hb]
  rw [hsplit]
  exact (rank_add_le _ _).trans (add_le_add ((rank_mul_le_left _ _).trans_eq
    (rank_diagonal_indicator s))
    ((rank_mul_le_right _ _).trans_eq
    (rank_diagonal_indicator t)))

end Matrix
