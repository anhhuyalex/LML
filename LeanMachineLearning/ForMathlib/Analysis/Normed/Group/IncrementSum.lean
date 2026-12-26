/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Comparing two sequences through their increments

Two sequences with the same first value whose increments are close to the same quantities stay
close: the errors of the steps add up. This is how a discrete quantity (such as the free energy
of a system with `m` constraints) is compared with a function at the points of a grid.
-/

public section

/-- **Summing the errors of the steps.** Let `p` and `F` have the same first value, and let the
`m`-th increments of `p` and `F` be within `a` and `b` of the same `I m`. Then `p M` and `F M`
differ by at most `M * (a + b)`. -/
theorem norm_sub_le_mul_of_norm_increment_sub_le {E : Type*} [SeminormedAddCommGroup E]
    {p F I : ℕ → E} {a b : ℝ} {M : ℕ} (h0 : p 0 = F 0)
    (hp : ∀ m < M, ‖p (m + 1) - p m - I m‖ ≤ a) (hF : ∀ m < M, ‖F (m + 1) - F m - I m‖ ≤ b) :
    ‖p M - F M‖ ≤ M * (a + b) := by
  have h := dist_le_range_sum_of_dist_le (f := fun m => p m - F m) (d := fun _ => a + b) M
    fun {m} hm => by
      rw [dist_comm, dist_eq_norm, show p (m + 1) - F (m + 1) - (p m - F m) =
        (p (m + 1) - p m - I m) - (F (m + 1) - F m - I m) by abel]
      exact (norm_sub_le _ _).trans (add_le_add (hp m hm) (hF m hm))
  simpa [h0, dist_comm, dist_eq_norm, mul_add] using h
