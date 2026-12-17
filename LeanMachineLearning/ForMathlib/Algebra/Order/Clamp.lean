/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Order.Group.MinMax
public import Mathlib.Tactic.Positivity

/-!
# Clamping an element to an interval

In a linearly ordered additive group the maps `x ↦ max (-a) (min x a)` (projection to `[-a, a]`)
and `x ↦ max (min x c₁) c₂` are used to truncate functions and random variables. This file has the
bound of the first map, the error of this truncation, and the `1`-Lipschitz estimate of the second.
-/

@[expose] public section

variable {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

/-- The projection `x ↦ max (-a) (min x a)` has values in `[-a, a]`. -/
theorem abs_max_neg_min_right_le {a : α} (ha : 0 ≤ a) (x : α) : |max (-a) (min x a)| ≤ a :=
  abs_le.2 ⟨le_max_left _ _, max_le (neg_le_self ha) (min_le_right _ _)⟩

/-- The projection `x ↦ max (-a) (min a x)` has values in `[-a, a]`. -/
theorem abs_max_neg_min_left_le {a : α} (ha : 0 ≤ a) (x : α) : |max (-a) (min a x)| ≤ a :=
  min_comm a x ▸ abs_max_neg_min_right_le ha x

/-- **The error of the truncation:** if `|x| ≤ a + b` with `a, b ≥ 0`, then `x` and its projection
to `[-a, a]` differ by at most `b`. -/
theorem abs_sub_max_neg_min_le {x a b : α} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : |x| ≤ a + b) :
    |x - max (-a) (min x a)| ≤ b := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases le_total x a with h3 | h3
  · rcases le_total (-a) x with h4 | h4
    · simpa [min_eq_left h3, max_eq_right h4] using hb
    · rw [min_eq_left h3, max_eq_left h4, abs_of_nonpos (sub_nonpos.2 h4), neg_sub]
      rw [neg_add] at h1
      exact sub_le_comm.1 (by simpa [sub_eq_add_neg] using h1)
  · rw [min_eq_right h3, max_eq_right (neg_le_self ha), abs_of_nonneg (sub_nonneg.2 h3)]
    exact sub_le_iff_le_add'.2 h2

/-- The map `x ↦ max (min x c₁) c₂` is `1`-Lipschitz. -/
theorem abs_max_min_sub_max_min_le (c₁ c₂ x y : α) :
    |max (min x c₁) c₂ - max (min y c₁) c₂| ≤ |x - y| := by
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  simpa using abs_min_sub_min_le_max x c₁ y c₁
