/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.MinMax
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Topology.Neighborhoods
public import Mathlib.Tactic.Positivity
public import TauCeti.Algebra.Order.Group.MinMax

/-!
# Clamping an element to an interval

In a linearly ordered additive group the maps `x ↦ max (-a) (min x a)` (projection to `[-a, a]`)
and `x ↦ max (min x c₁) c₂` are used to truncate functions and random variables. This file has the
bound of the first map, the error of this truncation, and the `1`-Lipschitz estimate of the second.
The first map fixes the points of `[-a, a]`. It does not increase the absolute value, by
`TauCeti.abs_max_min_le_abs`.

In a field, truncating `a` at a level `k > 0` costs at most `a² / k` (`abs_min_sub_le_sq_div`).
-/

@[expose] public section

variable {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

/-- The absolute value of the projection onto a symmetric interval is the smaller of
the absolute input and the nonnegative radius. -/
theorem abs_max_neg_min_eq_min_abs {a : α} (ha : 0 ≤ a) (x : α) :
    |max (-a) (min a x)| = min a |x| := by
  rcases le_total |x| a with h | h
  · rw [TauCeti.max_neg_min_eq_self_of_abs_le h, min_eq_right h]
  rw [min_eq_left h]
  rcases le_abs.1 h with hx | hx
  · rw [min_eq_left hx, max_eq_right (neg_le_self ha), abs_of_nonneg ha]
  · have hx' : x ≤ -a := le_neg.mp hx
    rw [min_eq_right (hx'.trans (neg_le_self ha)), max_eq_left hx', abs_neg, abs_of_nonneg ha]

/-- The projection `x ↦ max (-a) (min x a)` has values in `[-a, a]`. -/
theorem abs_max_neg_min_right_le {a : α} (ha : 0 ≤ a) (x : α) : |max (-a) (min x a)| ≤ a :=
  abs_le.2 ⟨le_max_left _ _, max_le (neg_le_self ha) (min_le_right _ _)⟩

/-- The projection `x ↦ max (-a) (min a x)` has values in `[-a, a]`. -/
theorem abs_max_neg_min_left_le {a : α} (ha : 0 ≤ a) (x : α) : |max (-a) (min a x)| ≤ a :=
  (TauCeti.abs_max_min_le a x).trans_eq (abs_of_nonneg ha)

/-- For all large `a` the projection to `[-a, a]` fixes a given point. -/
theorem eventually_max_neg_min_left_eq_self (x : α) :
    ∀ᶠ a in Filter.atTop, max (-a) (min a x) = x :=
  (Filter.eventually_ge_atTop |x|).mono fun _ => TauCeti.max_neg_min_eq_self_of_abs_le

/-- The projections to `[-n, n]` converge to the identity, in any topology. -/
theorem tendsto_max_neg_min_natCast {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] [TopologicalSpace K] (x : K) :
    Filter.Tendsto (fun n : ℕ => max (-(n : K)) (min (n : K) x)) Filter.atTop (nhds x) :=
  tendsto_const_nhds.congr' ((tendsto_natCast_atTop_atTop.eventually
    (eventually_max_neg_min_left_eq_self x)).mono fun _ h => h.symm)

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

/-- The error of the truncation is at most `|x|`. -/
theorem abs_sub_max_neg_min_left_le_abs {a : α} (ha : 0 ≤ a) (x : α) :
    |x - max (-a) (min a x)| ≤ |x| :=
  min_comm a x ▸ abs_sub_max_neg_min_le ha (abs_nonneg x) (le_add_of_nonneg_left ha)

/-- The map `x ↦ max (min x c₁) c₂` is `1`-Lipschitz. -/
theorem abs_max_min_sub_max_min_le (c₁ c₂ x y : α) :
    |max (min x c₁) c₂ - max (min y c₁) c₂| ≤ |x - y| := by
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  simpa using abs_min_sub_min_le_max x c₁ y c₁

/-- The map `x ↦ max (min x c₁) c₂` is monotone and `1`-Lipschitz, so it does not increase the
positive part of a difference. -/
theorem max_max_min_sub_max_min_zero_le (c₁ c₂ x y : α) :
    max (max (min x c₁) c₂ - max (min y c₁) c₂) 0 ≤ max (x - y) 0 := by
  refine max_le ?_ (le_max_right _ _)
  rcases le_total x y with h | h
  · exact (sub_nonpos.2 (max_le_max_right c₂ (min_le_min_right c₁ h))).trans (le_max_right _ _)
  · refine ((le_abs_self _).trans (abs_max_min_sub_max_min_le c₁ c₂ x y)).trans ?_
    exact (abs_of_nonneg (sub_nonneg.2 h)).trans_le (le_max_left _ _)

/-- **The error of truncation at a high level.** Truncating `a` at the level `k > 0` changes it by
at most `a² / k`. -/
theorem abs_min_sub_le_sq_div {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a : K) {k : K} (hk : 0 < k) : |min a k - a| ≤ a ^ 2 / k := by
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (min_le_left _ _)), le_div_iff₀ hk]
  rcases le_total a k with h | h
  · rw [min_eq_left h, sub_self, zero_mul]; positivity
  · rw [min_eq_right h, sq]
    exact mul_le_mul (sub_le_self a hk.le) h hk.le (hk.le.trans h)
