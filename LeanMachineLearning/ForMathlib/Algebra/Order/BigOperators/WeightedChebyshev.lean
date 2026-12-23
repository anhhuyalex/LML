/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Monovary
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Chebyshev's sum inequality with weights

Mathlib has Chebyshev's sum inequality for the uniform weights,
`MonovaryOn.sum_mul_sum_le_card_mul_sum`. This file has the inequality for arbitrary nonnegative
weights.

## Main results

* `MonovaryOn.sum_mul_mul_sum_mul_le`: if `f` and `g` vary together on `s` and `w ≥ 0`, then
  `(∑ w f) (∑ w g) ≤ (∑ w) (∑ w f g)`.
-/

@[expose] public section

/-- **Chebyshev's sum inequality with weights:** if `f` and `g` vary together on `s`, then
`(∑ w f) (∑ w g) ≤ (∑ w) (∑ w f g)` for all nonnegative weights `w`. -/
theorem MonovaryOn.sum_mul_mul_sum_mul_le {ι R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {s : Finset ι} {f g w : ι → R} (h : MonovaryOn f g s)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * f i) * ∑ i ∈ s, w i * g i ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * (f i * g i) := by
  have h1 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * ((f j - f i) * (g j - g i)) :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
      mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (h.sub_mul_sub_nonneg hi hj)
  have h2 : ∑ i ∈ s, ∑ j ∈ s, w i * w j * ((f j - f i) * (g j - g i)) =
      2 * ((∑ i ∈ s, w i) * ∑ i ∈ s, w i * (f i * g i) -
        (∑ i ∈ s, w i * f i) * ∑ i ∈ s, w i * g i) := by
    have e (i j : ι) : w i * w j * ((f j - f i) * (g j - g i)) =
        w i * (w j * (f j * g j)) + w i * (f i * g i) * w j - w i * f i * (w j * g j) -
          w i * g i * (w j * f j) := by ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  rw [h2] at h1
  linarith
