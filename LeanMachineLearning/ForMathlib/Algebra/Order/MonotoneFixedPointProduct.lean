/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.WLOG

/-!
# Two coupled fixed-point equations with a prescribed product

The equations `a = f b` and `b = g a` can have many nonnegative solutions. If `f` is monotone, then
two solutions with the same product `a * b` are equal. In statistical models the product is the
derivative of a free entropy, so the solution that is selected by the free entropy is unique where
the free entropy is differentiable.

## Main results

* `eq_of_mul_eq_mul_of_monotoneOn`
-/

public section

open Set

/-- **Solutions of two coupled fixed-point equations are determined by their product.** Let `(a, b)`
and `(a', b')` be nonnegative solutions of `a = f b` and `b = g a`, with `f` monotone on `[0, ∞)`.
If `a * b = a' * b'`, then the solutions are equal. Nothing is assumed about `g`. -/
theorem eq_of_mul_eq_mul_of_monotoneOn {R : Type*} [Semiring R] [LinearOrder R]
    [IsStrictOrderedRing R] {f g : R → R} (hf : MonotoneOn f (Ici 0))
    {a b a' b' : R} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : 0 ≤ a') (hb' : 0 ≤ b') (h1 : a = f b) (h2 : b = g a) (h1' : a' = f b') (h2' : b' = g a')
    (h : a * b = a' * b') : a = a' ∧ b = b' := by
  wlog hbb : b ≤ b' generalizing a b a' b'
  · exact (this ha' hb' ha hb h1' h2' h1 h2 h.symm (le_of_not_ge hbb)).imp Eq.symm Eq.symm
  have haa : a ≤ a' := h1 ▸ h1' ▸ hf hb hb' hbb
  rcases hbb.eq_or_lt with h0 | h0
  · exact ⟨by rw [h1, h1', h0], h0⟩
  have h3 : a * b' ≤ a * b := (mul_le_mul_of_nonneg_right haa hb').trans_eq h.symm
  have h4 : a = 0 := le_antisymm (not_lt.1 fun hp => (mul_lt_mul_of_pos_left h0 hp).not_ge h3) ha
  have h5 : a' = 0 := by
    refine le_antisymm (not_lt.1 fun hp => ?_) ha'
    rw [h4, zero_mul] at h
    exact (mul_pos hp (hb.trans_lt h0)).ne h
  exact ⟨h4.trans h5.symm, by rw [h2, h2', h4, h5]⟩
