/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Bounding a function by a power bound on its derivative

If `g 0 = 0` and `|g' t| ≤ c * |t| ^ k` everywhere, then `|g u| ≤ c * |u| ^ (k + 1) / (k + 1)`.
This is the elementary induction step behind Taylor remainder bounds with a uniform bound on the
top derivative.
-/

@[expose] public section

open Set

/-- One-sided version of `abs_le_of_abs_deriv_le_pow`: for `u ≥ 0` only the values `t ≥ 0` of the
derivative bound are used. -/
theorem abs_le_of_abs_deriv_le_pow_of_nonneg {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t)
    (h0 : g 0 = 0) {c : ℝ} {k : ℕ} (hc : ∀ t, 0 ≤ t → |g' t| ≤ c * t ^ k) {u : ℝ} (hu : 0 ≤ u) :
    |g u| ≤ c * u ^ (k + 1) / (k + 1) := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hP : ∀ t, HasDerivAt (fun t : ℝ => c * t ^ (k + 1) / (k + 1)) (c * t ^ k) t := fun t => by
    have := ((hasDerivAt_pow (k + 1) t).const_mul c).div_const ((k : ℝ) + 1)
    convert this using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp
  have hmono : ∀ s : ℝ, (∀ t, 0 ≤ t → s * g' t ≤ c * t ^ k) →
      c * u ^ (k + 1) / (k + 1) - s * g u ≥ 0 := fun s hs => by
    have hH : ∀ t, HasDerivAt (fun t => c * t ^ (k + 1) / (k + 1) - s * g t)
        (c * t ^ k - s * g' t) t := fun t => (hP t).sub ((hg t).const_mul s)
    have hm : MonotoneOn (fun t => c * t ^ (k + 1) / (k + 1) - s * g t) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hH t).continuousAt.continuousWithinAt)
        (fun t _ => (hH t).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [(hH t).deriv]
      linarith [hs t (le_of_lt (by simpa using ht))]
    have := hm (mem_Ici.2 le_rfl) (mem_Ici.2 hu) hu
    simp only [h0, zero_pow (Nat.succ_ne_zero k), mul_zero, zero_div, sub_zero] at this
    linarith
  have h1 := hmono 1 fun t ht => by simpa using (abs_le.1 (hc t ht)).2
  have h2 := hmono (-1) fun t ht => by
    have := (abs_le.1 (hc t ht)).1
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- **A derivative bound by a power gives a function bound.** If `g 0 = 0` and
`|g' t| ≤ c * |t| ^ k` for all `t`, then `|g u| ≤ c * |u| ^ (k + 1) / (k + 1)`. -/
theorem abs_le_of_abs_deriv_le_pow {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t)
    (h0 : g 0 = 0) {c : ℝ} {k : ℕ} (hc : ∀ t, |g' t| ≤ c * |t| ^ k) (u : ℝ) :
    |g u| ≤ c * |u| ^ (k + 1) / (k + 1) := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    exact abs_le_of_abs_deriv_le_pow_of_nonneg hg h0
      (fun t ht => by simpa [abs_of_nonneg ht] using hc t) hu
  · rw [abs_of_nonpos hu]
    have hg' : ∀ t, HasDerivAt (fun t => g (-t)) (-g' (-t)) t := fun t => by
      refine (HasDerivAt.scomp t (hg (-t)) (hasDerivAt_neg t)).congr_deriv ?_
      simp
    have := abs_le_of_abs_deriv_le_pow_of_nonneg hg' (by simpa using h0) (c := c) (k := k)
      (fun t ht => by simpa [abs_of_nonneg ht] using hc (-t)) (u := -u) (by linarith)
    simpa using this
