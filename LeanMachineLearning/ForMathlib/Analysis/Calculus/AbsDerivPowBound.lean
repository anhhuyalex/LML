/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Bounding a function by a power bound on its derivative

If `g 0 = 0` and `‖g' t‖ ≤ c * |t| ^ k` everywhere, then `‖g u‖ ≤ c * |u| ^ (k + 1) / (k + 1)`
(`norm_le_of_norm_deriv_le_pow`, for `g` valued in any real normed space; the real case is
`abs_le_of_abs_deriv_le_pow`). This is the elementary induction step behind Taylor remainder
bounds with a uniform bound on the top derivative.
-/

@[expose] public section

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One-sided version of `norm_le_of_norm_deriv_le_pow`, for `g` valued in any real normed space:
for `u ≥ 0` only the derivative and its bound at `t ≥ 0` are used. -/
theorem norm_le_of_norm_deriv_le_pow_of_nonneg {g g' : ℝ → E}
    (hg : ∀ t, 0 ≤ t → HasDerivAt g (g' t) t)
    (h0 : g 0 = 0) {c : ℝ} {k : ℕ} (hc : ∀ t, 0 ≤ t → ‖g' t‖ ≤ c * t ^ k) {u : ℝ} (hu : 0 ≤ u) :
    ‖g u‖ ≤ c * u ^ (k + 1) / (k + 1) := by
  have hP : ∀ t, HasDerivAt (fun t : ℝ => c * t ^ (k + 1) / (k + 1)) (c * t ^ k) t := fun t => by
    have := ((hasDerivAt_pow (k + 1) t).const_mul c).div_const ((k : ℝ) + 1)
    convert this using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := u)
    (fun t ht => (hg t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (hg t ht.1).hasDerivWithinAt)
    (by simp [h0]) hP (fun t ht => hc t ht.1) ⟨hu, le_rfl⟩

/-- **A derivative bound by a power gives a function bound**, for `g` valued in any real normed
space. If `g 0 = 0` and `‖g' t‖ ≤ c * |t| ^ k` for all `t`, then
`‖g u‖ ≤ c * |u| ^ (k + 1) / (k + 1)`. -/
theorem norm_le_of_norm_deriv_le_pow {g g' : ℝ → E} (hg : ∀ t, HasDerivAt g (g' t) t)
    (h0 : g 0 = 0) {c : ℝ} {k : ℕ} (hc : ∀ t, ‖g' t‖ ≤ c * |t| ^ k) (u : ℝ) :
    ‖g u‖ ≤ c * |u| ^ (k + 1) / (k + 1) := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    exact norm_le_of_norm_deriv_le_pow_of_nonneg (fun t _ => hg t) h0
      (fun t ht => by simpa [abs_of_nonneg ht] using hc t) hu
  · rw [abs_of_nonpos hu]
    have hg' : ∀ t, HasDerivAt (fun t => g (-t)) (-g' (-t)) t := fun t => by
      refine (HasDerivAt.scomp t (hg (-t)) (hasDerivAt_neg t)).congr_deriv ?_
      simp
    have := norm_le_of_norm_deriv_le_pow_of_nonneg (fun t _ => hg' t) (by simpa using h0)
      (c := c) (k := k) (fun t ht => by simpa [abs_of_nonneg ht] using hc (-t)) (u := -u)
      (by linarith)
    simpa using this

/-- One-sided version of `abs_le_of_abs_deriv_le_pow`: for `u ≥ 0` only the derivative and its
bound at `t ≥ 0` are used. Real case of `norm_le_of_norm_deriv_le_pow_of_nonneg`. -/
theorem abs_le_of_abs_deriv_le_pow_of_nonneg {g g' : ℝ → ℝ}
    (hg : ∀ t, 0 ≤ t → HasDerivAt g (g' t) t)
    (h0 : g 0 = 0) {c : ℝ} {k : ℕ} (hc : ∀ t, 0 ≤ t → |g' t| ≤ c * t ^ k) {u : ℝ} (hu : 0 ≤ u) :
    |g u| ≤ c * u ^ (k + 1) / (k + 1) :=
  norm_le_of_norm_deriv_le_pow_of_nonneg hg h0 hc hu

/-- **A derivative bound by a power gives a function bound.** If `g 0 = 0` and
`|g' t| ≤ c * |t| ^ k` for all `t`, then `|g u| ≤ c * |u| ^ (k + 1) / (k + 1)`.
Real case of `norm_le_of_norm_deriv_le_pow`. -/
theorem abs_le_of_abs_deriv_le_pow {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t)
    (h0 : g 0 = 0) {c : ℝ} {k : ℕ} (hc : ∀ t, |g' t| ≤ c * |t| ^ k) (u : ℝ) :
    |g u| ≤ c * |u| ^ (k + 1) / (k + 1) :=
  norm_le_of_norm_deriv_le_pow hg h0 hc u
