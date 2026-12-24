/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# A bound of the derivative by the function and the second derivative

If `|h| ≤ a` and `|h''| ≤ M` on the real line, then `|h'| ≤ 2 a / s + M s` for every `s > 0`. The
best choice of `s` gives a bound of the order `√(a M)`, which is the inequality of Landau up to the
constant. So a sequence of functions with bounded second derivatives that converges uniformly has
uniformly convergent derivatives.

## Main results

* `norm_deriv_le_of_norm_deriv_deriv_le`: on an interval of length `η`, the derivative at the left
  end is bounded by the difference quotient plus `η` times the bound of the second derivative.
* `abs_deriv_le_div_add_mul`: the bound on the whole line.
-/

@[expose] public section

open Set

/-- The derivative at the left end of an interval is controlled by the difference quotient and a
bound on the second derivative. -/
theorem norm_deriv_le_of_norm_deriv_deriv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' f'' : ℝ → E} {x η C : ℝ} (hη : 0 < η)
    (hf : ∀ y ∈ Icc x (x + η), HasDerivAt f (f' y) y)
    (hf' : ∀ y ∈ Icc x (x + η), HasDerivAt f' (f'' y) y)
    (hbound : ∀ y ∈ Icc x (x + η), ‖f'' y‖ ≤ C) :
    ‖f' x‖ ≤ ‖f (x + η) - f x‖ / η + C * η := by
  have hx : x ∈ Icc x (x + η) := left_mem_Icc.2 (le_add_of_nonneg_right hη.le)
  have hx' : x + η ∈ Icc x (x + η) := right_mem_Icc.2 (le_add_of_nonneg_right hη.le)
  have hC : 0 ≤ C := (norm_nonneg _).trans (hbound x hx)
  have hdiff : ∀ y ∈ Icc x (x + η), ‖f' y - f' x‖ ≤ C * η := fun y hy => by
    have h := (convex_Icc x (x + η)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hf' z hz).hasDerivWithinAt) hbound hx hy
    rw [Real.norm_of_nonneg (sub_nonneg.2 hy.1)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith [hy.2]) hC)
  have h := (convex_Icc x (x + η)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun y => f y - y • f' x) (f' := fun y => f' y - f' x)
    (fun y hy => by
      simpa only [one_smul] using
        ((hf y hy).fun_sub ((hasDerivAt_id' y).smul_const (f' x))).hasDerivWithinAt)
    hdiff hx hx'
  have e : f (x + η) - (x + η) • f' x - (f x - x • f' x) = (f (x + η) - f x) - η • f' x := by
    rw [add_smul]
    abel
  rw [e, add_sub_cancel_left, Real.norm_of_nonneg hη.le] at h
  have h2 := norm_le_norm_add_norm_sub' (η • f' x) (f (x + η) - f x)
  rw [norm_smul, Real.norm_of_nonneg hη.le] at h2
  rw [div_add' _ _ _ hη.ne', le_div_iff₀ hη, mul_comm]
  exact h2.trans (add_le_add le_rfl ((norm_sub_rev _ _).trans_le h))

/-- **A bound of the derivative by the function and the second derivative.** -/
theorem abs_deriv_le_div_add_mul {h : ℝ → ℝ} (hh : Differentiable ℝ h)
    (hh' : Differentiable ℝ (deriv h)) {a M : ℝ} (ha : ∀ x, |h x| ≤ a)
    (hM : ∀ x, |deriv (deriv h) x| ≤ M) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    |deriv h x| ≤ 2 * a / s + M * s := by
  refine (norm_deriv_le_of_norm_deriv_deriv_le hs (fun y _ => (hh y).hasDerivAt)
    (fun y _ => (hh' y).hasDerivAt) fun y _ => hM y).trans ?_
  gcongr
  exact (abs_sub _ _).trans (by linarith [ha x, ha (x + s)])
