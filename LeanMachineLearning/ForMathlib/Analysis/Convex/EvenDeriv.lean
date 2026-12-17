/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Jensen

/-!
# Even convex functions on the real line

An even convex function `U` is nondecreasing in the absolute value, and so is the square of its
derivative. If `V - U` is also nondecreasing in the absolute value, then `(U')² ≤ (V')²`.
-/

@[expose] public section

open Set

variable {U V : ℝ → ℝ} {x y : ℝ}

/-- The derivative of an even function is odd. -/
theorem deriv_neg_of_even (hU : ∀ x, U (-x) = U x) (x : ℝ) : deriv U (-x) = -deriv U x := by
  have h := deriv_comp_neg U x
  simp only [hU] at h
  rw [h, neg_neg]

/-- An even convex function is nondecreasing in the absolute value. -/
theorem ConvexOn.le_of_abs_le_of_even (hc : ConvexOn ℝ univ U) (hU : ∀ x, U (-x) = U x)
    (h : |x| ≤ |y|) : U x ≤ U y := by
  have he : U |y| = U y := by rcases abs_choice y with e | e <;> rw [e]; exact hU y
  have := hc.le_max_of_mem_Icc (mem_univ (-|y|)) (mem_univ |y|) (abs_le.1 h)
  rwa [hU, max_self, he] at this

/-- The square of the derivative of an even convex function is nondecreasing in the absolute
value. -/
theorem ConvexOn.sq_deriv_le_of_abs_le_of_even (hc : ConvexOn ℝ univ U) (hU : ∀ x, U (-x) = U x)
    (hd : Differentiable ℝ U) (h : |x| ≤ |y|) : deriv U x ^ 2 ≤ deriv U y ^ 2 := by
  have he : ∀ x, deriv U |x| ^ 2 = deriv U x ^ 2 := fun x => by
    rcases abs_choice x with e | e <;> rw [e]
    rw [deriv_neg_of_even hU, neg_sq]
  have hm := monotoneOn_univ.1 (hc.monotoneOn_deriv fun x _ => hd x)
  have h0 : deriv U 0 = 0 := by
    have := deriv_neg_of_even hU 0
    rw [neg_zero] at this
    linarith
  rw [← he x, ← he y]
  exact pow_le_pow_left₀ (h0.ge.trans (hm (abs_nonneg x))) (hm h) 2

/-- **Comparison of derivatives:** if `U` is even and convex and `V - U` is nondecreasing in the
absolute value, then `(U')² ≤ (V')²`. -/
theorem ConvexOn.sq_deriv_le_sq_deriv_of_sub_le (hc : ConvexOn ℝ univ U) (hU : ∀ x, U (-x) = U x)
    (hd : Differentiable ℝ U) (hdV : Differentiable ℝ V)
    (h : ∀ x y, |x| ≤ |y| → V x - U x ≤ V y - U y) (x : ℝ) : deriv U x ^ 2 ≤ deriv V x ^ 2 := by
  have hV : ∀ x, V (-x) = V x := fun x => by
    linarith [h _ _ (abs_neg x).le, h _ _ (abs_neg x).ge, hU x]
  have he : ∀ {W : ℝ → ℝ}, (∀ x, W (-x) = W x) → deriv W x ^ 2 = deriv W |x| ^ 2 := fun hW => by
    rcases abs_choice x with e | e <;> rw [e]
    rw [deriv_neg_of_even hW, neg_sq]
  have h0 : deriv U 0 = 0 := by
    have := deriv_neg_of_even hU 0
    rw [neg_zero] at this
    linarith
  have hU0 : 0 ≤ deriv U |x| := h0.ge.trans
    (monotoneOn_univ.1 (hc.monotoneOn_deriv fun x _ => hd x) (abs_nonneg x))
  have hm : MonotoneOn (fun x => V x - U x) (Ici 0) := fun a ha b hb hab =>
    h a b (by rwa [abs_of_nonneg ha, abs_of_nonneg hb])
  have h1 : 0 ≤ deriv V |x| - deriv U |x| := by
    have h2 := hm.derivWithin_nonneg (x := |x|)
    rwa [((hdV _).hasDerivAt.fun_sub (hd _).hasDerivAt).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ici 0 _ (abs_nonneg x))] at h2
  rw [he hU, he hV]
  exact pow_le_pow_left₀ hU0 (by linarith) 2
