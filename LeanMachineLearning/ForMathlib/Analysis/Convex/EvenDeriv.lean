/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Jensen

/-!
# Even convex functions on the real line

The derivative of an even function is odd. An even convex function `U` is nondecreasing in the
absolute value, and so is the square of its derivative. If `V - U` is also nondecreasing in the
absolute value, then `(U')² ≤ (V')²`.
-/

@[expose] public section

open Set

/-- The derivative of an even function is odd. -/
protected theorem Function.Even.deriv {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : 𝕜 → F} (hf : f.Even) :
    (_root_.deriv f).Odd := fun x => by
  have h := deriv_comp_neg f x
  simp only [hf.eq] at h
  rw [h, neg_neg]

/-- An even function takes the same value at `|x|` and at `x`. -/
theorem Function.Even.apply_abs {α β : Type*} [AddGroup α] [LinearOrder α] {f : α → β}
    (hf : f.Even) (x : α) : f |x| = f x := by
  rcases abs_choice x with e | e <;> rw [e]
  exact hf x

/-- An even convex function is nondecreasing in the absolute value. -/
theorem ConvexOn.le_of_abs_le_of_even {𝕜 β : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β] [Module 𝕜 β]
    [IsStrictOrderedModule 𝕜 β] {U : 𝕜 → β} {x y : 𝕜} (hc : ConvexOn 𝕜 univ U) (hU : U.Even)
    (h : |x| ≤ |y|) : U x ≤ U y := by
  have := hc.le_max_of_mem_Icc (mem_univ (-|y|)) (mem_univ |y|) (abs_le.1 h)
  rwa [hU, max_self, hU.apply_abs] at this

variable {U V : ℝ → ℝ} {x y : ℝ}

/-- The derivative of an even convex function is nonnegative on the positive half-line. -/
theorem ConvexOn.deriv_nonneg_of_even (hc : ConvexOn ℝ univ U) (hU : U.Even)
    (hd : Differentiable ℝ U) (hx : 0 ≤ x) : 0 ≤ deriv U x :=
  hU.deriv.map_zero.ge.trans (monotoneOn_univ.1 (hc.monotoneOn_deriv fun x _ => hd x) hx)

/-- The square of the derivative of an even convex function is nondecreasing in the absolute
value. -/
theorem ConvexOn.sq_deriv_le_of_abs_le_of_even (hc : ConvexOn ℝ univ U) (hU : U.Even)
    (hd : Differentiable ℝ U) (h : |x| ≤ |y|) : deriv U x ^ 2 ≤ deriv U y ^ 2 := by
  have he : (fun x => deriv U x ^ 2).Even := fun x => by
    simp only [hU.deriv.eq, neg_sq]
  rw [← he.apply_abs x, ← he.apply_abs y]
  exact pow_le_pow_left₀ (hc.deriv_nonneg_of_even hU hd (abs_nonneg x))
    (monotoneOn_univ.1 (hc.monotoneOn_deriv fun x _ => hd x) h) 2

/-- **Comparison of derivatives:** if `U` is even and convex and `V - U` is nondecreasing in the
absolute value, then `(U')² ≤ (V')²`. -/
theorem ConvexOn.sq_deriv_le_sq_deriv_of_sub_le (hc : ConvexOn ℝ univ U) (hU : U.Even)
    (hd : Differentiable ℝ U) (hdV : Differentiable ℝ V)
    (h : ∀ x y, |x| ≤ |y| → V x - U x ≤ V y - U y) (x : ℝ) : deriv U x ^ 2 ≤ deriv V x ^ 2 := by
  have hV : V.Even := fun x => by
    linarith [h _ _ (abs_neg x).le, h _ _ (abs_neg x).ge, hU x]
  have he : ∀ {W : ℝ → ℝ}, W.Even → (fun x => deriv W x ^ 2).Even := fun hW x => by
    simp only [hW.deriv.eq, neg_sq]
  have hm : MonotoneOn (fun x => V x - U x) (Ici 0) := fun a ha b hb hab =>
    h a b (by rwa [abs_of_nonneg ha, abs_of_nonneg hb])
  have h1 : 0 ≤ deriv V |x| - deriv U |x| := by
    have h2 := hm.derivWithin_nonneg (x := |x|)
    rwa [((hdV _).hasDerivAt.fun_sub (hd _).hasDerivAt).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ici 0 _ (abs_nonneg x))] at h2
  rw [← (he hU).apply_abs x, ← (he hV).apply_abs x]
  exact pow_le_pow_left₀ (hc.deriv_nonneg_of_even hU hd (abs_nonneg x)) (by linarith) 2
