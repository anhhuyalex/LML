/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Slope
public import TauCeti.Analysis.Convex.Strong

/-!
# Tangent lines of convex and concave functions

* `ConvexOn.add_mul_sub_le_of_hasDerivWithinAt`: a convex function lies above its tangent line.
* `ConcaveOn.le_add_mul_sub_of_hasDerivAt`: a concave function lies below its tangent line.
* `ConcaveOn.isMaxOn_of_hasFDerivAt_zero`: a critical point of a concave function on a set in a
  normed space maximizes it there.
* `MonotoneOn.convexOn_of_hasDerivAt`, `AntitoneOn.concaveOn_of_hasDerivAt`: a function with a
  monotone (antitone) derivative on an open convex set is convex (concave).
* `le_add_mul_sub_sub_min_of_concaveOn_add_sq`: if `f` is concave on `[0, ∞)` and
  `f + (κ / 2) x ^ 2` is concave on `[0, x₀ + 1]`, with `0 < x₀ ≤ 1`, then
  `f x ≤ f x₀ + f' (x₀) (x - x₀) - (κ / 2) min 1 ((x - x₀) ^ 2)` for all `x ≥ 0`.
-/

@[expose] public section

open Set

/-- **A convex function lies above its tangent line** at every point where it has a derivative. -/
theorem ConvexOn.add_mul_sub_le_of_hasDerivWithinAt {S : Set ℝ} {f : ℝ → ℝ} {x y f' : ℝ}
    (hf : ConvexOn ℝ S f) (hx : x ∈ S) (hy : y ∈ S) (hd : HasDerivWithinAt f f' S x) :
    f x + f' * (y - x) ≤ f y := by
  simpa [mul_comm] using hf.add_le_of_hasFDerivWithinAt hx hy hd.hasFDerivWithinAt

/-- A concave function lies below its tangent line at every point where it has a derivative. -/
theorem ConcaveOn.le_add_mul_sub_of_hasDerivAt {S : Set ℝ} {f : ℝ → ℝ} {x f' : ℝ}
    (hf : ConcaveOn ℝ S f) (hx : x ∈ S) (hd : HasDerivAt f f' x) {y : ℝ} (hy : y ∈ S) :
    f y ≤ f x + f' * (y - x) := by
  have h := hf.neg.add_mul_sub_le_of_hasDerivWithinAt hx hy hd.neg.hasDerivWithinAt
  simp only [Pi.neg_apply] at h
  linarith

/-- **A critical point of a concave function is a maximum** of it on the set of concavity. -/
theorem ConcaveOn.isMaxOn_of_hasFDerivAt_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} {f : E → ℝ} {x : E} (hf : ConcaveOn ℝ S f) (hx : x ∈ S)
    (hd : HasFDerivAt f (0 : E →L[ℝ] ℝ) x) : IsMaxOn f S x := by
  intro y hy
  have hline : HasDerivAt (fun t : ℝ => f (AffineMap.lineMap x y t)) 0 0 := by
    have h : HasFDerivAt f (0 : E →L[ℝ] ℝ) (AffineMap.lineMap x y (0 : ℝ)) := by simpa
    exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) h AffineMap.hasDerivAt_lineMap
  have h := (hf.comp_affineMap (AffineMap.lineMap x y)).le_add_mul_sub_of_hasDerivAt
    (x := 0) (y := 1) (by simpa) hline (by simpa)
  simpa using h

/-- **A function with a monotone derivative on an open convex set is convex.** -/
theorem MonotoneOn.convexOn_of_hasDerivAt {D : Set ℝ} (hD : Convex ℝ D) (ho : IsOpen D)
    {f f' : ℝ → ℝ} (hd : ∀ x ∈ D, HasDerivAt f (f' x) x) (h : MonotoneOn f' D) :
    ConvexOn ℝ D f :=
  MonotoneOn.convexOn_of_deriv hD (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (ho.interior_eq.symm ▸ h.congr fun x hx => (hd x hx).deriv.symm)

/-- **A function with an antitone derivative on an open convex set is concave.** -/
theorem AntitoneOn.concaveOn_of_hasDerivAt {D : Set ℝ} (hD : Convex ℝ D) (ho : IsOpen D)
    {f f' : ℝ → ℝ} (hd : ∀ x ∈ D, HasDerivAt f (f' x) x) (h : AntitoneOn f' D) :
    ConcaveOn ℝ D f :=
  AntitoneOn.concaveOn_of_deriv hD (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (ho.interior_eq.symm ▸ h.congr fun x hx => (hd x hx).deriv.symm)

/-- **Tangent gap with a quadratic correction.** Let `f` be concave on `[0, ∞)` with derivative
`d` at `x₀ ∈ (0, 1]`, and suppose `f + (κ / 2) x ^ 2` is concave on `[0, x₀ + 1]`, `κ ≥ 0`. Then
`f x ≤ f x₀ + d (x - x₀) - (κ / 2) min 1 ((x - x₀) ^ 2)` for every `x ≥ 0`. -/
theorem le_add_mul_sub_sub_min_of_concaveOn_add_sq {f : ℝ → ℝ} {κ x₀ d : ℝ} (hκ : 0 ≤ κ)
    (hx₀ : 0 < x₀) (hx₁ : x₀ ≤ 1) (hf : ConcaveOn ℝ (Ici 0) f)
    (hq : ConcaveOn ℝ (Icc 0 (x₀ + 1)) fun x => f x + κ / 2 * x ^ 2) (hd : HasDerivAt f d x₀)
    {x : ℝ} (hx : 0 ≤ x) :
    f x ≤ f x₀ + d * (x - x₀) - κ / 2 * min 1 ((x - x₀) ^ 2) := by
  have hdq : HasDerivAt (fun x => f x + κ / 2 * x ^ 2) (d + κ * x₀) x₀ := by
    have := hd.add ((hasDerivAt_pow 2 x₀).const_mul (κ / 2))
    convert this using 1
    simp; ring
  have hquad : ∀ y ∈ Icc 0 (x₀ + 1),
      f y ≤ f x₀ + d * (y - x₀) - κ / 2 * (y - x₀) ^ 2 := fun y hy => by
    have := hq.le_add_mul_sub_of_hasDerivAt ⟨hx₀.le, by linarith⟩ hdq hy
    nlinarith
  by_cases hxp : x ≤ x₀ + 1
  · have h1 : (x - x₀) ^ 2 ≤ 1 := by nlinarith
    rw [min_eq_right h1]
    exact hquad x ⟨hx, hxp⟩
  · rw [not_le] at hxp
    have hp : x₀ + 1 ∈ Icc 0 (x₀ + 1) := ⟨by linarith, le_rfl⟩
    have hfp := hquad _ hp
    have hs := hf.slope_anti_adjacent (x := x₀) (y := x₀ + 1) (z := x) (by simp; linarith)
      (by simpa using hx) (by linarith) hxp
    rw [div_le_div_iff₀ (by linarith) (by linarith)] at hs
    have hmin : min 1 ((x - x₀) ^ 2) = 1 := min_eq_left (by nlinarith)
    rw [hmin]
    simp only [add_sub_cancel_left, one_pow, mul_one] at hfp
    nlinarith [mul_nonneg hκ (show 0 ≤ x - (x₀ + 1) by linarith)]
