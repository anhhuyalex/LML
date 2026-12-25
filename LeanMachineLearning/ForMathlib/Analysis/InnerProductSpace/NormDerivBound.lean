/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Growth of the norm of a curve from the radial part of its velocity

* `norm_le_add_sub_of_inner_deriv_le`: if `⟪e, e'⟫ ≤ B' ‖e‖` inside `[a, b]`, then the norm of `e`
  grows at most as much as `B`.

Mathlib's `image_norm_le_of_norm_deriv_right_le_deriv_boundary` bounds the whole velocity by `B'`
and needs one-sided derivatives at the left end point. Here only the part of the velocity in the
direction of `e` is bounded, so a dissipative term such as `-A e` with `A ≥ 0` does not contribute,
and derivatives are needed only inside the interval.

Tau Ceti's `TauCeti.enorm_le_enorm_add_lintegral_of_inner_deriv_right_le` makes the same assumption
on the radial part, for a right derivative and any rate `g`, and bounds the growth of the norm by
the lower Lebesgue integral of `g`. With `g = B'` it implies the theorem here, because the
nonnegative derivative `B'` is integrable with integral `B t - B a`. The direct proof below is about
as long as this deduction and uses no integration theory.
-/

public section

open Set
open scoped RealInnerProductSpace

/-- **Growth of the norm of a curve.** Let `e` be a continuous curve on `[a, b]` in a real inner
product space with `⟪e, e'⟫ ≤ B' ‖e‖` on `(a, b)`, where `B' ≥ 0` is the derivative of `B`. Then
`‖e t‖ ≤ ‖e a‖ + (B t - B a)` for `t ∈ [a, b]`. The sign of `B'` matters: for `e = 0` the hypothesis
holds with every `B'`. -/
theorem norm_le_add_sub_of_inner_deriv_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {e e' : ℝ → F} {B B' : ℝ → ℝ} {a b : ℝ}
    (hec : ContinuousOn e (Icc a b)) (he : ∀ t ∈ Ioo a b, HasDerivAt e (e' t) t)
    (hBc : ContinuousOn B (Icc a b)) (hB : ∀ t ∈ Ioo a b, HasDerivAt B (B' t) t)
    (hB0 : ∀ t ∈ Ioo a b, 0 ≤ B' t) (h : ∀ t ∈ Ioo a b, ⟪e t, e' t⟫ ≤ B' t * ‖e t‖) {t : ℝ}
    (ht : t ∈ Icc a b) : ‖e t‖ ≤ ‖e a‖ + (B t - B a) := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hpos (s : ℝ) : 0 < ‖e s‖ ^ 2 + η ^ 2 := by positivity
  have hle (s : ℝ) : ‖e s‖ ≤ √(‖e s‖ ^ 2 + η ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg η))
  -- the regularized norm `√(‖e‖² + η²)` is differentiable, and its growth is controlled by `B`
  have hd : ∀ s ∈ Ioo a b, HasDerivAt (fun r => √(‖e r‖ ^ 2 + η ^ 2) - B r)
      (2 * ⟪e s, e' s⟫ / (2 * √(‖e s‖ ^ 2 + η ^ 2)) - B' s) s := fun s hs =>
    (((he s hs).norm_sq.add_const (η ^ 2)).sqrt (hpos s).ne').sub (hB s hs)
  have hanti : AntitoneOn (fun r => √(‖e r‖ ^ 2 + η ^ 2) - B r) (Icc a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (((hec.norm.pow 2).add continuousOn_const).sqrt.sub hBc)
      (fun s hs => (hd s (by rwa [interior_Icc] at hs)).hasDerivWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    rw [mul_div_mul_left _ _ two_ne_zero, sub_nonpos, div_le_iff₀ (Real.sqrt_pos.2 (hpos s))]
    exact (h s hs).trans (mul_le_mul_of_nonneg_left (hle s) (hB0 s hs))
  have h1 : √(‖e t‖ ^ 2 + η ^ 2) - B t ≤ √(‖e a‖ ^ 2 + η ^ 2) - B a :=
    hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  have h2 : √(‖e a‖ ^ 2 + η ^ 2) ≤ ‖e a‖ + η := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    linarith only [mul_nonneg (norm_nonneg (e a)) hη.le, add_sq ‖e a‖ η]
  linarith only [h1, h2, hle t]
