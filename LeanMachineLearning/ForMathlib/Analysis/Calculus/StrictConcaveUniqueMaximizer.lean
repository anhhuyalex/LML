/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.StrictConcaveSign
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# At most one maximizer on a half-line if the derivative is strictly concave

The critical points of a mean-field potential on `[0, ∞)` are the solutions of `g m = m`. If `g` is
strictly concave, then `G m = g m - m` is strictly concave too, and it has at most one zero `m > 0`
if `G 0 ≥ 0`. The point `0` can also be a critical point, so Rolle's theorem is needed to exclude
two maximizers.

* `eq_of_isMaxOn_Ici_of_strictConcaveOn`: a function with such a derivative has at most one
  maximizer.
-/

@[expose] public section

open Set

/-- **At most one maximizer on a half-line.** Let `F` be continuous on `[a, ∞)` with the derivative
`c m * G m` at `m > a`, where `c m ≠ 0` and `G` is strictly concave on `[a, ∞)` with `G a ≥ 0`. Then
`F` has at most one maximizer on `[a, ∞)`. -/
theorem eq_of_isMaxOn_Ici_of_strictConcaveOn {F G c : ℝ → ℝ} {a : ℝ}
    (hG : StrictConcaveOn ℝ (Ici a) G) (ha : 0 ≤ G a) (hF : ContinuousOn F (Ici a))
    (hc : ∀ m, a < m → c m ≠ 0) (hd : ∀ m, a < m → HasDerivAt F (c m * G m) m) {x y : ℝ}
    (hx : a ≤ x) (hy : a ≤ y) (hxF : IsMaxOn F (Ici a) x) (hyF : IsMaxOn F (Ici a) y) : x = y := by
  wlog hxy : x < y generalizing x y
  · rcases (not_lt.1 hxy).eq_or_lt with h | h
    · exact h.symm
    · exact (this hy hx hyF hxF h).symm
  exfalso
  have hy' : a < y := hx.trans_lt hxy
  have hGy : G y = 0 := (mul_eq_zero.1 ((hyF.isLocalMax (Ici_mem_nhds hy')).hasDerivAt_eq_zero
    (hd y hy'))).resolve_left (hc y hy')
  obtain ⟨m, hm, hm0⟩ := exists_hasDerivAt_eq_zero hxy (hF.mono fun t ht => hx.trans ht.1)
    (le_antisymm (hyF hx) (hxF hy)) fun m hm => hd m (hx.trans_lt hm.1)
  have hm' := hx.trans_lt hm.1
  refine (hG.neg_of_mem_openSegment self_mem_Ici hy hy'.ne
    (by rw [openSegment_eq_Ioo hy']; exact ⟨hm', hm.2⟩) ha
    ((mul_eq_zero.1 hm0).resolve_left (hc m hm')).le).ne hGy
