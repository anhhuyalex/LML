/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# At most one maximizer on the half-line for potentials of mean-field type

The critical points of a mean-field potential are the fixed points of a function `g`. If `g` is
strictly concave on `[0, ∞)` with `g 0 = 0`, then it has at most one fixed point `m > 0`. The point
`0` is also a fixed point, so Rolle's theorem is needed to exclude two maximizers.

* `eq_of_isMaxOn_of_strictConcaveOn_of_hasDerivAt`: such a potential has at most one maximizer
  `m ≥ 0`.
-/

@[expose] public section

open Set

/-- **Two maximizers on a half-line.** Let `F` have the derivative `c (g m - m)` with `c ≠ 0`, where
`g` is strictly concave on `[0, ∞)` and `g 0 = 0`. Then `F` has at most one maximizer `m ≥ 0`. -/
theorem eq_of_isMaxOn_of_strictConcaveOn_of_hasDerivAt {F g : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hg : StrictConcaveOn ℝ (Ici 0) g) (h0 : g 0 = 0)
    (hd : ∀ m, HasDerivAt F (c * (g m - m)) m) {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : IsMaxOn F univ a) (hb : IsMaxOn F univ b) : a = b := by
  wlog hab : a < b generalizing a b
  · rcases (not_lt.1 hab).eq_or_lt with h | h
    · exact h.symm
    · exact (this hb0 ha0 hb ha h).symm
  exfalso
  have hz : ∀ {m}, c * (g m - m) = 0 → g m = m := fun h =>
    sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hc)
  have hgb := hz ((hb.isLocalMax Filter.univ_mem).hasDerivAt_eq_zero (hd b))
  obtain ⟨m, hm, hm0⟩ := exists_hasDerivAt_eq_zero hab
    (fun m _ => (hd m).continuousAt.continuousWithinAt)
    (le_antisymm (hb (mem_univ a)) (ha (mem_univ b))) fun m _ => hd m
  -- the points `0 < m < b` are on the diagonal, which is impossible for a strictly concave `g`
  have hm1 : 0 < m := ha0.trans_lt hm.1
  have hb1 : 0 < b := hm1.trans hm.2
  have h := hg.2 (mem_Ici.2 le_rfl) (mem_Ici.2 hb1.le) hb1.ne
    (sub_pos.2 ((div_lt_one hb1).2 hm.2)) (div_pos hm1 hb1) (sub_add_cancel 1 (m / b))
  simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hb1.ne', h0, hgb, hz hm0] at h
  exact h.false
