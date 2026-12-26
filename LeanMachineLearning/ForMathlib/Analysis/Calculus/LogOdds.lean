/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Monotonicity of log-odds

If a function `g` with values in `(0, 1)` satisfies the differential inequality
`h' g (1 - g) ≤ g'`, then its log-odds `log g - log (1 - g)` grows at least as fast as `h`. This
turns a lower bound on the derivative of the probability of an event into a bound on the width of
its critical window.

## Main results

* `monotoneOn_log_sub_log_one_sub_sub`: `log g - log (1 - g) - h` is monotone.
-/

public section

open Set Real

/-- If `g` takes values in `(0, 1)` and `h' g (1 - g) ≤ g'`, then `log g - log (1 - g) - h` is
monotone. -/
theorem monotoneOn_log_sub_log_one_sub_sub {s : Set ℝ} (hs : Convex ℝ s) {g g' h h' : ℝ → ℝ}
    (hg : ∀ t ∈ s, HasDerivAt g (g' t) t) (hh : ∀ t ∈ s, HasDerivAt h (h' t) t)
    (hmem : ∀ t ∈ s, g t ∈ Ioo 0 1) (hle : ∀ t ∈ s, h' t * (g t * (1 - g t)) ≤ g' t) :
    MonotoneOn (fun t => log (g t) - log (1 - g t) - h t) s := by
  have key (t : ℝ) (ht : t ∈ s) : HasDerivAt (fun t => log (g t) - log (1 - g t) - h t)
      (g' t / (g t * (1 - g t)) - h' t) t := by
    have h1 : g t ≠ 0 := (hmem t ht).1.ne'
    have h2 : 1 - g t ≠ 0 := (sub_pos.2 (hmem t ht).2).ne'
    refine ((((hg t ht).log h1).sub (((hg t ht).const_sub 1).log h2)).sub
      (hh t ht)).congr_deriv ?_
    field_simp
    ring
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => g' t / (g t * (1 - g t)) - h' t)
    hs (fun t ht => (key t ht).continuousAt.continuousWithinAt)
    (fun t ht => (key t (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
  have hmem' := hmem t (interior_subset ht)
  rw [sub_nonneg, le_div_iff₀ (mul_pos hmem'.1 (sub_pos.2 hmem'.2))]
  exact hle t (interior_subset ht)
