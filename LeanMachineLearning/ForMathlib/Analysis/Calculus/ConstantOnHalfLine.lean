/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Functions on a half line with derivative zero
-/

public section

open Set

/-- A function that is continuous on `[a, ∞)` and has derivative zero for `t > a` is constant
there. Mathlib's `constant_of_has_deriv_right_zero` also needs the derivative at the left end
point. -/
theorem eq_of_hasDerivAt_zero_of_continuousOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : ℝ → V} {a : ℝ} (hc : ContinuousOn g (Ici a)) (hd : ∀ t > a, HasDerivAt g 0 t) {t : ℝ}
    (ht : a ≤ t) : g t = g a := by
  have h1 : EqOn g (fun _ => g (a + 1)) (Ioi a) := fun s hs =>
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x hx).deriv) hs (mem_Ioi.2 (lt_add_one a))
  have h2 : EqOn g (fun _ => g (a + 1)) (Ici a) :=
    h1.of_subset_closure hc continuousOn_const Ioi_subset_Ici_self (by rw [closure_Ioi])
  rw [h2 ht, h2 self_mem_Ici]
