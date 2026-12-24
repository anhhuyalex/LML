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

/-- A function that is continuous on `[0, ∞)` and has derivative zero for `t > 0` is constant
there. -/
theorem eq_of_hasDerivAt_zero_of_continuousOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : ℝ → V} (hc : ContinuousOn g (Ici 0)) (hd : ∀ t > 0, HasDerivAt g 0 t) {t : ℝ}
    (ht : 0 ≤ t) : g t = g 0 := by
  have h1 : EqOn g (fun _ => g 1) (Ioi 0) := fun s hs =>
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x hx).deriv) hs (mem_Ioi.2 one_pos)
  have h2 : EqOn g (fun _ => g 1) (Ici 0) :=
    h1.of_subset_closure hc continuousOn_const Ioi_subset_Ici_self (by rw [closure_Ioi])
  rw [h2 ht, h2 self_mem_Ici]
