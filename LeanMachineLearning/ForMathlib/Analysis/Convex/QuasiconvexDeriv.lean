/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Quasiconvexity from the sign of the derivative

* `MonotoneOn.quasiconvexOn_of_hasDerivAt_mul`: a function of one variable whose derivative is a
  nonnegative weight times a monotone function is quasiconvex.
-/

public section

open Set

/-- **A function whose derivative is a nonnegative weight times a monotone function is
quasiconvex:** the derivative changes its sign at most once, from negative to positive. -/
theorem MonotoneOn.quasiconvexOn_of_hasDerivAt_mul {S : Set ℝ} {f w k : ℝ → ℝ}
    (hk : MonotoneOn k S) (hS : Convex ℝ S) (hw : ∀ x ∈ S, 0 ≤ w x)
    (hd : ∀ x ∈ S, HasDerivAt f (w x * k x) x) : QuasiconvexOn ℝ S f := by
  refine fun r => Set.OrdConnected.convex ⟨fun x hx y hy z hz => ?_⟩
  have hzS : z ∈ S := hS.ordConnected.out hx.1 hy.1 hz
  refine ⟨hzS, ?_⟩
  rcases le_total (k z) 0 with h | h
  · have hs : Icc x z ⊆ S := hS.ordConnected.out hx.1 hzS
    exact (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x z)
      (fun v hv => (hd v (hs hv)).continuousAt.continuousWithinAt)
      (fun v hv => (hd v (hs (interior_subset hv))).hasDerivWithinAt)
      (fun v hv => mul_nonpos_of_nonneg_of_nonpos (hw v (hs (interior_subset hv)))
        ((hk (hs (interior_subset hv)) hzS (interior_subset hv).2).trans h))
      (left_mem_Icc.2 hz.1) (right_mem_Icc.2 hz.1) hz.1).trans hx.2
  · have hs : Icc z y ⊆ S := hS.ordConnected.out hzS hy.1
    exact (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc z y)
      (fun v hv => (hd v (hs hv)).continuousAt.continuousWithinAt)
      (fun v hv => (hd v (hs (interior_subset hv))).hasDerivWithinAt)
      (fun v hv => mul_nonneg (hw v (hs (interior_subset hv)))
        (h.trans (hk hzS (hs (interior_subset hv)) (interior_subset hv).1)))
      (left_mem_Icc.2 hz.2) (right_mem_Icc.2 hz.2) hz.2).trans hy.2
