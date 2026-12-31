/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# An even function with a linear lower bound has a kink

## Main results

* `Function.Even.not_differentiableAt_zero`: an even real function that grows at least linearly
  from `0` is not differentiable at `0`.
-/

public section

open Filter Topology

/-- If `f` is even and `c h ≤ f h - f 0` for all `h > 0`, with `c > 0`, then `f` is not
differentiable at `0`. -/
theorem Function.Even.not_differentiableAt_zero {f : ℝ → ℝ} (hf : f.Even) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, 0 < x → c * x ≤ f x - f 0) : ¬DifferentiableAt ℝ f 0 := by
  intro hd
  have hD := hd.hasDerivAt
  have hD0 : deriv f 0 = 0 := by
    have h0 : HasDerivAt f (deriv f 0) (-0) := by rwa [neg_zero]
    have h1 := h0.comp 0 (hasDerivAt_neg (0 : ℝ))
    rw [mul_neg_one] at h1
    linarith [hD.unique (h1.congr_of_eventuallyEq (.of_forall fun x ↦ (hf x).symm))]
  have hslope := (hasDerivAt_iff_tendsto_slope.1 (hD0 ▸ hD)).mono_left
    (nhdsWithin_mono _ fun x hx ↦ (Set.mem_Ioi.1 hx).ne')
  refine hc.not_ge (ge_of_tendsto hslope ?_)
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [slope_def_field, sub_zero, le_div_iff₀ hx]
  exact h x hx
