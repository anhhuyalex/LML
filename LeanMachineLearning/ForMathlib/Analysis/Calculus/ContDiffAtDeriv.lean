/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# The derivative near a point of continuous differentiability

`ContDiffAt.eventually_hasDerivAt_and_continuousAt_deriv` gives the two facts about a function that
is `C¹` at a point which are used for differentiation along a curve: the function has a derivative
near the point, and the derivative is continuous at the point.
-/

@[expose] public section

open Filter
open scoped Topology

/-- A function that is continuously differentiable at a point is differentiable near it, and its
derivative is continuous at the point. -/
theorem ContDiffAt.eventually_hasDerivAt_and_continuousAt_deriv {𝕜 F : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : 𝕜 → F} {x : 𝕜}
    (hf : ContDiffAt 𝕜 1 f x) :
    (∀ᶠ y in 𝓝 x, HasDerivAt f (deriv f y) y) ∧ ContinuousAt (deriv f) x := by
  refine ⟨(hf.eventually (by simp)).mono fun y hy => (hy.differentiableAt one_ne_zero).hasDerivAt,
    ?_⟩
  have h1 : ContinuousAt (fun y => fderiv 𝕜 f y 1) x :=
    (hf.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const
  simpa only [fderiv_apply_one_eq_deriv] using h1
