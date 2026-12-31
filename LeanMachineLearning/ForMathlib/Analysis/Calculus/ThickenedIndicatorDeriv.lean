/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.MetricSpace.ThickenedIndicator
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The derivative of a thickened indicator function

The function `thickenedIndicator hδ A` is `1` on `A`, is `0` outside the enlargement of `A` by `δ`
and is an affine function of the distance to `A` in between. Its derivative has a norm of at most
`1 / δ` and vanishes on `A` and outside the enlargement, because the function has its maximum or its
minimum there.

## Main results

* `norm_fderiv_thickenedIndicator_le`, `fderiv_thickenedIndicator_of_notMem`.
-/

public section

open Metric Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {δ : ℝ}

/-- The derivative of the thickened indicator function has a norm of at most `1 / δ`. -/
theorem norm_fderiv_thickenedIndicator_le (hδ : 0 < δ) (A : Set E) (x : E) :
    ‖fderiv ℝ (fun y => (thickenedIndicator hδ A y : ℝ)) x‖ ≤ δ⁻¹ := by
  refine (norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_thickenedIndicator hδ A)).trans_eq ?_
  rw [NNReal.coe_inv, Real.coe_toNNReal _ hδ.le]

/-- The derivative of the thickened indicator function vanishes on `A` and outside the enlargement
of `A`. -/
theorem fderiv_thickenedIndicator_of_notMem (hδ : 0 < δ) {A : Set E} {x : E}
    (hx : x ∉ thickening δ A \ A) :
    fderiv ℝ (fun y => (thickenedIndicator hδ A y : ℝ)) x = 0 := by
  by_cases hxA : x ∈ A
  · refine IsLocalMax.fderiv_eq_zero (.of_forall fun y => ?_)
    beta_reduce
    rw [thickenedIndicator_one hδ A hxA]
    exact NNReal.coe_le_one.2 (thickenedIndicator_le_one hδ A y)
  · refine IsLocalMin.fderiv_eq_zero (.of_forall fun y => ?_)
    beta_reduce
    rw [thickenedIndicator_zero hδ A fun h => hx ⟨h, hxA⟩]
    exact NNReal.coe_nonneg _
