/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Inequalities between `x ↦ log (1 + exp x)` and its derivative

The function `x ↦ log (1 + exp x)` is the logistic loss at the margin `-x`, and the softplus
activation. Its derivative is the sigmoid function.

* `Real.sigmoid_le_log_one_add_exp`, `Real.sigmoid_sq_le_log_one_add_exp`: the derivative and its
  square are at most the function.
* `Real.lipschitzWith_log_one_add_exp`: the function is `1`-Lipschitz.
* `Real.log_one_add_exp_add_sigmoid_mul_le`: the function lies above its tangent lines.
-/

public section

namespace Real

/-- The derivative of `x ↦ log (1 + exp x)` is at most the function. -/
theorem sigmoid_le_log_one_add_exp (x : ℝ) : sigmoid x ≤ log (1 + exp x) := by
  have h : log (1 + exp x) = -log (1 - sigmoid x) := by
    rw [← log_inv]
    congr 1
    rw [← sigmoid_neg, sigmoid_def, inv_inv, neg_neg]
  linarith [log_le_sub_one_of_pos (show 0 < 1 - sigmoid x by linarith [sigmoid_lt_one x])]

/-- The square of the derivative of `x ↦ log (1 + exp x)` is at most the function. -/
theorem sigmoid_sq_le_log_one_add_exp (x : ℝ) : sigmoid x ^ 2 ≤ log (1 + exp x) := by
  refine le_trans ?_ (sigmoid_le_log_one_add_exp x)
  nlinarith [sigmoid_pos x, sigmoid_lt_one x]

/-- The function `log (1 + exp u)` is `1`-Lipschitz. -/
theorem lipschitzWith_log_one_add_exp : LipschitzWith 1 fun u ↦ log (1 + exp u) := by
  refine .of_le_add fun u v ↦ ?_
  have h := (le_abs_self (u - v)).trans_eq (dist_eq u v).symm
  refine (log_le_iff_le_exp (by positivity)).2 ?_
  calc 1 + exp u ≤ exp (dist u v) + exp (v + dist u v) :=
        add_le_add (one_le_exp dist_nonneg) (exp_le_exp.2 (by linarith))
    _ = exp (log (1 + exp v) + dist u v) := by
        rw [exp_add, exp_add, exp_log (by positivity)]
        ring

/-- The graph of `x ↦ log (1 + exp x)` lies above its tangent lines. -/
theorem log_one_add_exp_add_sigmoid_mul_le (x y : ℝ) :
    log (1 + exp x) + sigmoid x * (y - x) ≤ log (1 + exp y) := by
  have hd := hasDerivAt_log_one_add_exp x
  have h := strictConvexOn_log_one_add_exp.convexOn.inner_gradient_sub_le hd.differentiableAt y
  rw [hd.hasGradientAt'.gradient, real_inner_comm, Real.inner_apply] at h
  linarith

end Real
