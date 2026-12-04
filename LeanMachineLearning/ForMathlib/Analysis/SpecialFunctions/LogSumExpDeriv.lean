/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Fintype.BigOperators

/-!
# Derivative of the log-partition function in a tilt parameter, as an explicit ratio of sums

For any finite nonempty type `α`, an energy `d : α → ℝ` and an observable `b : α → ℝ`,
`s ↦ log ∑ₓ exp (d x + s b x)` has derivative `∑ₓ exp (d x + s b x) b x / ∑ₓ exp (d x + s b x)`,
the Gibbs average of `b`. With the convexity of this function in `s`
(`convexOn_log_sum_exp_add_mul`) it is the finite-volume input of every
"derivative of the pressure converges" argument. The measure-theoretic form with the Boltzmann
measure written as `Measure.count.tilted` is `SpinGlasses.hasDerivAt_log_sum_exp_path`.
-/

@[expose] public section

open Finset

/-- **Derivative of the log-partition function in a tilt parameter.** -/
theorem hasDerivAt_log_sum_exp_add_mul {α : Type*} [Fintype α] [Nonempty α] (d b : α → ℝ)
    (s : ℝ) :
    HasDerivAt (fun r : ℝ => Real.log (∑ x, Real.exp (d x + r * b x)))
      ((∑ x, Real.exp (d x + s * b x) * b x) / ∑ x, Real.exp (d x + s * b x)) s := by
  have hS : HasDerivAt (fun r : ℝ => ∑ x, Real.exp (d x + r * b x))
      (∑ x, Real.exp (d x + s * b x) * b x) s :=
    HasDerivAt.fun_sum fun x _ => by
      simpa using (((hasDerivAt_id' s).mul_const (b x)).const_add (d x)).exp
  have hpos : 0 < ∑ x, Real.exp (d x + s * b x) :=
    Finset.sum_pos (fun x _ => Real.exp_pos _) univ_nonempty
  simpa using hS.log hpos.ne'
