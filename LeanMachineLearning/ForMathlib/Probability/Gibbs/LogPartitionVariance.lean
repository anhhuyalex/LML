/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.ParametrizedL2
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.SplitDifference
import LeanMachineLearning.ForMathlib.Probability.OneSidedEfronStein

/-!
# The variance of the logarithm of a partition function

Let `x k` be independent random points and let `E x a` be the energy of the configuration `a` for
the points `x`. The free energy is `F x = log ∫ exp (E x a) dη(a)`. If the point `x k` is replaced
by `y`, then `F` decreases by at most the average of the decrease of the energy under the Gibbs
measure for `x`. So the inequality of Efron and Stein bounds the variance of `F` by the mean of any
bound `V x` for the sum over `k` of the squared decreases of the energy of a single configuration.

This is the counterpart of the exponential bound in `LogPartitionUpperTail.lean`. Here the bound may
depend on `x`, so the changes of the energy need not be bounded uniformly in `x`.

## Main results

* `ProbabilityTheory.memLp_and_variance_log_integral_exp_le_of_drop_le`: the variance bound.

## References

* S. Boucheron, G. Lugosi, P. Massart, *Concentration inequalities*, Theorem 3.1 and Example 3.14:
  the inequality of Efron and Stein, and the same argument for the largest eigenvalue of a random
  symmetric matrix.
-/

public section

open MeasureTheory Function

namespace ProbabilityTheory

variable {α K : Type*} [MeasurableSpace α] [Fintype K] [DecidableEq K] {X : K → Type*}
  [∀ k, MeasurableSpace (X k)] {P : ∀ k, Measure (X k)} [∀ k, IsProbabilityMeasure (P k)]
  {η : Measure α} [IsFiniteMeasure η] [NeZero η] {E : (∀ k, X k) → α → ℝ}
  {c : K → (∀ k, X k) → α → ℝ} {V : (∀ k, X k) → ℝ}

/-- **The variance of the free energy.** Let the points `x k` be independent, and let the energy
`E x` be a bounded function of the configuration for every `x`. Let `E x a` decrease by at most
`c k x a` if `x k` is replaced by `y k`, for almost all `x` and `y`. If `∑ k, c k x a ^ 2 ≤ V x` for
every configuration `a`, then `log ∫ exp (E x a) dη(a)` is square integrable, and its variance is at
most the mean of `V`. -/
theorem memLp_and_variance_log_integral_exp_le_of_drop_le (hE : Measurable (uncurry E))
    (hEb : ∀ x, ∃ C, ∀ a, |E x a| ≤ C) (hc : ∀ k x, Measurable (c k x))
    (hV : Integrable V (Measure.pi P))
    (hd : ∀ᵐ x ∂Measure.pi P, ∀ᵐ y ∂Measure.pi P, ∀ k a,
      E x a - E (update x k (y k)) a ≤ c k x a)
    (hcV : ∀ x a, ∑ k, c k x a ^ 2 ≤ V x) :
    MemLp (fun x => Real.log (∫ a, Real.exp (E x a) ∂η)) 2 (Measure.pi P) ∧
      Var[fun x => Real.log (∫ a, Real.exp (E x a) ∂η); Measure.pi P] ≤
        ∫ x, V x ∂Measure.pi P := by
  have hEx (x : ∀ k, X k) : Measurable (E x) := hE.comp measurable_prodMk_left
  have hexp (x : ∀ k, X k) : Integrable (fun a => Real.exp (E x a)) η := by
    obtain ⟨C, hC⟩ := hEb x
    refine .of_bound (hEx x).exp.aestronglyMeasurable (Real.exp C) (ae_of_all _ fun a => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (hC a))
  have hm : Measurable fun x => Real.log (∫ a, Real.exp (E x a) ∂η) :=
    hE.exp.stronglyMeasurable.integral_prod_right'.measurable.log
  refine memLp_and_variance_pi_le_integral_of_sum_sq_max_le hm hV ?_
  filter_upwards [hd] with x hx
  filter_upwards [hx] with y hy
  have := isProbabilityMeasure_tilted (hexp x)
  refine (Finset.sum_le_sum fun k _ => ?_).trans
    (sum_sq_integral_le_of_forall_sum_sq_le (P := η.tilted (E x)) (fun k => hc k x) (hcV x))
  have hEi (z : ∀ k, X k) : Integrable (E z) (η.tilted (E x)) := by
    obtain ⟨C, hC⟩ := hEb z
    exact .of_bound (hEx z).aestronglyMeasurable C (ae_of_all _ hC)
  have hci : Integrable (c k x) (η.tilted (E x)) :=
    .of_bound (hc k x).aestronglyMeasurable (√(V x)) (ae_of_all _ fun a => Real.abs_le_sqrt
      ((Finset.single_le_sum (f := fun j => c j x a ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ k)).trans (hcV x a)))
  have h1 := integral_tilted_le_log_integral_exp_add_sub_log_integral_exp (hexp x)
    (a := fun a => E (update x k (y k)) a - E x a)
    (by simpa only [add_sub_cancel] using hexp _) ((hEi _).sub (hEi x))
  have h2 := integral_mono ((hEi x).sub (hEi _)) hci (hy k)
  simp only [add_sub_cancel, Pi.sub_apply] at h1 h2
  rw [integral_sub (hEi _) (hEi x)] at h1
  rw [integral_sub (hEi x) (hEi _)] at h2
  rw [← sq_abs (∫ a, c k x a ∂η.tilted (E x))]
  refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (abs_nonneg _)) 2
  exact le_trans (by linarith) (le_abs_self _)

end ProbabilityTheory
