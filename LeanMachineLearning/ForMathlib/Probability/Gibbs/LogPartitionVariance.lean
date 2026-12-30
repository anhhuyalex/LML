/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.ParametrizedL2
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.SplitDifference
import LeanMachineLearning.ForMathlib.Probability.Moments.OneSidedDropMoments
import LeanMachineLearning.ForMathlib.Probability.OneSidedEfronStein

/-!
# The variance and the moments of the logarithm of a partition function

Let `x k` be independent random points and let `E x a` be the energy of the configuration `a` for
the points `x`. The free energy is `F x = log ∫ exp (E x a) dη(a)`. If the point `x k` is replaced
by `y`, then `F` decreases by at most the average of the decrease of the energy under the Gibbs
measure for `x`. So the inequality of Efron and Stein bounds the variance of `F` by the mean of any
bound `V x` for the sum over `k` of the squared decreases of the energy of a single configuration.

This is the counterpart of the exponential bound in `LogPartitionUpperTail.lean`. Here the bound may
depend on `x`, so the changes of the energy need not be bounded uniformly in `x`.

## Main results

* `ProbabilityTheory.memLp_and_variance_log_integral_exp_le_of_drop_le`: the variance bound.
* `ProbabilityTheory.eLpNorm_log_integral_exp_sub_integral_sq_le_of_drop_le`: the bound
  `11 q² ‖V‖_{q / 2}` for the square of the centered norm in `L^q`, for all `q ≥ 2`.
* `ProbabilityTheory.sum_sq_max_log_integral_exp_sub_le`: the comparison of the free energies of
  given energies, without randomness.

## References

* S. Boucheron, G. Lugosi, P. Massart, *Concentration inequalities*, Theorem 3.1 and Example 3.14:
  the inequality of Efron and Stein, and the same argument for the largest eigenvalue of a random
  symmetric matrix.
-/

public section

open MeasureTheory Function

namespace ProbabilityTheory

section Drop

variable {α K : Type*} [MeasurableSpace α] [Fintype K] {η : Measure α} [IsFiniteMeasure η]
  [NeZero η] {E : α → ℝ} {E' c : K → α → ℝ} {V : ℝ}

/-- **The squared drops of the free energy.** Let `E` and `E' k` be bounded energies, let
`E - E' k ≤ c k`, and let `∑ k, c k a ^ 2 ≤ V` for every configuration `a`. Then the squares of the
positive parts of the differences `log ∫ exp E dη - log ∫ exp (E' k) dη` have a sum of at most
`V`. -/
theorem sum_sq_max_log_integral_exp_sub_le (hE : Measurable E) (hEb : ∃ C, ∀ a, |E a| ≤ C)
    (hE' : ∀ k, Measurable (E' k)) (hEb' : ∀ k, ∃ C, ∀ a, |E' k a| ≤ C)
    (hc : ∀ k, Measurable (c k)) (hd : ∀ k a, E a - E' k a ≤ c k a)
    (hcV : ∀ a, ∑ k, c k a ^ 2 ≤ V) :
    ∑ k, max (Real.log (∫ a, Real.exp (E a) ∂η) - Real.log (∫ a, Real.exp (E' k a) ∂η)) 0 ^ 2 ≤
      V := by
  have hexp {F : α → ℝ} (hF : Measurable F) (hb : ∃ C, ∀ a, |F a| ≤ C) :
      Integrable (fun a => Real.exp (F a)) η := by
    obtain ⟨C, hC⟩ := hb
    refine .of_bound hF.exp.aestronglyMeasurable (Real.exp C) (ae_of_all _ fun a => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (hC a))
  have := isProbabilityMeasure_tilted (hexp hE hEb)
  have hint {F : α → ℝ} (hF : Measurable F) (hb : ∃ C, ∀ a, |F a| ≤ C) :
      Integrable F (η.tilted E) := by
    obtain ⟨C, hC⟩ := hb
    exact .of_bound hF.aestronglyMeasurable C (ae_of_all _ hC)
  refine (Finset.sum_le_sum fun k _ => ?_).trans
    (sum_sq_integral_le_of_forall_sum_sq_le (P := η.tilted E) hc hcV)
  have hci : Integrable (c k) (η.tilted E) := hint (hc k) ⟨√V, fun a => Real.abs_le_sqrt
    ((Finset.single_le_sum (f := fun j => c j a ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ k)).trans (hcV a))⟩
  have h1 := integral_tilted_le_log_integral_exp_add_sub_log_integral_exp (hexp hE hEb)
    (a := fun a => E' k a - E a) (by simpa only [add_sub_cancel] using hexp (hE' k) (hEb' k))
    ((hint (hE' k) (hEb' k)).sub (hint hE hEb))
  have h2 := integral_mono ((hint hE hEb).sub (hint (hE' k) (hEb' k))) hci (hd k)
  simp only [add_sub_cancel, Pi.sub_apply] at h1 h2
  rw [integral_sub (hint (hE' k) (hEb' k)) (hint hE hEb)] at h1
  rw [integral_sub (hint hE hEb) (hint (hE' k) (hEb' k))] at h2
  rw [← sq_abs (∫ a, c k a ∂η.tilted E)]
  refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (abs_nonneg _)) 2
  exact le_trans (by linarith) (le_abs_self _)

end Drop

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
  refine memLp_and_variance_pi_le_integral_of_sum_sq_max_le
    hE.exp.stronglyMeasurable.integral_prod_right'.measurable.log hV ?_
  filter_upwards [hd] with x hx
  filter_upwards [hx] with y hy
  exact sum_sq_max_log_integral_exp_sub_le (hEx x) (hEb x) (fun k => hEx _) (fun k => hEb _)
    (fun k => hc k x) hy (hcV x)

/-- **The moments of the free energy.** Under the conditions of
`memLp_and_variance_log_integral_exp_le_of_drop_le`, with the bound for the decrease of the energy
at all `x` and `y`, the free energy `F` satisfies `‖F - 𝔼 F‖_q ^ 2 ≤ 11 q² ‖V‖_{q / 2}` for all real
`q ≥ 2`. The function `V` need not be integrable. -/
theorem eLpNorm_log_integral_exp_sub_integral_sq_le_of_drop_le (hE : Measurable (uncurry E))
    (hEb : ∀ x, ∃ C, ∀ a, |E x a| ≤ C) (hc : ∀ k x, Measurable (c k x))
    (hV : AEMeasurable V (Measure.pi P))
    (hd : ∀ x y : ∀ k, X k, ∀ k a, E x a - E (update x k (y k)) a ≤ c k x a)
    (hcV : ∀ x a, ∑ k, c k x a ^ 2 ≤ V x) {q : ℝ} (hq : 2 ≤ q) :
    eLpNorm (fun x => Real.log (∫ a, Real.exp (E x a) ∂η) -
        ∫ y, Real.log (∫ a, Real.exp (E y a) ∂η) ∂Measure.pi P) (ENNReal.ofReal q)
        (Measure.pi P) ^ 2 ≤
      ENNReal.ofReal (11 * q ^ 2) * eLpNorm V (ENNReal.ofReal (q / 2)) (Measure.pi P) := by
  have hEx (x : ∀ k, X k) : Measurable (E x) := hE.comp measurable_prodMk_left
  exact eLpNorm_sub_integral_sq_le_of_sum_sq_max_le
    hE.exp.stronglyMeasurable.integral_prod_right'.measurable.log hV
    (fun x y => sum_sq_max_log_integral_exp_sub_le (hEx x) (hEb x) (fun k => hEx _)
      (fun k => hEb _) (fun k => hc k x) (hd x y) (hcV x)) hq

end ProbabilityTheory
