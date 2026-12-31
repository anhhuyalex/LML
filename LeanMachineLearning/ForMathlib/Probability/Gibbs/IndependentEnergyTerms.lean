/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpTilt
import LeanMachineLearning.ForMathlib.MeasureTheory.ConditionalExpectation.EfronStein
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.JensenLog
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogSumExpShift
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.ReplicaIntegrateOut
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.SplitDifference
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FreshFactorProduct
import LeanMachineLearning.ForMathlib.Probability.Moments.ConvexDerivative.ConvexFunctionalApproximation
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogIntegralExp
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import TauCeti.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp

/-!
# The free energy of a sum of independent random energy terms

Let `x a` be independent random points and let `g a s (x a)` be the energy that the point `x a`
gives to the configuration `s` of a finite set. The free energy is
`log ∑ s, exp (h s + ∑ a, g a s (x a))`, where `h` is deterministic. Examples are the perceptron
(the `x a` are the patterns) and other models with independent constraints.

## Main results

* `MeasureTheory.integral_sq_log_sum_exp_sub_le`: the variance of the free energy is at most the sum
  of the exponential moments `C a ≥ 𝔼 exp |g a s (x a)|`. The terms `g` need not be bounded.
* `MeasureTheory.variance_log_sum_exp_add_sum_le_sum_sq`: if `|g a s t| ≤ C a`, the variance is at
  most `∑ a, C a ^ 2`. `MeasureTheory.variance_log_sum_exp_add_sum_le_of_abs_le` is the case of a
  constant bound `C`, with the value `C² |ι|`.
* `MeasureTheory.tendsto_integral_sq_mul_log_sum_exp_sub_of_abs_le`,
  `MeasureTheory.tendsto_integral_abs_mul_log_sum_exp_sub_of_abs_le`: for bounded terms, convergence
  of the mean free energies implies convergence in mean square and in `L¹`.
* `MeasureTheory.integral_log_sum_exp_mem_Icc`: if the mean and the exponential moment of
  `g a s (x a)` do not depend on `s`, then the mean free energy lies between the values that
  correspond to these two numbers.
* `MeasureTheory.integrable_and_integral_integral_log_sum_exp_retained_le`: a lower bound for the
  mean free energy. The terms of a finite set are kept, and all others are replaced by smaller
  bounded terms.
* `MeasureTheory.integrable_and_integral_sum_gibbsWeight_erase_mul_le`: the mean of a Gibbs average
  of a function of `x a`, for weights that do not depend on `x a`.
* `MeasureTheory.integrable_and_integral_abs_log_sum_exp_sub_le`: the replacement of the energy
  terms one at a time, for any bound of the effect of one term.
* `MeasureTheory.abs_integral_log_sum_exp_sub_le_of_integral_abs_sub_le`: the mean free energy of
  bounded terms is continuous in `L¹`, with a constant that depends only on the bound.
* `MeasureTheory.integral_log_sum_exp_comp_mem_Icc`: the same for terms `u (φ s x)`, where the law
  of `φ s x` does not depend on `s`.
* `MeasureTheory.eventually_forall_abs_integral_log_sum_exp_sub_le`: let the terms be `f (φ s x)`,
  where `φ s x` has a law `ν` that does not depend on `s`. If `f n → f` almost everywhere for `ν`,
  with a dominating function that has exponential moments, then the mean free energies for `f n`
  converge to the one for `f`, with an error at most `ε` per term, uniformly in the set of
  configurations, the number of terms, and the maps `φ`.

The last theorem is the argument by which the free energy of the perceptron is reduced to smooth
functions; it uses convexity in `f` in place of a bound for a density.

## References

* [S. Boucheron, G. Lugosi, P. Massart, *Concentration inequalities*], Section 3.1.
* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 8.1.
-/

@[expose] public section

open Finset Filter Topology ProbabilityTheory

namespace MeasureTheory

variable {S : Type*} [Fintype S] [Nonempty S]

/-- **The effect of one more energy term on a log-partition function:** the square of the change
is at most the Gibbs average of `exp |v|`. -/
theorem sq_log_sum_exp_add_sub_le (u v : S → ℝ) :
    (Real.log (∑ s, Real.exp (u s + v s)) - Real.log (∑ s, Real.exp (u s))) ^ 2 ≤
      ∑ s, Real.exp (u s) / (∑ t, Real.exp (u t)) * Real.exp |v s| := by
  have hZ : 0 < ∑ s, Real.exp (u s) := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  have hZv : 0 < ∑ s, Real.exp (u s + v s) := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  set y := ∑ s, Real.exp (u s) / (∑ t, Real.exp (u t)) * Real.exp |v s| with hy
  have hy' : y * ∑ s, Real.exp (u s) = ∑ s, Real.exp (u s) * Real.exp |v s| := by
    rw [hy, sum_mul]
    exact sum_congr rfl fun s _ => by field_simp
  have h1 : 1 ≤ y := by
    refine le_of_mul_le_mul_right ?_ hZ
    rw [hy', one_mul]
    exact sum_le_sum fun s _ =>
      le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_exp (abs_nonneg _))
  have hy0 : 0 < y := one_pos.trans_le h1
  have hup : Real.log (∑ s, Real.exp (u s + v s)) - Real.log (∑ s, Real.exp (u s)) ≤
      Real.log y := by
    rw [sub_le_iff_le_add, ← Real.log_mul hy0.ne' hZ.ne', hy']
    exact Real.log_le_log hZv (sum_le_sum fun s _ => by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith [le_abs_self (v s)]))
  -- by the inequality of Cauchy and Schwarz, `Z² ≤ (∑ exp (u + v)) * ∑ exp (u - v)`
  have hlow : -Real.log y ≤
      Real.log (∑ s, Real.exp (u s + v s)) - Real.log (∑ s, Real.exp (u s)) := by
    have hcs : (∑ s, Real.exp (u s)) ^ 2 ≤ (∑ s, Real.exp (u s + v s)) *
        (y * ∑ s, Real.exp (u s)) := by
      refine (sum_sq_le_sum_mul_sum_of_sq_le_mul univ
        (f := fun s => Real.exp (u s + v s)) (g := fun s => Real.exp (u s - v s))
        (fun _ _ => (Real.exp_pos _).le) (fun _ _ => (Real.exp_pos _).le) fun s _ => by
          rw [← Real.exp_add, sq, ← Real.exp_add]
          exact (congrArg _ (by ring)).le).trans ?_
      rw [hy']
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => ?_) hZv.le
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith [neg_abs_le (v s)])
    have hZy : ∑ s, Real.exp (u s) ≤ (∑ s, Real.exp (u s + v s)) * y := by
      refine le_of_mul_le_mul_right ?_ hZ
      linarith
    have := Real.log_le_log hZ hZy
    rw [Real.log_mul hZv.ne' hy0.ne'] at this
    linarith
  have hl0 : 0 ≤ Real.log y := Real.log_nonneg h1
  calc (Real.log (∑ s, Real.exp (u s + v s)) - Real.log (∑ s, Real.exp (u s))) ^ 2
      ≤ Real.log y ^ 2 := sq_le_sq' hlow hup
    _ ≤ Real.exp (Real.log y / 2) ^ 2 := by
        refine pow_le_pow_left₀ hl0 ?_ 2
        have := Real.quadratic_le_exp_of_nonneg (div_nonneg hl0 zero_le_two)
        nlinarith [sq_nonneg (Real.log y / 2 - 1)]
    _ = y := by rw [← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) * (Real.log y / 2) = Real.log y by
        push_cast; ring, Real.exp_log hy0]

omit [Nonempty S] in
/-- The log-partition function of a random energy with coordinates in `L²` is in `L²`. -/
theorem memLp_two_log_sum_exp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {H : Ω → S → ℝ} (hH : ∀ s, MemLp (fun ω => H ω s) 2 μ) :
    MemLp (fun ω => Real.log (∑ s, Real.exp (H ω s))) 2 μ := by
  refine MemLp.mono' (g := fun ω => |Real.log (Fintype.card S)| + ∑ s, |H ω s|)
    ((memLp_const _).add (memLp_finsetSum _ fun s _ => (hH s).abs))
    (Finset.aemeasurable_fun_sum _ fun s _ =>
      (hH s).aestronglyMeasurable.aemeasurable.exp).log.aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  simpa using abs_log_sum_exp_le (fun _ : S => (0 : ℝ)) (H ω)

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ a, MeasurableSpace (X a)]
  {μ : ∀ a, Measure (X a)} [∀ a, IsProbabilityMeasure (μ a)] {g : ∀ a, S → X a → ℝ}

omit [Fintype S] [Nonempty S] in
/-- A random energy term with an exponential moment is in `L²`, also as a function of all points. -/
theorem memLp_two_comp_eval_of_integrable_exp_abs (hg : ∀ a s, Measurable (g a s))
    (hgi : ∀ a s, Integrable (fun t => Real.exp |g a s t|) (μ a)) (a : ι) (s : S) :
    MemLp (fun x : ∀ a, X a => g a s (x a)) 2 (Measure.pi μ) := by
  have h : MemLp (g a s) 2 (μ a) := by
    refine (memLp_two_iff_integrable_sq (hg a s).aestronglyMeasurable).2
      (((hgi a s).const_mul 2).mono' ((hg a s).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun t => ?_))
    have := Real.quadratic_le_exp_of_nonneg (abs_nonneg (g a s t))
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    linarith [abs_nonneg (g a s t)]
  exact h.comp_measurePreserving (measurePreserving_eval μ a)

/-- **The cavity average of a function of one coordinate.** Take the Gibbs weights of the energy
`h s + ∑ b ≠ a, g b s (x b)`, which do not depend on the coordinate `x a`. If `φ s ≥ 0` has a mean
of at most `C` under the law of `x a` for all `s`, then the mean of the Gibbs average of
`φ s (x a)` is at most `C`. -/
theorem integrable_and_integral_sum_gibbsWeight_erase_mul_le [DecidableEq ι]
    (hg : ∀ a s, Measurable (g a s))
    (h : S → ℝ) (a : ι) {φ : S → X a → ℝ} (hφ0 : ∀ s t, 0 ≤ φ s t)
    (hφ : ∀ s, Integrable (φ s) (μ a)) {C : ℝ} (hC : ∀ s, ∫ t, φ s t ∂μ a ≤ C) :
    Integrable (fun x : ∀ a, X a => ∑ s, Real.exp (h s + ∑ b ∈ univ.erase a, g b s (x b)) /
      (∑ t, Real.exp (h t + ∑ b ∈ univ.erase a, g b t (x b))) * φ s (x a)) (Measure.pi μ) ∧
    ∫ x : ∀ a, X a, ∑ s, Real.exp (h s + ∑ b ∈ univ.erase a, g b s (x b)) /
      (∑ t, Real.exp (h t + ∑ b ∈ univ.erase a, g b t (x b))) * φ s (x a) ∂Measure.pi μ ≤ C := by
  let u : (∀ a, X a) → S → ℝ := fun x s => h s + ∑ b ∈ univ.erase a, g b s (x b)
  let w : S → (∀ a, X a) → ℝ := fun s x => Real.exp (u x s) / ∑ t, Real.exp (u x t)
  have hum : ∀ s, Measurable fun x => u x s := fun s => measurable_const.add
    (Finset.measurable_fun_sum _ fun b _ => (hg b s).comp (measurable_pi_apply b))
  have hwm : ∀ s, Measurable (w s) := fun s =>
    (hum s).exp.div (Finset.measurable_fun_sum _ fun t _ => (hum t).exp)
  have hZ : ∀ x, 0 < ∑ t, Real.exp (u x t) := fun x =>
    sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  have hw0 : ∀ s x, 0 ≤ w s x := fun s x => div_nonneg (Real.exp_pos _).le (hZ x).le
  have hw1 : ∀ x, ∑ s, w s x = 1 := fun x => by
    rw [← sum_div, div_self (hZ x).ne']
  have hwle : ∀ s x, w s x ≤ 1 := fun s x =>
    (single_le_sum (fun s _ => hw0 s x) (mem_univ s)).trans_eq (hw1 x)
  have hφ' : ∀ s, Integrable (fun x : ∀ a, X a => φ s (x a)) (Measure.pi μ) :=
    fun s => (measurePreserving_eval μ a).integrable_comp_of_integrable (hφ s)
  have hint : Integrable (fun x : ∀ a, X a => ∑ s, w s x * φ s (x a)) (Measure.pi μ) :=
    integrable_finsetSum _ fun s _ => (hφ' s).mono'
      ((hwm s).aestronglyMeasurable.mul (hφ' s).aestronglyMeasurable)
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (hw0 s x) (hφ0 _ _))]
        exact mul_le_of_le_one_left (hφ0 _ _) (hwle s x))
  refine ⟨hint, ?_⟩
  calc ∫ x : ∀ a, X a, ∑ s, w s x * φ s (x a) ∂Measure.pi μ
      = ∫ x, ∫ t, ∑ s, w s x * φ s t ∂μ a ∂Measure.pi μ :=
        integral_pi_integrate_out_coordinate μ a (fun x t => ∑ s, w s x * φ s t)
          (fun x y t => by
            have : ∀ s, u (Function.update x a y) s = u x s := fun s => by
              simp only [u]
              exact congrArg _ (sum_congr rfl fun b hb => by
                rw [Function.update_of_ne (ne_of_mem_erase hb)])
            simp only [w, this]) hint
    _ ≤ ∫ _, C ∂Measure.pi μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => integral_nonneg fun t =>
          sum_nonneg fun s _ => mul_nonneg (hw0 s x) (hφ0 _ _)) (integrable_const _)
          (ae_of_all _ fun x => ?_)
        dsimp only
        rw [integral_finsetSum _ fun s _ => (hφ s).const_mul _]
        simp only [integral_const_mul]
        calc ∑ s, w s x * ∫ t, φ s t ∂μ a ≤ ∑ s, w s x * C :=
              sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hC s) (hw0 s x)
          _ = C := by rw [← sum_mul, hw1, one_mul]
    _ = C := by simp

/-- **The variance of the free energy of independent energy terms.** Let `x a` be independent random
points, and let `𝔼 exp |g a s (x a)| ≤ C a` for all configurations `s`. Then the variance of
`log ∑ s, exp (h s + ∑ a, g a s (x a))` is at most `∑ a, C a`. This is the inequality of Efron and
Stein, with the free energy without the term `a` as the comparison for the point `x a`. -/
theorem integral_sq_log_sum_exp_sub_le (hg : ∀ a s, Measurable (g a s))
    (hgi : ∀ a s, Integrable (fun t => Real.exp |g a s t|) (μ a)) {C : ι → ℝ}
    (hC : ∀ a s, ∫ t, Real.exp |g a s t| ∂μ a ≤ C a) (h : S → ℝ) {φ : (∀ a, X a) → ℝ}
    (hφ : ∀ x, φ x = Real.log (∑ s, Real.exp (h s + ∑ a, g a s (x a)))) :
    MemLp φ 2 (Measure.pi μ) ∧
    ∫ x, (φ x - ∫ y, φ y ∂Measure.pi μ) ^ 2 ∂Measure.pi μ ≤ ∑ a, C a := by
  classical
  have hL2 := memLp_two_comp_eval_of_integrable_exp_abs hg hgi
  let u : ι → (∀ a, X a) → S → ℝ := fun a x s => h s + ∑ b ∈ univ.erase a, g b s (x b)
  have hadd : ∀ a x s, h s + ∑ b, g b s (x b) = u a x s + g a s (x a) := fun a x s => by
    rw [← add_sum_erase _ _ (mem_univ a)]
    ring
  have hφ2 : MemLp φ 2 (Measure.pi μ) := by
    simp only [funext hφ]
    exact memLp_two_log_sum_exp fun s =>
      (memLp_const _).add (memLp_finsetSum _ fun a _ => hL2 a s)
  refine ⟨hφ2, (integral_sq_sub_integral_le_sum_of_update_eq μ hφ2
    (ψ := fun a x => Real.log (∑ s, Real.exp (u a x s))) (fun a => memLp_two_log_sum_exp fun s =>
      (memLp_const _).add (memLp_finsetSum _ fun b _ => hL2 b s)) fun a x t => ?_).trans
        (sum_le_sum fun a _ => ?_)⟩
  · have h1 s : u a (Function.update x a t) s = u a x s := congrArg (h s + ·) <|
      sum_congr rfl fun b hb => by rw [Function.update_of_ne (ne_of_mem_erase hb)]
    simp only [h1]
  obtain ⟨hint, hle⟩ := integrable_and_integral_sum_gibbsWeight_erase_mul_le (μ := μ) hg h a
    (fun s t => (Real.exp_pos |g a s t|).le) (hgi a) (hC a)
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) hint
    (ae_of_all _ fun x => ?_)).trans hle
  simp only [hφ, hadd a]
  exact sq_log_sum_exp_add_sub_le (u a x) fun s => g a s (x a)

/-- **The variance of the free energy of bounded independent energy terms.** If `|g a s t| ≤ C a`,
then `Var[log ∑ s, exp (h s + ∑ a, g a s (x a))] ≤ ∑ a, C a ^ 2`. The comparison for the point `x a`
is the free energy without the term `a`, which differs by at most `C a`
(`variance_pi_le_sum_sq_of_abs_sub_le`). -/
theorem variance_log_sum_exp_add_sum_le_sum_sq (hg : ∀ a s, Measurable (g a s)) {C : ι → ℝ}
    (hC : ∀ a s t, |g a s t| ≤ C a) (h : S → ℝ) :
    Var[fun x : ∀ a, X a => Real.log (∑ s, Real.exp (h s + ∑ a, g a s (x a))); Measure.pi μ] ≤
      ∑ a, C a ^ 2 := by
  classical
  have hlse : ∀ T : Finset ι, Measurable fun x : ∀ a, X a =>
      Real.log (∑ s, Real.exp (h s + ∑ b ∈ T, g b s (x b))) := fun T =>
    Real.measurable_log.comp (Finset.measurable_sum _ fun s _ => (measurable_const.add
      (Finset.measurable_sum _ fun b _ => (hg b s).comp (measurable_pi_apply b))).exp)
  refine variance_pi_le_sum_sq_of_abs_sub_le μ (by simpa using hlse univ)
    (ψ := fun a x => Real.log (∑ s, Real.exp (h s + ∑ b ∈ univ.erase a, g b s (x b))))
    (fun a => hlse _) (fun a x y => ?_) (c := C) (fun a x => ?_)
  · congr 1
    refine sum_congr rfl fun s _ => congrArg _ (congrArg _ (sum_congr rfl fun b hb => ?_))
    rw [Function.update_of_ne (ne_of_mem_erase hb)]
  · simpa only [← add_sum_erase _ _ (mem_univ a), add_zero, add_sub_cancel_left] using
      abs_log_sum_exp_sub_le_of_forall (fun _ => 0)
        (fun s => h s + ∑ b, g b s (x b)) (fun s => h s + ∑ b ∈ univ.erase a, g b s (x b))
        fun s => by
          rw [← add_sum_erase _ _ (mem_univ a)]
          simpa [add_sub_cancel_left, ← add_assoc, add_comm, add_left_comm] using hC a s (x a)

/-- `variance_log_sum_exp_add_sum_le_sum_sq` with a constant bound: if `|g a s t| ≤ C`, then
`Var[log ∑ s, exp (h s + ∑ a, g a s (x a))] ≤ C² |ι|`. -/
theorem variance_log_sum_exp_add_sum_le_of_abs_le (hg : ∀ a s, Measurable (g a s)) {C : ℝ}
    (hC : ∀ a s t, |g a s t| ≤ C) (h : S → ℝ) :
    Var[fun x : ∀ a, X a => Real.log (∑ s, Real.exp (h s + ∑ a, g a s (x a))); Measure.pi μ] ≤
      C ^ 2 * Fintype.card ι :=
  (variance_log_sum_exp_add_sum_le_sum_sq hg hC h).trans_eq (by simp [mul_comm])

omit [Nonempty S] in
/-- The free energy of bounded independent energy terms is square integrable. -/
theorem memLp_two_log_sum_exp_add_sum_of_abs_le (hg : ∀ a s, Measurable (g a s)) {C : ℝ}
    (hC : ∀ a s t, |g a s t| ≤ C) (h : S → ℝ) :
    MemLp (fun x : ∀ a, X a => Real.log (∑ s, Real.exp (h s + ∑ a, g a s (x a)))) 2
      (Measure.pi μ) :=
  memLp_two_log_sum_exp fun s => (memLp_const _).add (memLp_finsetSum univ fun a _ =>
    .of_bound ((hg a s).comp (measurable_pi_apply a)).aestronglyMeasurable C
      (ae_of_all _ fun _ => hC a s _))

/-- **Keeping the energy terms of a finite set.** Let `g ≤ f` and `g ≤ K`. Keep the terms `f a` for
`a ∈ A`, and add the terms `g a` for all `a`, at an independent copy `y` of the points. Then the
mean free energy is at most the one for all terms `f a`, plus `K` for every element of `A`. The mean
over `y` is an integrable function of `x`. -/
theorem integrable_and_integral_integral_log_sum_exp_retained_le (A : Finset ι)
    {f : ∀ a, S → X a → ℝ} (hf : ∀ a s, Integrable (f a s) (μ a))
    (hg : ∀ a s, Integrable (g a s) (μ a)) (hgf : ∀ a s t, g a s t ≤ f a s t) {K : ℝ}
    (hK : ∀ a s t, g a s t ≤ K) (h : S → ℝ) :
    Integrable (fun x => ∫ y, Real.log (∑ s, Real.exp (h s +
      (∑ a ∈ A, f a s (x a) + ∑ a, g a s (y a)))) ∂Measure.pi μ) (Measure.pi μ) ∧
    ∫ x, ∫ y, Real.log (∑ s, Real.exp (h s + (∑ a ∈ A, f a s (x a) + ∑ a, g a s (y a))))
        ∂Measure.pi μ ∂Measure.pi μ ≤
      ∫ x, Real.log (∑ s, Real.exp (h s + ∑ a, f a s (x a))) ∂Measure.pi μ + A.card * K := by
  classical
  have hE {u : ∀ a, S → X a → ℝ} (hu : ∀ a s, Integrable (u a s) (μ a)) (T : Finset ι) (s : S) :
      Integrable (fun x : ∀ a, X a => ∑ a ∈ T, u a s (x a)) (Measure.pi μ) :=
    integrable_finsetSum _ fun a _ =>
      (measurePreserving_eval μ a).integrable_comp_of_integrable (hu a s)
  have hF : Integrable (fun x => Real.log (∑ s, Real.exp (h s + ∑ a, f a s (x a))))
      (Measure.pi μ) := integrable_log_sum_exp fun s => (integrable_const _).add (hE hf _ s)
  have hL : Integrable (fun p : (∀ a, X a) × (∀ a, X a) => Real.log (∑ s, Real.exp (h s +
      (∑ a ∈ A, f a s (p.2 a) + ∑ a, g a s (p.1 a))))) ((Measure.pi μ).prod (Measure.pi μ)) :=
    integrable_log_sum_exp fun s => (integrable_const _).add
      (((hE hf A s).comp_snd _).add ((hE hg univ s).comp_fst _))
  have hmp := TauCeti.measurePreserving_piecewise μ (A : Set ι)
  refine ⟨hL.integral_prod_right, ?_⟩
  rw [← integral_prod_symm _ hL,
    ← hmp.integral_comp_of_aestronglyMeasurable hF.aestronglyMeasurable]
  refine integral_log_sum_exp_le_add_of_injective (E := fun (p : (∀ a, X a) × (∀ a, X a)) s =>
      h s + (∑ a ∈ A, f a s (p.2 a) + ∑ a, g a s (p.1 a)))
    (H := fun p s => h s + ∑ a, f a s ((A : Set ι).piecewise p.2 p.1 a))
    (fun s => (integrable_const _).add (((hE hf A s).comp_snd _).add ((hE hg univ s).comp_fst _)))
    (fun s => (integrable_const _).add (hmp.integrable_comp_of_integrable (hE hf univ s)))
    Function.injective_id fun p s => ?_
  have h1 : ∑ a ∈ A, f a s ((A : Set ι).piecewise p.2 p.1 a) = ∑ a ∈ A, f a s (p.2 a) :=
    sum_congr rfl fun a ha => by rw [Set.piecewise_eq_of_mem _ _ _ (mem_coe.2 ha)]
  have h2 : ∑ a ∈ Aᶜ, g a s (p.1 a) ≤ ∑ a ∈ Aᶜ, f a s ((A : Set ι).piecewise p.2 p.1 a) :=
    sum_le_sum fun a ha => by
      rw [Set.piecewise_eq_of_notMem _ _ _ (mt mem_coe.1 (mem_compl.1 ha))]
      exact hgf a s _
  have h3 : ∑ a ∈ A, g a s (p.1 a) ≤ A.card * K :=
    (sum_le_card_nsmul _ _ K fun a _ => hK a s _).trans_eq (nsmul_eq_mul _ _)
  rw [id_eq, ← sum_add_sum_compl A fun a => f a s _, ← sum_add_sum_compl A fun a => g a s _]
  linarith

/-- **The mean free energy of independent energy terms lies between the mean and the exponential
moment of the terms.** If `𝔼 g a s (x a) = m a` and `𝔼 exp (g a s (x a)) = K a` for all `s`, then
`Z₀ + ∑ m a ≤ 𝔼 log ∑ s, exp (h s + ∑ a, g a s (x a)) ≤ Z₀ + ∑ log (K a)`, where
`Z₀ = log ∑ s, exp (h s)`. -/
theorem integral_log_sum_exp_mem_Icc (hgi : ∀ a s, Integrable (g a s) (μ a))
    (hge : ∀ a s, Integrable (fun t => Real.exp (g a s t)) (μ a)) {m K : ι → ℝ}
    (hm : ∀ a s, ∫ t, g a s t ∂μ a = m a) (hK : ∀ a s, ∫ t, Real.exp (g a s t) ∂μ a = K a)
    (h : S → ℝ) :
    ∫ x, Real.log (∑ s, Real.exp (h s + ∑ a, g a s (x a))) ∂Measure.pi μ ∈
      Set.Icc (Real.log (∑ s, Real.exp (h s)) + ∑ a, m a)
        (Real.log (∑ s, Real.exp (h s)) + ∑ a, Real.log (K a)) := by
  have hZ : 0 < ∑ s, Real.exp (h s) := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  have hi : ∀ a s, Integrable (fun x : ∀ a, X a => g a s (x a)) (Measure.pi μ) := fun a s =>
    (measurePreserving_eval μ a).integrable_comp_of_integrable (hgi a s)
  have hF : Integrable (fun x => Real.log (∑ s, Real.exp (h s + ∑ a, g a s (x a))))
      (Measure.pi μ) := integrable_log_sum_exp fun s =>
    (integrable_const _).add (integrable_finsetSum _ fun a _ => hi a s)
  constructor
  · have hs : ∀ s, ∫ x : ∀ a, X a, (h s + ∑ a, g a s (x a)) ∂Measure.pi μ = h s + ∑ a, m a :=
      fun s => by
        rw [integral_add (integrable_const _) (integrable_finsetSum _ fun a _ => hi a s),
          integral_finsetSum _ fun a _ => hi a s]
        simp [integral_comp_eval (hgi _ s).aestronglyMeasurable, hm]
    refine le_trans (le_of_eq ?_) (log_sum_exp_integral_le fun s =>
      (integrable_const _).add (integrable_finsetSum _ fun a _ => hi a s))
    simp only [hs, Real.exp_add, ← sum_mul]
    rw [Real.log_mul hZ.ne' (Real.exp_pos _).ne', Real.log_exp]
  · have he : ∀ s, Integrable (fun x : ∀ a, X a => Real.exp (h s + ∑ a, g a s (x a)))
        (Measure.pi μ) := fun s => by
      simp only [Real.exp_add, Real.exp_sum]
      exact (Integrable.fintype_prod_dep fun a => hge a s).const_mul _
    have hK0 : ∀ a, 0 < K a := fun a => by
      obtain ⟨s⟩ := ‹Nonempty S›
      rw [← hK a s]
      exact integral_exp_pos (hge a s)
    refine (integral_log_le_log_integral (fun x => sum_pos (fun _ _ => Real.exp_pos _)
      univ_nonempty) (integrable_finsetSum _ fun s _ => he s) hF).trans_eq ?_
    rw [integral_finsetSum _ fun s _ => he s]
    have hP : ∀ s, ∫ x : ∀ a, X a, ∏ a, Real.exp (g a s (x a)) ∂Measure.pi μ = ∏ a, K a :=
      fun s => by
        rw [integral_fintype_prod_eq_prod fun a t => Real.exp (g a s t)]
        exact prod_congr rfl fun a _ => hK a s
    simp only [Real.exp_add, Real.exp_sum, integral_const_mul, hP, ← sum_mul]
    rw [Real.log_mul hZ.ne' (prod_pos fun a _ => hK0 a).ne',
      Real.log_prod fun a _ => (hK0 a).ne']

/-- **Replacement of independent energy terms, one at a time.** Let the energy terms `g a` be
replaced by `g' a`. Suppose that for every probability measure `P` on the configurations and every
point `t` the values of `log ∫ exp (g a s t) dP(s)` and `log ∫ exp (g' a s t) dP(s)` differ by at
most `∫ φ a s t dP(s)`, where `φ a s (x a)` has a mean of at most `δ a` for all `s`. Then the free
energies differ in mean by at most `∑ δ a`. The number of configurations does not enter. -/
theorem integrable_and_integral_abs_log_sum_exp_sub_le [MeasurableSpace S]
    [MeasurableSingletonClass S] {g' : ∀ a, S → X a → ℝ} (hg : ∀ a s, Measurable (g a s))
    (hg' : ∀ a s, Measurable (g' a s)) {φ : ∀ a, S → X a → ℝ} (hφ0 : ∀ a s t, 0 ≤ φ a s t)
    (hφ : ∀ a s, Integrable (φ a s) (μ a))
    {δ : ι → ℝ} (hδ : ∀ a s, ∫ t, φ a s t ∂μ a ≤ δ a)
    (hrep : ∀ a t (P : Measure S) [IsProbabilityMeasure P],
      |Real.log (∫ s, Real.exp (g' a s t) ∂P) - Real.log (∫ s, Real.exp (g a s t) ∂P)| ≤
        ∫ s, φ a s t ∂P) (h : S → ℝ) :
    Integrable (fun x : ∀ a, X a => Real.log (∑ s, Real.exp (h s + ∑ a, g' a s (x a))) -
        Real.log (∑ s, Real.exp (h s + ∑ a, g a s (x a)))) (Measure.pi μ) ∧
      ∫ x : ∀ a, X a, |Real.log (∑ s, Real.exp (h s + ∑ a, g' a s (x a))) -
        Real.log (∑ s, Real.exp (h s + ∑ a, g a s (x a)))| ∂Measure.pi μ ≤ ∑ a, δ a := by
  classical
  -- the energy terms with an index in `A` are replaced
  suffices H : ∀ A : Finset ι, ∃ Ψ : (∀ a, X a) → ℝ, Integrable Ψ (Measure.pi μ) ∧
      (∀ x, |Real.log (∑ s, Real.exp (h s + ∑ a, A.piecewise g' g a s (x a))) -
        Real.log (∑ s, Real.exp (h s + ∑ a, g a s (x a)))| ≤ Ψ x) ∧
      ∫ x, Ψ x ∂Measure.pi μ ≤ ∑ a ∈ A, δ a by
    obtain ⟨Ψ, hΨ, h1, h2⟩ := H univ
    simp only [piecewise_univ] at h1
    have hm : Measurable fun x : ∀ a, X a => Real.log (∑ s, Real.exp (h s + ∑ a, g' a s (x a))) -
        Real.log (∑ s, Real.exp (h s + ∑ a, g a s (x a))) := by fun_prop
    have hi := hΨ.mono' (f := fun x : ∀ a, X a => Real.log (∑ s, Real.exp (h s + ∑ a,
      g' a s (x a))) - Real.log (∑ s, Real.exp (h s + ∑ a, g a s (x a)))) hm.aestronglyMeasurable
        (ae_of_all _ h1)
    exact ⟨hi, (integral_mono hi.abs hΨ h1).trans h2⟩
  intro A
  induction A using Finset.induction_on with
  | empty => exact ⟨0, integrable_zero _ _ _, fun x => by simp, by simp⟩
  | insert a A ha ih =>
    obtain ⟨Ψ, hΨ, hΨ1, hΨ2⟩ := ih
    have hG (b : ι) (s : S) : Measurable (A.piecewise g' g b s) := by
      by_cases hb : b ∈ A <;> simp [hb, hg, hg']
    obtain ⟨h1, h2⟩ := integrable_and_integral_sum_gibbsWeight_erase_mul_le (μ := μ) hG h a (hφ0 a)
      (hφ a) (hδ a)
    refine ⟨_, h1.add hΨ, fun x => (abs_sub_le _ (Real.log (∑ s, Real.exp (h s +
      ∑ b, A.piecewise g' g b s (x b)))) _).trans (add_le_add ?_ (hΨ1 x)), ?_⟩
    · -- both energies are the same energy `u` plus one term
      set u : S → ℝ := fun s => h s + ∑ b ∈ univ.erase a, A.piecewise g' g b s (x b) with hu
      have e1 (s : S) : h s + ∑ b, A.piecewise g' g b s (x b) = u s + g a s (x a) := by
        rw [hu, ← sum_erase_add _ _ (mem_univ a), piecewise_eq_of_notMem _ _ _ ha, add_assoc]
      have e2 (s : S) : h s + ∑ b, (insert a A).piecewise g' g b s (x b) = u s + g' a s (x a) := by
        rw [hu, ← sum_erase_add _ _ (mem_univ a), piecewise_eq_of_mem _ _ _ (mem_insert_self a A),
          add_assoc]
        refine congrArg (h s + · ) (congrArg (· + _) (sum_congr rfl fun b hb => ?_))
        rw [piecewise_insert_of_ne _ _ _ (ne_of_mem_erase hb)]
      have hP : IsProbabilityMeasure ((Measure.count : Measure S).tilted u) :=
        isProbabilityMeasure_tilted .of_finite
      have hint (F : S → ℝ) : ∫ s, F s ∂(Measure.count : Measure S).tilted u =
          ∑ s, Real.exp (u s) / (∑ t, Real.exp (u t)) * F s := by
        rw [integral_tilted]
        simp only [integral_count, smul_eq_mul]
      have h3 := hrep a (x a) ((Measure.count : Measure S).tilted u)
      simp only [hint] at h3
      rw [← log_sum_exp_add_sub, ← log_sum_exp_add_sub, sub_sub_sub_cancel_right] at h3
      simpa only [e1, e2] using h3
    · rw [integral_add' h1 hΨ, sum_insert ha]
      exact add_le_add h2 hΨ2

/-- **The mean free energy of bounded independent energy terms is continuous in `L¹`.** If the terms
of two energies are bounded by `K` and `𝔼 |g a s (x a) - g' a s (x a)| ≤ δ a` for all `s`, then the
mean free energies differ by at most `exp (2 K) ∑ δ a`. The number of configurations does not
enter. -/
theorem abs_integral_log_sum_exp_sub_le_of_integral_abs_sub_le {g' : ∀ a, S → X a → ℝ}
    (hg : ∀ a s, Measurable (g a s)) (hg' : ∀ a s, Measurable (g' a s)) {K : ℝ}
    (hK : ∀ a s t, |g a s t| ≤ K) (hK' : ∀ a s t, |g' a s t| ≤ K) {δ : ι → ℝ}
    (hδ : ∀ a s, ∫ t, |g a s t - g' a s t| ∂μ a ≤ δ a) (h : S → ℝ) :
    |∫ x, Real.log (∑ s, Real.exp (h s + ∑ a, g a s (x a))) ∂Measure.pi μ -
      ∫ x, Real.log (∑ s, Real.exp (h s + ∑ a, g' a s (x a))) ∂Measure.pi μ| ≤
        Real.exp (2 * K) * ∑ a, δ a := by
  let _ : MeasurableSpace S := ⊤
  have hI {k : ∀ a, S → X a → ℝ} (hk : ∀ a s, Measurable (k a s)) (hkK : ∀ a s t, |k a s t| ≤ K) :
      Integrable (fun x : ∀ a, X a => Real.log (∑ s, Real.exp (h s + ∑ a, k a s (x a))))
        (Measure.pi μ) :=
    integrable_log_sum_exp fun s => (integrable_const _).add (integrable_finsetSum _ fun a _ =>
      .of_bound ((hk a s).comp (measurable_pi_apply a)).aestronglyMeasurable K
        (ae_of_all _ fun x => hkK a s (x a)))
  have hφ (a : ι) (s : S) : Integrable (fun t => |g' a s t - g a s t|) (μ a) :=
    (Integrable.of_bound ((hg' a s).sub (hg a s)).aestronglyMeasurable (K + K)
      (ae_of_all _ fun t => (abs_sub _ _).trans (add_le_add (hK' a s t) (hK a s t)))).abs
  have key := integrable_and_integral_abs_log_sum_exp_sub_le (μ := μ) hg' hg
    (φ := fun a s t => Real.exp (2 * K) * |g' a s t - g a s t|)
    (δ := fun a => Real.exp (2 * K) * δ a) (fun a s t => by positivity)
    (fun a s => (hφ a s).const_mul _) (fun a s => by
      rw [integral_const_mul]
      simpa only [abs_sub_comm] using mul_le_mul_of_nonneg_left (hδ a s) (Real.exp_pos (2 * K)).le)
    (fun a t P _ => by
      rw [integral_const_mul, abs_sub_comm]
      exact abs_log_integral_exp_sub_le_exp_mul_integral_abs_sub measurable_from_top.aemeasurable
        measurable_from_top.aemeasurable (ae_of_all _ fun s => hK' a s t)
        (ae_of_all _ fun s => hK a s t)) h
  rw [← integral_sub (hI hg hK) (hI hg' hK'), mul_sum]
  exact abs_integral_le_integral_abs.trans key.2

/-- **The mean free energy is convex in the energy.** If every energy `H v s` is a convex function
of a parameter `v`, then so is `𝔼 log ∑ s, exp (H v s)`. -/
theorem convexOn_integral_log_sum_exp {Ω V : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] [AddCommGroup V] [Module ℝ V] {D : Set V} (hD : Convex ℝ D)
    {H : V → Ω → S → ℝ} (hH : ∀ ω s, ConvexOn ℝ D fun v => H v ω s)
    (hi : ∀ v ∈ D, ∀ s, Integrable (fun ω => H v ω s) P) :
    ConvexOn ℝ D fun v => ∫ ω, Real.log (∑ s, Real.exp (H v ω s)) ∂P := by
  let _ : MeasurableSpace S := ⊤
  refine integral_convexOn_of_integrand_ae hD (ae_of_all _ fun ω => ?_) fun v hv =>
    integrable_log_sum_exp (hi v hv)
  have := convexOn_log_integral_exp (μ := (.count : Measure S)) hD (hH ω) fun _ _ => .of_finite
  simpa using this

section Approximation

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {J : Type*} {S ι X : J → Type*}
  [∀ j, Fintype (S j)] [∀ j, Nonempty (S j)] [∀ j, Fintype (ι j)] [∀ j, MeasurableSpace (X j)]
  {μ : ∀ j, Measure (X j)} [∀ j, IsProbabilityMeasure (μ j)] {φ : ∀ j, S j → X j → E}

/-- **Bounds for the mean free energy of identically distributed terms.** Let the energy of the
configuration `s` be `h s + ∑ a, u (φ s (x a))` for independent points `x a`, where `φ s (x a)` has
a law `ν` that does not depend on `s`. For `n` terms, the mean of `log ∑ s, exp (h s + …)` lies
between `Z₀ + n ∫ u ∂ν` and `Z₀ + n log ∫ exp u ∂ν`, where `Z₀ = log ∑ s, exp (h s)`. -/
theorem integral_log_sum_exp_comp_mem_Icc {S ι X : Type*} [Fintype S] [Nonempty S] [Fintype ι]
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {φ : S → X → E}
    (hφ : ∀ s, MeasurePreserving (φ s) μ ν) {u : E → ℝ} (hu : Integrable u ν)
    (hue : Integrable (fun x => Real.exp (u x)) ν) (h : S → ℝ) :
    ∫ x, Real.log (∑ s, Real.exp (h s + ∑ a, u (φ s (x a)))) ∂(Measure.pi fun _ : ι => μ) ∈
      Set.Icc (Real.log (∑ s, Real.exp (h s)) + Fintype.card ι * ∫ x, u x ∂ν)
        (Real.log (∑ s, Real.exp (h s)) +
          Fintype.card ι * Real.log (∫ x, Real.exp (u x) ∂ν)) := by
  have key := integral_log_sum_exp_mem_Icc (μ := fun _ : ι => μ) (g := fun _ s x => u (φ s x))
    (fun _ s => (hφ s).integrable_comp_of_integrable hu)
    (fun _ s => (hφ s).integrable_comp_of_integrable hue)
    (fun _ s => (hφ s).integral_comp_of_aestronglyMeasurable hu.1)
    (fun _ s => (hφ s).integral_comp_of_aestronglyMeasurable hue.1) h
  simpa only [sum_const, card_univ, nsmul_eq_mul] using key

/-- **Convergence of the mean free energy implies convergence in mean square,** for bounded
independent energy terms. The model may change with `j`: the configurations, the function `h j`, the
number `|ι j|` of terms, their laws and the terms themselves. If `r j ^ 2 * |ι j| → 0`, the terms
are at most `C` in absolute value, and `r j` times the mean free energies converge to `p`, then
`r j` times the free energies converge to `p` in mean square. -/
theorem tendsto_integral_sq_mul_log_sum_exp_sub_of_abs_le {l : Filter J} {X : ∀ j, ι j → Type*}
    [∀ j a, MeasurableSpace (X j a)] {μ : ∀ j a, Measure (X j a)}
    [∀ j a, IsProbabilityMeasure (μ j a)] {g : ∀ j a, S j → X j a → ℝ}
    (hg : ∀ j a s, Measurable (g j a s)) {C : ℝ} (hC : ∀ j a s t, |g j a s t| ≤ C)
    (h : ∀ j, S j → ℝ) {r : J → ℝ}
    (hr : Tendsto (fun j => r j ^ 2 * Fintype.card (ι j)) l (𝓝 0)) {p : ℝ}
    (hp : Tendsto (fun j => r j * ∫ x, Real.log (∑ s, Real.exp (h j s + ∑ a, g j a s (x a)))
      ∂Measure.pi (μ j)) l (𝓝 p)) :
    Tendsto (fun j => ∫ x, (r j * Real.log (∑ s, Real.exp (h j s + ∑ a, g j a s (x a))) - p) ^ 2
      ∂Measure.pi (μ j)) l (𝓝 0) :=
  tendsto_integral_sq_mul_sub_of_variance_le (.of_forall fun j =>
    ⟨memLp_two_log_sum_exp_add_sum_of_abs_le (hg j) (hC j) (h j),
      variance_log_sum_exp_add_sum_le_of_abs_le (hg j) (hC j) (h j)⟩) hp
    (by simpa [mul_left_comm] using hr.const_mul (C ^ 2))

/-- For bounded independent energy terms, convergence of the mean free energy implies convergence in
`L¹`. The conditions are those of `tendsto_integral_sq_mul_log_sum_exp_sub_of_abs_le`. -/
theorem tendsto_integral_abs_mul_log_sum_exp_sub_of_abs_le {l : Filter J} {X : ∀ j, ι j → Type*}
    [∀ j a, MeasurableSpace (X j a)] {μ : ∀ j a, Measure (X j a)}
    [∀ j a, IsProbabilityMeasure (μ j a)] {g : ∀ j a, S j → X j a → ℝ}
    (hg : ∀ j a s, Measurable (g j a s)) {C : ℝ} (hC : ∀ j a s t, |g j a s t| ≤ C)
    (h : ∀ j, S j → ℝ) {r : J → ℝ}
    (hr : Tendsto (fun j => r j ^ 2 * Fintype.card (ι j)) l (𝓝 0)) {p : ℝ}
    (hp : Tendsto (fun j => r j * ∫ x, Real.log (∑ s, Real.exp (h j s + ∑ a, g j a s (x a)))
      ∂Measure.pi (μ j)) l (𝓝 p)) :
    Tendsto (fun j => ∫ x, |r j * Real.log (∑ s, Real.exp (h j s + ∑ a, g j a s (x a))) - p|
      ∂Measure.pi (μ j)) l (𝓝 0) :=
  tendsto_integral_abs_of_tendsto_integral_sq (.of_forall fun j =>
    ((memLp_two_log_sum_exp_add_sum_of_abs_le (hg j) (hC j) (h j)).const_mul _).sub (memLp_const _))
    (tendsto_integral_sq_mul_log_sum_exp_sub_of_abs_le hg hC h hr hp)

/-- **The mean free energy depends continuously on the energy function, uniformly in the model.**
Let the energy of the configuration `s` be `h s + ∑ a, f (φ s (x a))` for independent points `x a`,
where `φ s (x a)` has a law `ν` that does not depend on `s`. Let `f n → f` almost everywhere for
`ν`, with `|f n| ≤ B`, where `exp (t * B)` is integrable for every `t`. Then the mean free energies
for `f n` converge to the one for `f` with an error of at most `ε` per term, uniformly over all sets
of configurations, numbers of terms, maps `φ` and functions `h`. -/
theorem eventually_forall_abs_integral_log_sum_exp_sub_le
    (hφ : ∀ j s, MeasurePreserving (φ j s) (μ j) ν) (h : ∀ j, S j → ℝ) {f : E → ℝ} {g : ℕ → E → ℝ}
    (hf : Measurable f) (hg : ∀ n, Measurable (g n)) {B : E → ℝ}
    (hgB : ∀ n, ∀ᵐ x ∂ν, |g n x| ≤ B x) (hB : ∀ t, Integrable (fun x => Real.exp (t * B x)) ν)
    (hlim : ∀ᵐ x ∂ν, Tendsto (fun n => g n x) atTop (𝓝 (f x))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ j,
      |∫ x, Real.log (∑ s, Real.exp (h j s + ∑ a, g n (φ j s (x a))))
          ∂(Measure.pi fun _ : ι j => μ j) -
        ∫ x, Real.log (∑ s, Real.exp (h j s + ∑ a, f (φ j s (x a))))
          ∂(Measure.pi fun _ : ι j => μ j)| ≤ ε * Fintype.card (ι j) := by
  cases isEmpty_or_nonempty J
  · exact .of_forall fun _ j => isEmptyElim j
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have : IsProbabilityMeasure ν := by
    rw [← (hφ j₀ (Classical.arbitrary _)).map_eq]
    infer_instance
  let Z : ∀ j, (E → ℝ) → ℝ := fun j u => ∫ x,
    Real.log (∑ s, Real.exp (h j s + ∑ a, u (φ j s (x a))))
    ∂(Measure.pi fun _ : ι j => μ j)
  let L : J → ℝ := fun j => Real.log (∑ s, Real.exp (h j s))
  have hZ : ∀ j, ∀ u ∈ measurableExpMoments ν, Z j u ∈ Set.Icc
      (L j + Fintype.card (ι j) * ∫ x, u x ∂ν)
      (L j + Fintype.card (ι j) * Real.log (∫ x, Real.exp (u x) ∂ν)) := fun j _ hu =>
    integral_log_sum_exp_comp_mem_Icc (hφ j) (integrable_of_mem_measurableExpMoments hu)
      (integrable_exp_of_mem_measurableExpMoments hu) (h j)
  have hc : ∀ j, ConvexOn ℝ (measurableExpMoments ν : Set (E → ℝ)) (Z j) := fun j => by
    refine convexOn_integral_log_sum_exp (Submodule.convex _) (fun x s => ?_) fun u hu s => ?_
    · refine ⟨Submodule.convex _, fun u _ v _ a b _ _ hab => le_of_eq ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
      linear_combination -h j s * hab
    · exact (integrable_const _).add (integrable_sum_comp_eval fun _ =>
        (hφ j s).integrable_comp_of_integrable (integrable_of_mem_measurableExpMoments hu))
  -- apply the approximation theorem to the mean free energy per term
  have key := eventually_forall_abs_sub_lt_of_convexOn_measurableExpMoments (μ := ν)
    (Φ := fun (j : {j // Nonempty (ι j)}) u => (Fintype.card (ι j.val) : ℝ)⁻¹ *
        (Z j.val u - L j.val))
    (fun j => ((hc j.val).add_const (-L j.val)).smul (by positivity))
    (fun ⟨j, hj⟩ u hu => by
      have : (0 : ℝ) < Fintype.card (ι j) := Nat.cast_pos.2 Fintype.card_pos
      rw [← div_eq_inv_mul, le_div_iff₀ this]
      linarith [(hZ j u hu).1])
    (fun ⟨j, hj⟩ u hu => by
      have : (0 : ℝ) < Fintype.card (ι j) := Nat.cast_pos.2 Fintype.card_pos
      rw [← div_eq_inv_mul, div_le_iff₀ this]
      linarith [(hZ j u hu).2]) hf hg hgB hB hlim hε
  filter_upwards [key] with n hn j
  rcases isEmpty_or_nonempty (ι j) with hj | hj
  · simp
  · have hcard : (0 : ℝ) < Fintype.card (ι j) := Nat.cast_pos.2 Fintype.card_pos
    have e (r a b c : ℝ) : r * (a - c) - r * (b - c) = r * (a - b) := by ring
    have := hn ⟨j, hj⟩
    rw [e, abs_mul, abs_of_pos (inv_pos.2 hcard), inv_mul_lt_iff₀ hcard] at this
    exact this.le.trans_eq (mul_comm _ _)

end Approximation

end MeasureTheory
