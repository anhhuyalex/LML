/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Polynomials in the hyperbolic tangent

Every iterated derivative of `x ↦ p (tanh x)`, where `p` is a polynomial, is again a polynomial in
`tanh x`, since `tanh' = 1 - tanh²`. It is therefore bounded.

## Main results

* `Real.contDiff_eval_tanh`: smoothness.
* `Real.exists_iteratedDeriv_eval_tanh_eq`: the shape of the derivatives.
* `Real.exists_abs_iteratedDeriv_eval_tanh_le`: a common bound for the derivatives up to a given
  order.
* `Real.exists_const_forall_iteratedDeriv_tanh_pow_le`: the case of `tanh` and `tanh²`.

`Real.exists_iteratedDeriv_succ_tanh_eq_mul_eval` in Tau Ceti is the more precise statement for
`tanh` itself, where the derivatives also have the factor `1 - tanh²`.
-/

public section

open Polynomial Set

namespace Real

/-- The derivative of a polynomial in `tanh`. -/
theorem hasDerivAt_eval_tanh (p : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun y => p.eval (tanh y)) ((derivative p * (1 - X ^ 2)).eval (tanh x)) x := by
  have h := (p.hasDerivAt (tanh x)).comp x (hasDerivAt_tanh_one_sub_sq x)
  simpa [Function.comp_def] using h

/-- A polynomial in `tanh` is smooth. -/
theorem contDiff_eval_tanh (p : ℝ[X]) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun x => p.eval (tanh x) := by
  have h := (contDiff_aeval p n).comp (contDiff_tanh (n := n))
  simpa [Function.comp_def] using h

/-- Every iterated derivative of a polynomial in `tanh` is a polynomial in `tanh`. -/
theorem exists_iteratedDeriv_eval_tanh_eq (p : ℝ[X]) (n : ℕ) :
    ∃ q : ℝ[X], iteratedDeriv n (fun x => p.eval (tanh x)) = fun x => q.eval (tanh x) := by
  induction n with
  | zero => exact ⟨p, iteratedDeriv_zero⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨derivative q * (1 - X ^ 2), by
      rw [iteratedDeriv_succ, hq]
      exact funext fun x => (hasDerivAt_eval_tanh q x).deriv⟩

/-- **The derivatives of a polynomial in `tanh` are bounded.** -/
theorem exists_abs_iteratedDeriv_eval_tanh_le (p : ℝ[X]) (n : ℕ) :
    ∃ K > 0, ∀ i ≤ n, ∀ x, |iteratedDeriv i (fun x => p.eval (tanh x)) x| ≤ K := by
  have h (i : ℕ) : ∃ K, ∀ x, |iteratedDeriv i (fun x => p.eval (tanh x)) x| ≤ K := by
    obtain ⟨q, hq⟩ := exists_iteratedDeriv_eval_tanh_eq p i
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (q.differentiable.continuous.continuousOn (s := Icc (-1 : ℝ) 1))
    exact ⟨K, fun x => by
      simpa [hq] using hK (tanh x) ⟨(neg_one_lt_tanh x).le, (tanh_lt_one x).le⟩⟩
  choose K hK using h
  refine ⟨∑ i ∈ Finset.range (n + 1), |K i| + 1, by positivity, fun i hi x => ?_⟩
  have h1 := Finset.single_le_sum (f := fun i => |K i|) (fun i _ => abs_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  linarith [hK i x, le_abs_self (K i)]

/-- **The first two powers of `tanh` have bounded derivatives**, with a common constant for the
derivatives up to the order `n`. -/
theorem exists_const_forall_iteratedDeriv_tanh_pow_le (n : ℕ) : ∃ K : ℝ, 0 < K ∧
    ∀ j, (j = 1 ∨ j = 2) → ContDiff ℝ n (fun y => tanh y ^ j) ∧
      ∀ i ≤ n, ∀ y, |iteratedDeriv i (fun y => tanh y ^ j) y| ≤ K := by
  have H (j : ℕ) : ∃ K : ℝ, 0 < K ∧ ContDiff ℝ n (fun y => tanh y ^ j) ∧
      ∀ i ≤ n, ∀ y, |iteratedDeriv i (fun y => tanh y ^ j) y| ≤ K := by
    obtain ⟨K, h₂, k₂⟩ := exists_abs_iteratedDeriv_eval_tanh_le (X ^ j) n
    have c₂ := contDiff_eval_tanh (X ^ j) (n := n)
    simp only [eval_pow, eval_X] at k₂ c₂
    exact ⟨K, h₂, c₂, k₂⟩
  obtain ⟨a₁, ha₁, c₁, b₁⟩ := H 1
  obtain ⟨a₂, ha₂, c₂, b₂⟩ := H 2
  refine ⟨a₁ + a₂, by positivity, ?_⟩
  rintro j (rfl | rfl)
  · exact ⟨c₁, fun i hi y => (b₁ i hi y).trans (by linarith)⟩
  · exact ⟨c₂, fun i hi y => (b₂ i hi y).trans (by linarith)⟩

end Real
