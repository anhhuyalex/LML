/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The variance of a bounded observable is integrable in the conjugate field

For a finite Gibbs family with weights `exp (d x + B b x)` the Gibbs mean `⟨b⟩_B` of the observable
`b` has derivative `⟨b²⟩_B - ⟨b⟩_B²` in `B` (`hasDerivAt_sum_exp_mul_div_sum_exp_add_mul` with
`g = b`).  If `|b| ≤ K`, the fundamental theorem of calculus therefore bounds the variance
integrated over any interval of fields by the oscillation of the mean:
`∫_{B₁}^{B₂} Var_B (b) dB = ⟨b⟩_{B₂} - ⟨b⟩_{B₁} ≤ 2 K`.  This is the concentration argument of
Krzakala--Zdeborová, Exercise 2.2 (2), for the magnetization of the random field Ising model.

* `integral_gibbs_variance_le`: the statement.
-/

@[expose] public section

open MeasureTheory intervalIntegral

/-- **The integrated variance in the conjugate field is at most twice the bound.** For weights
`exp (d x + B b x)` on a finite nonempty type with `|b| ≤ K`,
`∫_{B₁}^{B₂} (⟨b²⟩_B - ⟨b⟩_B²) dB ≤ 2 K`, where `⟨f⟩_B = ∑ exp (d + B b) f / ∑ exp (d + B b)`. -/
theorem integral_gibbs_variance_le {α : Type*} [Fintype α] [Nonempty α] (d b : α → ℝ) {K : ℝ}
    (hK : ∀ x, |b x| ≤ K) (B₁ B₂ : ℝ) :
    ∫ B in B₁..B₂, ((∑ x, Real.exp (d x + B * b x) * b x ^ 2) / ∑ x, Real.exp (d x + B * b x) -
      ((∑ x, Real.exp (d x + B * b x) * b x) / ∑ x, Real.exp (d x + B * b x)) ^ 2) ≤ 2 * K := by
  have hpos : ∀ B : ℝ, 0 < ∑ x, Real.exp (d x + B * b x) := fun B =>
    Finset.sum_pos (fun x _ => Real.exp_pos _) Finset.univ_nonempty
  have hderiv : ∀ B ∈ Set.uIcc B₁ B₂, HasDerivAt (fun r : ℝ => (∑ x, Real.exp (d x + r * b x) *
      b x) / ∑ x, Real.exp (d x + r * b x)) ((∑ x, Real.exp (d x + B * b x) * b x ^ 2) /
      ∑ x, Real.exp (d x + B * b x) - ((∑ x, Real.exp (d x + B * b x) * b x) /
        ∑ x, Real.exp (d x + B * b x)) ^ 2) B := fun B _ => by
    have := hasDerivAt_sum_exp_mul_div_sum_exp_add_mul d b b B
    convert this using 1
    simp only [sq]
  have hcont : Continuous fun B : ℝ => (∑ x, Real.exp (d x + B * b x) * b x ^ 2) /
      ∑ x, Real.exp (d x + B * b x) - ((∑ x, Real.exp (d x + B * b x) * b x) /
        ∑ x, Real.exp (d x + B * b x)) ^ 2 := by
    refine Continuous.sub (Continuous.div (by fun_prop) (by fun_prop) fun B => (hpos B).ne')
      (Continuous.pow (Continuous.div (by fun_prop) (by fun_prop) fun B => (hpos B).ne') 2)
  rw [integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hm : ∀ B : ℝ, |(∑ x, Real.exp (d x + B * b x) * b x) / ∑ x, Real.exp (d x + B * b x)| ≤
      K := fun B => by
    rw [abs_div, abs_of_pos (hpos B), div_le_iff₀ (hpos B)]
    calc |∑ x, Real.exp (d x + B * b x) * b x| ≤ ∑ x, |Real.exp (d x + B * b x) * b x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x, Real.exp (d x + B * b x) * K := Finset.sum_le_sum fun x _ => by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left (hK x) (Real.exp_pos _).le
      _ = K * ∑ x, Real.exp (d x + B * b x) := by rw [← Finset.sum_mul, mul_comm]
  linarith [(abs_le.1 (hm B₂)).2, (abs_le.1 (hm B₁)).1]
