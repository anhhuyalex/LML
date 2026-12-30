/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.ExpNegUniformMoments
public import Mathlib.Analysis.Complex.ExponentialBounds
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.CoordinateAverageBound
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The uniform-cost weight law (Talagrand, Section 7.4)

In Talagrand's assignment problem the costs `c(i, j)` are i.i.d. uniform on `[0, 1]` and the
weights are `a(i, j) = exp (-βN c(i, j))`. With `γ = βN`, the law of one weight is the image of
the uniform law on `[0, 1]` under `x ↦ exp (-γ x)`. The estimates of Section 7.4 use only four
properties of this law:

* (W0) `0 < a ≤ 1` almost surely (`ProbabilityTheory.ae_map_exp_neg_mul`);
* (W1) `E a ≤ 1 / γ` (`ProbabilityTheory.integral_map_exp_neg_mul_le`);
* (W2) `E a² ≤ 1 / (2γ)` (`ProbabilityTheory.integral_sq_map_exp_neg_mul_le`);
* (W3) `E exp (-λ a) ≤ λ ^ (-1 / (2γ))` for `γ ≥ 1` and `λ ≥ 1`
  (`integral_exp_neg_mul_map_exp_neg_mul_le`, Lemma 7.4.9).

The moments (W0)–(W2) come from Lemma 7.4.2, (7.39)
(`ProbabilityTheory.integral_rpow_map_exp_neg_mul`) and are model-independent, so they live in
`ForMathlib/Probability/Distributions/ExpNegUniformMoments.lean`; this file keeps Lemma 7.4.9.

The file also records that almost every weight matrix and almost every weight vector has positive
entries (`ae_forall_forall_pos_weightMatrixLaw`, `ae_forall_pos_pi_weightLaw`).

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemmas 7.4.2 and 7.4.9.
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory

namespace SpinGlasses

/-- The first case of Lemma 7.4.9, `λ ≤ exp γ`: the weight `λ exp (-γ x)` is at least `1` on
`[0, log λ / γ]`. -/
private theorem integral_exp_neg_mul_exp_neg_le_of_log_le {γ l : ℝ} (hγ0 : 0 < γ) (hl : 1 ≤ l)
    (hsmall : log l ≤ γ) :
    ∫ x in (0 : ℝ)..1, exp (-(l * exp (-(γ * x)))) ≤ exp (-(log l / (2 * γ))) := by
  have hcont : Continuous fun x : ℝ => exp (-(l * exp (-(γ * x)))) := by fun_prop
  set s := log l / γ with hs
  have hs0 : 0 ≤ s := div_nonneg (log_nonneg hl) hγ0.le
  have hs1 : s ≤ 1 := (div_le_one hγ0).2 hsmall
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := s)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have h₁ : ∫ x in (0 : ℝ)..s, exp (-(l * exp (-(γ * x)))) ≤ s / 2 := by
    have := intervalIntegral.integral_mono_on hs0 (hcont.intervalIntegrable _ _)
      (intervalIntegrable_const (μ := volume) (c := (1 / 2 : ℝ))) fun x hx => ?_
    · simpa [div_eq_inv_mul, mul_comm] using this
    refine (exp_le_exp.2 (neg_le_neg ?_)).trans exp_neg_one_lt_half.le
    have : -(γ * x) ≥ -log l := by
      have := mul_le_mul_of_nonneg_left hx.2 hγ0.le
      rw [hs, mul_div_cancel₀ _ hγ0.ne'] at this; linarith
    calc (1 : ℝ) = l * exp (-log l) := by rw [exp_neg, exp_log (by linarith)]; field_simp
      _ ≤ l * exp (-(γ * x)) := by gcongr
  have h₂ : ∫ x in s..1, exp (-(l * exp (-(γ * x)))) ≤ 1 - s := by
    have := intervalIntegral.integral_mono_on hs1 (hcont.intervalIntegrable _ _)
      (intervalIntegrable_const (μ := volume) (c := (1 : ℝ))) fun x _ => ?_
    · simpa using this
    rw [exp_le_one_iff, neg_nonpos]; positivity
  calc _ ≤ s / 2 + (1 - s) := add_le_add h₁ h₂
    _ = 1 + (-(s / 2)) := by ring
    _ ≤ exp (-(s / 2)) := by linarith [add_one_le_exp (-(s / 2))]
    _ = exp (-(log l / (2 * γ))) := by rw [hs, div_div, mul_comm γ 2]

/-- The second case of Lemma 7.4.9, `λ ≥ exp γ`: the weight is at least
`λ exp (-γ) ≥ log λ / γ` on `[0, 1]`. -/
private theorem integral_exp_neg_mul_exp_neg_le_of_le_log {γ l : ℝ} (hγ : 1 ≤ γ) (hl : 1 ≤ l)
    (hlarge : γ ≤ log l) :
    ∫ x in (0 : ℝ)..1, exp (-(l * exp (-(γ * x)))) ≤ exp (-(log l / (2 * γ))) := by
  have hγ0 : 0 < γ := by linarith
  have hcont : Continuous fun x : ℝ => exp (-(l * exp (-(γ * x)))) := by fun_prop
  have hkey : log l / γ ≤ l * exp (-γ) := by
    have h1 : log l - γ + 1 ≤ exp (log l - γ) := by linarith [add_one_le_exp (log l - γ)]
    rw [exp_sub, exp_log (by linarith), le_div_iff₀ (exp_pos γ)] at h1
    rw [div_le_iff₀ hγ0, exp_neg, show l * (exp γ)⁻¹ * γ = γ * l / exp γ by ring,
      le_div_iff₀ (exp_pos γ)]
    nlinarith [mul_le_mul_of_nonneg_left h1 hγ0.le,
      mul_nonneg (mul_nonneg (sub_nonneg.2 hγ) (sub_nonneg.2 hlarge)) (exp_pos γ).le]
  have := intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable _ _)
    (intervalIntegrable_const (μ := volume) (c := exp (-(l * exp (-γ))))) fun x hx => by
      gcongr; nlinarith [hx.2]
  have h2 : log l / (2 * γ) ≤ log l / γ :=
    div_le_div_of_nonneg_left (log_nonneg hl) hγ0 (by linarith)
  calc _ ≤ ∫ x in (0 : ℝ)..1, exp (-(l * exp (-γ))) := this
    _ = exp (-(l * exp (-γ))) := by simp
    _ ≤ _ := exp_le_exp.2 (by linarith)

/-- **Talagrand, Lemma 7.4.9.** For `γ ≥ 1` (the book's `βN ≥ 1`) and `λ ≥ 1`,
`E exp (-λ exp (-γ X)) ≤ exp (-log λ / (2γ))` for `X` uniform on `[0, 1]`. Two cases, as in the
book: for `λ ≤ exp γ` the weight `λ exp (-γ X)` is at least `1` with probability `log λ / γ`, and
for `λ ≥ exp γ` the weight is at least `λ exp (-γ) ≥ log λ / γ`. The book obtains the last
inequality from the monotonicity of `x / log x` on `[e, ∞)`; here it follows from
`exp y ≥ 1 + y` and `(γ - 1)(log λ - γ) ≥ 0`. -/
theorem integral_exp_neg_mul_exp_neg_le {γ l : ℝ} (hγ : 1 ≤ γ) (hl : 1 ≤ l) :
    ∫ x in (0 : ℝ)..1, exp (-(l * exp (-(γ * x)))) ≤ exp (-(log l / (2 * γ))) :=
  (le_total (log l) γ).elim
    (integral_exp_neg_mul_exp_neg_le_of_log_le (by linarith) hl)
    (integral_exp_neg_mul_exp_neg_le_of_le_log hγ hl)

namespace Assignment

/-- The law of a single uniform-cost weight `a = exp (-γ X)` for `X` uniform on `[0, 1]`
(Talagrand (7.6) with `γ = βN`). -/
scoped notation "weightLaw[" γ "]" =>
  Measure.map (fun x : ℝ => exp (-(γ * x))) (volume.restrict (Set.Icc (0 : ℝ) 1))

/-- The product law of an `ι × κ` matrix of i.i.d. uniform-cost weights at scale `γ`. -/
scoped notation "weightMatrixLaw[" ι ", " κ ", " γ "]" =>
  (Measure.pi fun _ : ι => Measure.pi fun _ : κ => weightLaw[γ])

end Assignment

open scoped SpinGlasses.Assignment

/-- **(W3), Lemma 7.4.9 for the law.** `E exp (-λ a) ≤ λ ^ (-1 / (2γ))` for `γ ≥ 1`, `λ ≥ 1`;
this is the book's `exp (-log λ / (2βN))`. -/
theorem integral_exp_neg_mul_map_exp_neg_mul_le {γ l : ℝ} (hγ : 1 ≤ γ) (hl : 1 ≤ l) :
    ∫ a, exp (-(l * a)) ∂weightLaw[γ] ≤ l ^ (-(2 * γ)⁻¹) := by
  rw [integral_map_exp_neg_mul (g := fun a => exp (-(l * a))) (by fun_prop),
    rpow_def_of_pos (by linarith)]
  refine (integral_exp_neg_mul_exp_neg_le hγ hl).trans_eq ?_
  congr 1
  ring

/-- For `γ ≥ 0`, almost every matrix of i.i.d. uniform-cost weights has positive entries. -/
theorem ae_forall_forall_pos_weightMatrixLaw {ι κ : Type*} [Fintype ι] [Fintype κ] {γ : ℝ}
    (hγ : 0 ≤ γ) : ∀ᵐ a ∂weightMatrixLaw[ι, κ, γ], ∀ i j, 0 < a i j :=
  ae_forall_forall_pi_pi ((ae_map_exp_neg_mul hγ).mono fun _ ht => ht.1)

/-- For `γ ≥ 0`, almost every vector of i.i.d. uniform-cost weights has positive entries. -/
theorem ae_forall_pos_pi_weightLaw {ι : Type*} [Fintype ι] {γ : ℝ} (hγ : 0 ≤ γ) :
    ∀ᵐ c ∂(Measure.pi fun _ : ι => weightLaw[γ]), ∀ i, 0 < c i :=
  ae_all_iff.2 fun i => (Measure.tendsto_eval_ae_ae (i := i)).eventually
    ((ae_map_exp_neg_mul hγ).mono fun _ ht => ht.1)

end SpinGlasses
