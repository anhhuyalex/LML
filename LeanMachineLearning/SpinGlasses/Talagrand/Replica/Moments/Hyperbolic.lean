/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.GaussianCosh
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint
import LeanMachineLearning.SpinGlasses.Talagrand.Replica.Variational.ConstantCoupling
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Hyperbolic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Hyperbolic moments of the replica fixed-point problem

Talagrand, *Spin Glasses* Vol. I, Section 1.13, Eq. (1.408): integrability, positivity and
continuity in `q` of the Gaussian integrals `𝔼 ch^n(β z √q + h)` and
`𝔼 ch^n(β z √q + h) th²(β z √q + h)`, and the bounds `0 ≤ R_n ≤ 1` for their ratio.
-/

@[expose] public section

open Finset Real MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators

namespace SpinGlasses

/-- Reordered integrability for `z ↦ ch^n(β z √q + h)`. -/
theorem integrable_cosh_pow_sk (n : ℕ) (β h q : ℝ) :
    Integrable (fun z : ℝ => cosh (β * z * Real.sqrt q + h) ^ n) (gaussianReal 0 1) := by
  simpa only [mul_right_comm β] using integrable_cosh_pow_gaussianReal n (β * Real.sqrt q) h

/-- Reordered integrability for `z ↦ ch^n(β z √q + h) th²(β z √q + h)`. -/
theorem integrable_cosh_pow_mul_tanh_sq_sk (n : ℕ) (β h q : ℝ) :
    Integrable (fun z : ℝ => cosh (β * z * Real.sqrt q + h) ^ n *
      tanh (β * z * Real.sqrt q + h) ^ 2) (gaussianReal 0 1) := by
  simpa only [mul_right_comm β] using
    integrable_cosh_pow_mul_tanh_sq_gaussianReal n (β * Real.sqrt q) h

/-- Positivity of the replicated cosh expectation for `β z √q + h`. -/
theorem integral_cosh_pow_sk_pos (n : ℕ) (β h q : ℝ) :
    0 < ∫ z : ℝ, cosh (β * z * Real.sqrt q + h) ^ n ∂(gaussianReal 0 1) := by
  simpa only [mul_right_comm β] using integral_cosh_pow_gaussianReal_pos n (β * Real.sqrt q) h

/-- The replica fixed-point ratio is nonnegative. -/
theorem skReplica_ratio_nonneg (n : ℕ) (β h q : ℝ) :
    0 ≤ (∫ z : ℝ, cosh (β * z * Real.sqrt q + h) ^ n *
          tanh (β * z * Real.sqrt q + h) ^ 2 ∂(gaussianReal 0 1)) /
        (∫ z : ℝ, cosh (β * z * Real.sqrt q + h) ^ n ∂(gaussianReal 0 1)) := by
  have hnum : 0 ≤ ∫ z : ℝ, cosh (β * z * Real.sqrt q + h) ^ n *
      tanh (β * z * Real.sqrt q + h) ^ 2 ∂(gaussianReal 0 1) :=
    integral_nonneg fun z => mul_nonneg (pow_nonneg (Real.cosh_pos _).le _) (sq_nonneg _)
  have hden := integral_cosh_pow_sk_pos n β h q
  exact div_nonneg hnum hden.le

/-- The replica fixed-point ratio is at most 1. -/
theorem skReplica_ratio_le_one (n : ℕ) (β h q : ℝ) :
    (∫ z : ℝ, cosh (β * z * Real.sqrt q + h) ^ n *
          tanh (β * z * Real.sqrt q + h) ^ 2 ∂(gaussianReal 0 1)) /
        (∫ z : ℝ, cosh (β * z * Real.sqrt q + h) ^ n ∂(gaussianReal 0 1)) ≤ 1 := by
  have hden := integral_cosh_pow_sk_pos n β h q
  rw [div_le_one hden]
  refine integral_mono (integrable_cosh_pow_mul_tanh_sq_sk n β h q)
    (integrable_cosh_pow_sk n β h q) fun z => Real.cosh_pow_mul_tanh_sq_le n _

/-- Domination of `ch^n(β z √q + h)` for `q ∈ [0, 1]` by an exponentially integrable function of
`z` that does not depend on `q`. Only `q ≤ 1` is needed. -/
lemma cosh_pow_le_exp_bound (n : ℕ) (β h z q : ℝ) (hq1 : q ≤ 1) :
    cosh (β * z * Real.sqrt q + h) ^ n ≤
      Real.exp (n * |h|) * (Real.exp (n * |β| * z) + Real.exp (-(n * |β|) * z)) := by
  have hle : |n * (β * z * √q)| ≤ |n * |β| * z| := by
    simp only [abs_mul, abs_abs, Nat.abs_cast, abs_of_nonneg (sqrt_nonneg q), ← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) (sqrt_le_one.2 hq1)
  calc _ ≤ cosh (n * (β * z * √q) + n * h) := by
        rw [← mul_add]; exact cosh_pow_le_cosh_nat_mul n _
    _ ≤ exp |n * h| * cosh (n * (β * z * √q)) := cosh_add_le_exp_abs_mul_cosh _ _
    _ ≤ exp (n * |h|) * (2 * cosh (n * |β| * z)) := by
        rw [abs_mul, Nat.abs_cast]
        gcongr
        linarith [cosh_le_cosh.2 hle, cosh_pos (n * |β| * z)]
    _ = _ := by rw [cosh_eq, neg_mul]; ring

/-- The `q`-independent dominating function of `cosh_pow_le_exp_bound` is Gaussian integrable. -/
lemma integrable_cosh_pow_bound (n : ℕ) (β h : ℝ) :
    Integrable (fun z : ℝ => Real.exp (n * |h|) *
      (Real.exp (n * |β| * z) + Real.exp (-(n * |β|) * z))) (gaussianReal 0 1) :=
  ((integrable_exp_mul_gaussianReal (n * |β|)).add
    (integrable_exp_mul_gaussianReal (-(n * |β|)))).const_mul _

/-- Continuity on `[0, 1]` of the Gaussian integral of any continuous function of
`β z √q + h` that is dominated by `cosh ^ n`. -/
private lemma continuousOn_integral_comp_of_abs_le_cosh_pow (n : ℕ) (β h : ℝ) {F : ℝ → ℝ}
    (hF : Continuous F) (hb : ∀ x, |F x| ≤ cosh x ^ n) :
    ContinuousOn (fun q : ℝ => ∫ z : ℝ, F (β * z * Real.sqrt q + h) ∂(gaussianReal 0 1))
      (Set.Icc (0 : ℝ) 1) := by
  refine continuousOn_of_dominated (bound := fun z : ℝ => Real.exp (n * |h|) *
      (Real.exp (n * |β| * z) + Real.exp (-(n * |β|) * z))) (fun q _ => ?_)
    (fun q hq => ae_of_all _ fun z => ?_) (integrable_cosh_pow_bound n β h)
    (ae_of_all _ fun z => ?_)
  · exact (hF.comp (by fun_prop : Continuous fun z : ℝ =>
      β * z * Real.sqrt q + h)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    exact (hb _).trans (cosh_pow_le_exp_bound n β h z q hq.2)
  · exact (hF.comp (by fun_prop)).continuousOn

/-- Continuity of the denominator on `[0, 1]`. -/
lemma continuousOn_integral_cosh_pow (n : ℕ) (β h : ℝ) :
    ContinuousOn (fun q : ℝ => ∫ z : ℝ, cosh (β * z * Real.sqrt q + h) ^ n
      ∂(gaussianReal 0 1)) (Set.Icc (0 : ℝ) 1) :=
  continuousOn_integral_comp_of_abs_le_cosh_pow n β h (F := fun x => cosh x ^ n)
    (Real.continuous_cosh.pow n) fun _ => (abs_of_nonneg (pow_nonneg (Real.cosh_pos _).le _)).le

/-- Continuity of the numerator on `[0, 1]`. -/
lemma continuousOn_integral_cosh_pow_mul_tanh_sq (n : ℕ) (β h : ℝ) :
    ContinuousOn (fun q : ℝ => ∫ z : ℝ, cosh (β * z * Real.sqrt q + h) ^ n *
      tanh (β * z * Real.sqrt q + h) ^ 2 ∂(gaussianReal 0 1)) (Set.Icc (0 : ℝ) 1) :=
  continuousOn_integral_comp_of_abs_le_cosh_pow n β h (F := fun x => cosh x ^ n * tanh x ^ 2)
    ((Real.continuous_cosh.pow n).mul (Real.continuous_tanh.pow 2)) fun x => by
      rw [abs_mul, abs_of_nonneg (pow_nonneg (Real.cosh_pos _).le _),
        abs_of_nonneg (sq_nonneg _)]
      exact Real.cosh_pow_mul_tanh_sq_le n x

/-- Continuity of the replica ratio map on `[0, 1]`. -/
lemma continuousOn_skReplica_ratio (n : ℕ) (β h : ℝ) :
    ContinuousOn (fun q : ℝ =>
      (∫ z : ℝ, cosh (β * z * Real.sqrt q + h) ^ n *
            tanh (β * z * Real.sqrt q + h) ^ 2 ∂(gaussianReal 0 1)) /
          (∫ z : ℝ, cosh (β * z * Real.sqrt q + h) ^ n ∂(gaussianReal 0 1)))
      (Set.Icc (0 : ℝ) 1) := by
  refine ContinuousOn.div (continuousOn_integral_cosh_pow_mul_tanh_sq n β h)
    (continuousOn_integral_cosh_pow n β h) fun q _ => ?_
  exact (integral_cosh_pow_sk_pos n β h q).ne'

end SpinGlasses
