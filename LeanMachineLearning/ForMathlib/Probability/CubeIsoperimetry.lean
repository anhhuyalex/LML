/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IsoperimetricProfileTwoPoint
public import Mathlib.MeasureTheory.Integral.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.GradientTensorization
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.MeasureTheory.Measure.Bool

/-!
# Bobkov's inequality and the inequality of Tillich and Zémor on the cube

Let `I = φ ∘ Φ⁻¹` be the Gaussian isoperimetric function. Both inequalities bound `I (E f(X))` for a
function `f` of independent bits by the mean of `√(I (f(X)) ^ 2 + ‖∇ f(X)‖ ^ 2)`, for two discrete
gradients. They follow from the inequalities for one bit,
`TauCeti.Probability.gaussianIsoperimetricProfile_add_div_two_le` and
`TauCeti.Probability.gaussianIsoperimetricProfile_mul_add_one_sub_mul_le`, by averaging one
coordinate at a time.

## Main results

* `ProbabilityTheory.apply_integral_pi_bool_le`: the step from one bit to many bits, for any
  function in place of `I`.
* `ProbabilityTheory.gaussianIsoperimetricProfile_integral_pi_bool_le`: the inequality of Tillich
  and Zémor.
* `ProbabilityTheory.gaussianIsoperimetricProfile_integral_pi_bool_le_of_uniform`: Bobkov's
  inequality.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorems 10.2 and 10.8.
-/

public section

open Function MeasureTheory Set TauCeti.Probability
open scoped ENNReal

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- The Euclidean norm of real numbers, computed with extended nonnegative numbers. -/
private lemma rpow_eq_ofReal_sqrt {s : ℝ} (hs : 0 ≤ s) (T : Finset ι) (t : ι → ℝ) :
    (ENNReal.ofReal s ^ (2 : ℝ) + ∑ i ∈ T, ‖t i‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal √(s ^ 2 + ∑ i ∈ T, t i ^ 2) := by
  have h (i : ι) : ‖t i‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (t i ^ 2) := by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
      Real.rpow_two, sq_abs]
  have h2 : ENNReal.ofReal s ^ (2 : ℝ) + ∑ i ∈ T, ENNReal.ofReal (t i ^ 2) =
      ENNReal.ofReal (s ^ 2 + ∑ i ∈ T, t i ^ 2) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _,
      ENNReal.ofReal_rpow_of_nonneg hs zero_le_two, Real.rpow_two,
      ← ENNReal.ofReal_add (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp only [h]
  rw [h2, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.sqrt_eq_rpow]

/-- **From one bit to many bits.** Let `κ i y` be the weight of the difference of the values of a
function when the bit `i`, which has the value `y`, is flipped. If the inequality
`α (E g) ≤ E √(α (g) ^ 2 + (κ i ∇ g) ^ 2)` holds for the functions `g` of the bit `i` with values in
`[0, 1]`, then it holds for the functions of all bits, with the sum of the squares over the bits. -/
theorem apply_integral_pi_bool_le {α : ℝ → ℝ} (hαm : Measurable α) (hα : ∀ x, 0 ≤ α x)
    (π : ι → Measure Bool) [∀ i, IsProbabilityMeasure (π i)] (κ : ι → Bool → ℝ)
    (h1 : ∀ i (g : Bool → ℝ), (∀ y, g y ∈ Icc (0 : ℝ) 1) → α (∫ y, g y ∂π i) ≤
      ∫ y, √(α (g y) ^ 2 + (κ i y * (g y - g !y)) ^ 2) ∂π i)
    {f : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    α (∫ x, f x ∂Measure.pi π) ≤ ∫ x, √(α (f x) ^ 2 +
      ∑ i, (κ i (x i) * (f x - f (update x i !(x i)))) ^ 2) ∂Measure.pi π := by
  have key := apply_lintegral_pi_le (μ := π) (p := 2) (b := 1)
    (α := fun z => ENNReal.ofReal (α z.toReal))
    (N := fun i g y => ‖κ i y * ((g y).toReal - (g !y).toReal)‖ₑ)
    (f := fun x => ENNReal.ofReal (f x)) one_le_two (by fun_prop) (fun i g hg hg1 => ?_)
    (fun i Ω _ ν _ F hF hF1 y => ?_) (by fun_prop) (fun x => ?_) (fun i => .of_discrete)
  · rw [← ofReal_integral_eq_lintegral_ofReal .of_finite (.of_forall fun x => (hf x).1),
      ENNReal.toReal_ofReal (integral_nonneg fun x => (hf x).1)] at key
    simp only [rpow_eq_ofReal_sqrt (hα _), ENNReal.toReal_ofReal (hf _).1, update_eq_self] at key
    rwa [← ofReal_integral_eq_lintegral_ofReal .of_finite (.of_forall fun x => Real.sqrt_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x => Real.sqrt_nonneg _)] at key
  · have h := h1 i (fun y => (g y).toReal) fun y =>
      ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hg1 y)⟩
    rw [integral_toReal hg.aemeasurable
      (.of_forall fun y => (hg1 y).trans_lt ENNReal.one_lt_top)] at h
    refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
    rw [ofReal_integral_eq_lintegral_ofReal .of_finite (.of_forall fun x => Real.sqrt_nonneg _)]
    refine lintegral_congr fun y => ?_
    simpa using (rpow_eq_ofReal_sqrt (hα (g y).toReal) ({()} : Finset Unit)
      fun _ => κ i y * ((g y).toReal - (g !y).toReal)).symm
  · have hm (y : Bool) : Measurable fun ω => F ω y := hF.of_uncurry_right
    have hi (y : Bool) : Integrable (fun ω => (F ω y).toReal) ν :=
      .of_bound (hm y).ennreal_toReal.aestronglyMeasurable 1 (.of_forall fun ω => by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hF1 ω y))
    have ht (y : Bool) : (∫⁻ ω, F ω y ∂ν).toReal = ∫ ω, (F ω y).toReal ∂ν :=
      (integral_toReal (hm y).aemeasurable
        (.of_forall fun ω => (hF1 ω y).trans_lt ENNReal.one_lt_top)).symm
    rw [ht, ht, ← integral_sub (hi _) (hi _), ← integral_const_mul]
    exact eNorm_integral_le_lintegral_eNorm _
  · simpa using (hf x).2

/-- **The inequality of Tillich and Zémor** (Boucheron, Lugosi and Massart, Theorem 10.8). Let `X`
be a vector of independent bits, where `X i` is `true` with probability `p i`, and let `f` have
values in `[0, 1]`. Let `D i` be the difference between `f(X)` and the value of `f` when the bit `i`
of `X` is set to `false`. Then
`I (E f(X)) ≤ E √(I (f(X)) ^ 2 + ∑ i, 2 log (1 / p i) (D i) ^ 2)`, with the sum over the `i` for
which `X i` is `true`. In the book `f` is increasing and all `p i` are equal; the proof does not
need this. If `p i = 0`, the term `i` vanishes almost surely. -/
theorem gaussianIsoperimetricProfile_integral_pi_bool_le (π : ι → Measure Bool)
    [∀ i, IsProbabilityMeasure (π i)]
    {f : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    gaussianIsoperimetricProfile (∫ x, f x ∂Measure.pi π) ≤
      ∫ x, √(gaussianIsoperimetricProfile (f x) ^ 2 + ∑ i, if x i then
        2 * Real.log (1 / (π i).real {true}) * (f x - f (update x i false)) ^ 2 else 0)
          ∂Measure.pi π := by
  have hL (i : ι) : 0 ≤ Real.log (1 / (π i).real {true}) := by
    rw [one_div, Real.log_inv]
    linarith [Real.log_nonpos (measureReal_nonneg (μ := π i) (s := {true})) measureReal_le_one]
  refine (apply_integral_pi_bool_le continuous_gaussianIsoperimetricProfile.measurable
    gaussianIsoperimetricProfile_nonneg π
    (fun i y => if y then √(2 * Real.log (1 / (π i).real {true})) else 0) (fun i g hg => ?_)
    hf).trans_eq (integral_congr_ae (.of_forall fun x => ?_))
  · have h := gaussianIsoperimetricProfile_mul_add_one_sub_mul_le
      (measureReal_nonneg (μ := π i) (s := {true})) measureReal_le_one
      (hg true) (hg false)
    have hfalse : (π i).real {false} = 1 - (π i).real {true} := by
      rw [probReal_singleton_true_eq_one_sub, sub_sub_cancel]
    simpa [-one_div, integral_fintype Integrable.of_finite, hfalse, mul_pow, Real.sq_sqrt (hL i),
      Real.sqrt_sq (gaussianIsoperimetricProfile_nonneg _)] using h
  · dsimp only
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    cases h : x i <;> simp [-one_div, mul_pow, Real.sq_sqrt (hL i)]

/-- **Bobkov's inequality on the cube** (Boucheron, Lugosi and Massart, Theorem 10.2). For a vector
`X` of independent fair bits and a function `f` with values in `[0, 1]`,
`I (E f(X)) ≤ E √(I (f(X)) ^ 2 + ‖∇ f(X)‖ ^ 2)`, where the component `i` of `∇ f(x)` is half of the
difference between `f x` and the value of `f` after a flip of the bit `i`. -/
theorem gaussianIsoperimetricProfile_integral_pi_bool_le_of_uniform (π : ι → Measure Bool)
    [∀ i, IsProbabilityMeasure (π i)] (hπ : ∀ i, (π i).real {true} = 1 / 2)
    {f : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    gaussianIsoperimetricProfile (∫ x, f x ∂Measure.pi π) ≤
      ∫ x, √(gaussianIsoperimetricProfile (f x) ^ 2 +
        ∑ i, ((f x - f (update x i !(x i))) / 2) ^ 2) ∂Measure.pi π := by
  refine (apply_integral_pi_bool_le continuous_gaussianIsoperimetricProfile.measurable
    gaussianIsoperimetricProfile_nonneg π (fun _ _ => 1 / 2) (fun i g hg => ?_)
    hf).trans_eq (by simp only [one_div_mul_eq_div])
  have h := gaussianIsoperimetricProfile_add_div_two_le (hg true) (hg false)
  have hfalse : (π i).real {false} = 1 / 2 := by
    linarith [probReal_singleton_true_eq_one_sub (μ := π i), hπ i]
  simp only [integral_fintype Integrable.of_finite, Fintype.sum_bool, hπ i, hfalse, smul_eq_mul,
    Bool.not_true, Bool.not_false]
  have e : (g false - g true) = -(g true - g false) := (neg_sub _ _).symm
  rw [e]
  simp only [mul_neg, neg_sq, one_div_mul_eq_div, ← add_div]
  exact h

end ProbabilityTheory
