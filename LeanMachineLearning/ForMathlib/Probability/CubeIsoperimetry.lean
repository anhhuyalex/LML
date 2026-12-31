/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IsoperimetricProfileTwoPoint
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Convex.Function
import LeanMachineLearning.ForMathlib.Analysis.Convex.JensenReal
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.GradientTensorization
import Mathlib.Analysis.Convex.Continuous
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

* `ProbabilityTheory.apply_integral_pi_bool_le_of_convexOn`: the step from one bit to many bits, for
  any function in place of `I` and any convex functions of the differences.
* `ProbabilityTheory.gaussianIsoperimetricProfile_integral_pi_bool_le`: the inequality of Tillich
  and Zémor.
* `ProbabilityTheory.gaussianIsoperimetricProfile_integral_pi_bool_le_of_uniform`: Bobkov's
  inequality.
* `ProbabilityTheory.mul_one_sub_integral_pi_bool_le`,
  `ProbabilityTheory.mul_one_sub_integral_pi_bool_le_posPart`: the inequalities with the function
  `x (1 - x)` in place of `I`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorems 10.2 and 10.8 and Exercise 10.8.
-/

public section

open Function MeasureTheory Set TauCeti.Probability
open scoped ENNReal

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **From one bit to many bits.** Let `φ i y` be a nonnegative convex function of the difference of
the values of a function when the bit `i`, which has the value `y`, is flipped. If the inequality
`α (E g) ≤ E √(α (g) ^ 2 + (φ i ∇ g) ^ 2)` holds for the functions `g` of the bit `i` with values in
`[0, 1]`, then it holds for the functions of all bits, with the sum of the squares over the bits. -/
theorem apply_integral_pi_bool_le_of_convexOn {α : ℝ → ℝ} (hαm : Measurable α) (hα : ∀ x, 0 ≤ α x)
    (π : ι → Measure Bool) [∀ i, IsProbabilityMeasure (π i)] {φ : ι → Bool → ℝ → ℝ}
    (hφ : ∀ i y, ConvexOn ℝ univ (φ i y)) (hφ0 : ∀ i y u, 0 ≤ φ i y u)
    (h1 : ∀ i (g : Bool → ℝ), (∀ y, g y ∈ Icc (0 : ℝ) 1) → α (∫ y, g y ∂π i) ≤
      ∫ y, √(α (g y) ^ 2 + φ i y (g y - g !y) ^ 2) ∂π i)
    {f : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    α (∫ x, f x ∂Measure.pi π) ≤ ∫ x, √(α (f x) ^ 2 +
      ∑ i, φ i (x i) (f x - f (update x i !(x i))) ^ 2) ∂Measure.pi π := by
  have hφc (i : ι) (y : Bool) : Continuous (φ i y) := 
    continuousOn_univ.1 ((hφ i y).continuousOn isOpen_univ)
  have key := apply_lintegral_pi_le (μ := π) (p := 2) (P := fun _ g => ∀ y, g y ≤ 1)
    (α := fun z => ENNReal.ofReal (α z.toReal))
    (N := fun i g y => ‖φ i y ((g y).toReal - (g !y).toReal)‖ₑ)
    (f := fun x => ENNReal.ofReal (f x)) one_le_two (by fun_prop) (fun i g hg hg1 => ?_)
    (fun i Ω _ ν _ F hF hF1 =>
      ⟨fun y => (lintegral_mono fun ω => hF1 ω y).trans_eq (by simp), fun y => ?_⟩)
    (by fun_prop) (fun i x y => ?_) (fun i => .of_discrete)
  · rw [← ofReal_integral_eq_lintegral_ofReal .of_finite (.of_forall fun x => (hf x).1),
      ENNReal.toReal_ofReal (integral_nonneg fun x => (hf x).1)] at key
    simp only [ENNReal.rpow_two_add_sum_enorm_rpow_two (hα _), ENNReal.toReal_ofReal (hf _).1,
      update_eq_self] at key
    rwa [← ofReal_integral_eq_lintegral_ofReal .of_finite (.of_forall fun x => Real.sqrt_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x => Real.sqrt_nonneg _)] at key
  · have h := h1 i (fun y => (g y).toReal) fun y =>
      ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hg1 y)⟩
    rw [integral_toReal hg.aemeasurable
      (.of_forall fun y => (hg1 y).trans_lt ENNReal.one_lt_top)] at h
    refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
    rw [ofReal_integral_eq_lintegral_ofReal .of_finite (.of_forall fun x => Real.sqrt_nonneg _)]
    refine lintegral_congr fun y => ?_
    simpa using (ENNReal.rpow_two_add_sum_enorm_rpow_two (hα (g y).toReal) ({()} : Finset Unit)
      fun _ => φ i y ((g y).toReal - (g !y).toReal)).symm
  · have hm (y : Bool) : Measurable fun ω => F ω y := hF.of_uncurry_right
    have h01 (ω : Ω) (y : Bool) : (F ω y).toReal ∈ Icc (0 : ℝ) 1 :=
      ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hF1 ω y)⟩
    have hi (y : Bool) : Integrable (fun ω => (F ω y).toReal) ν :=
      .of_mem_Icc 0 1 (hm y).ennreal_toReal.aemeasurable (.of_forall fun ω => h01 ω y)
    have ht (y : Bool) : (∫⁻ ω, F ω y ∂ν).toReal = ∫ ω, (F ω y).toReal ∂ν :=
      (integral_toReal (hm y).aemeasurable
        (.of_forall fun ω => (hF1 ω y).trans_lt ENNReal.one_lt_top)).symm
    have hφi : Integrable (fun ω => φ i y ((F ω y).toReal - (F ω !y).toReal)) ν := by
      refine .of_mem_Icc 0 (max (φ i y (-1)) (φ i y 1)) ((hφc i y).measurable.comp
        ((hm y).ennreal_toReal.sub (hm _).ennreal_toReal)).aemeasurable
        (.of_forall fun ω => ⟨hφ0 _ _ _, (hφ i y).le_max_of_mem_Icc trivial trivial
          ⟨?_, ?_⟩⟩)
      · linarith only [(h01 ω y).1, (h01 ω !y).2]
      · linarith only [(h01 ω y).2, (h01 ω !y).1]
    rw [ht, ht, ← integral_sub (hi _) (hi _), Real.eNorm_of_nonneg (hφ0 _ _ _)]
    simp only [Real.eNorm_of_nonneg (hφ0 _ _ _)]
    rw [← ofReal_integral_eq_lintegral_ofReal hφi (.of_forall fun ω => hφ0 _ _ _)]
    exact ENNReal.ofReal_le_ofReal ((hφ i y).map_integral_le_of_real
      (.of_forall fun _ => trivial) ((hi _).sub (hi _)) hφi)
  · simpa using (hf (update x i y)).2

/-- The case of `apply_integral_pi_bool_le_of_convexOn` in which the difference has a weight `κ i y`
that depends on the value `y` of the bit `i`. -/
theorem apply_integral_pi_bool_le {α : ℝ → ℝ} (hαm : Measurable α) (hα : ∀ x, 0 ≤ α x)
    (π : ι → Measure Bool) [∀ i, IsProbabilityMeasure (π i)] (κ : ι → Bool → ℝ)
    (h1 : ∀ i (g : Bool → ℝ), (∀ y, g y ∈ Icc (0 : ℝ) 1) → α (∫ y, g y ∂π i) ≤
      ∫ y, √(α (g y) ^ 2 + (κ i y * (g y - g !y)) ^ 2) ∂π i)
    {f : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    α (∫ x, f x ∂Measure.pi π) ≤ ∫ x, √(α (f x) ^ 2 +
      ∑ i, (κ i (x i) * (f x - f (update x i !(x i)))) ^ 2) ∂Measure.pi π := by
  simpa only [sq_abs] using apply_integral_pi_bool_le_of_convexOn hαm hα π
    (φ := fun i y u => |κ i y * u|)
    (fun i y => (convexOn_norm convex_univ).comp_linearMap (LinearMap.mulLeft ℝ (κ i y)))
    (fun _ _ _ => abs_nonneg _) (by simpa only [sq_abs] using h1) hf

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

/-- The integral for a law on two points. -/
private theorem integral_bool_eq (ν : Measure Bool) [IsProbabilityMeasure ν] (g : Bool → ℝ) :
    ∫ y, g y ∂ν = ν.real {true} * g true + (1 - ν.real {true}) * g false := by
  rw [integral_fintype .of_finite, Fintype.sum_bool, probReal_singleton_true_eq_one_sub,
    sub_sub_cancel, smul_eq_mul, smul_eq_mul]

/-- The variance function `x (1 - x)` for one bit. The constant `(1 - p) / (1 + p)` is the largest
value of `2 a (1 - a) (1 - p) + (1 - p) ^ 2 a ^ 2`, at `a = 1 / (1 + p)`. -/
private theorem mul_one_sub_add_mul_le {a b p : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    (hp : p ∈ Icc (0 : ℝ) 1) :
    (p * a + (1 - p) * b) * (1 - (p * a + (1 - p) * b)) ≤
      p * √((a * (1 - a)) ^ 2 + (1 - p) / (1 + p) * (a - b) ^ 2) + (1 - p) * (b * (1 - b)) := by
  have hp1 : 0 < 1 + p := by linarith only [hp.1]
  have hq : 0 ≤ 1 - p := sub_nonneg.2 hp.2
  have hκ : 2 * (a * (1 - a)) * (1 - p) + (1 - p) ^ 2 * (a - b) ^ 2 ≤ (1 - p) / (1 + p) := by
    have hd : (a - b) ^ 2 ≤ max (a ^ 2) ((1 - a) ^ 2) := by
      rcases le_total b a with h | h
      · exact le_max_of_le_left (pow_le_pow_left₀ (sub_nonneg.2 h) (by linarith only [hb.1]) 2)
      · rw [← neg_sq, neg_sub]
        exact le_max_of_le_right (pow_le_pow_left₀ (sub_nonneg.2 h) (by linarith only [hb.2]) 2)
    have key (c : ℝ) :
        2 * (c * (1 - c)) * (1 - p) + (1 - p) ^ 2 * c ^ 2 ≤ (1 - p) / (1 + p) := by
      rw [le_div_iff₀ hp1]
      linarith only [mul_nonneg hq (sq_nonneg ((1 + p) * c - 1))]
    have hq2 := mul_le_mul_of_nonneg_left hd (sq_nonneg (1 - p))
    rcases max_choice (a ^ 2) ((1 - a) ^ 2) with h | h <;> rw [h] at hq2
    · linarith only [hq2, key a]
    · linarith only [hq2, key (1 - a)]
  have h : a * (1 - a) + (1 - p) * (a - b) ^ 2 ≤
      √((a * (1 - a)) ^ 2 + (1 - p) / (1 + p) * (a - b) ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith only [mul_le_mul_of_nonneg_right hκ (sq_nonneg (a - b))])
  linarith only [mul_le_mul_of_nonneg_left h hp.1]

/-- **An isoperimetric inequality with the variance function** (Boucheron, Lugosi and Massart,
Exercise 10.8). Let `X` be a vector of independent bits, where `X i` is `true` with probability
`p i`, and let `f` have values in `[0, 1]`. Let `D i` be the difference between `f(X)` and the value
of `f` when the bit `i` of `X` is set to `false`. Then `α (x) = x (1 - x)` satisfies
`α (E f(X)) ≤ E √(α (f(X)) ^ 2 + ∑ i, (1 - p i) / (1 + p i) (D i) ^ 2)`, with the sum over the `i`
for which `X i` is `true`. In the book `f` is increasing; the proof does not need this. -/
theorem mul_one_sub_integral_pi_bool_le (π : ι → Measure Bool) [∀ i, IsProbabilityMeasure (π i)]
    {f : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    (∫ x, f x ∂Measure.pi π) * (1 - ∫ x, f x ∂Measure.pi π) ≤
      ∫ x, √((f x * (1 - f x)) ^ 2 + ∑ i, if x i then
        (1 - (π i).real {true}) / (1 + (π i).real {true}) * (f x - f (update x i false)) ^ 2 else 0)
          ∂Measure.pi π := by
  have hκ (i : ι) : 0 ≤ (1 - (π i).real {true}) / (1 + (π i).real {true}) :=
    div_nonneg (sub_nonneg.2 measureReal_le_one) (by positivity)
  have key := apply_integral_pi_bool_le (α := fun x => |x * (1 - x)|) (by fun_prop)
    (fun _ => abs_nonneg _) π
    (fun i y => if y then √((1 - (π i).real {true}) / (1 + (π i).real {true})) else 0)
    (fun i g hg => ?_) hf
  · refine (le_abs_self _).trans (key.trans_eq (integral_congr_ae (.of_forall fun x => ?_)))
    simp only [sq_abs]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    cases h : x i
    · simp
    · rw [ite_eq_left rfl, ite_eq_left rfl, mul_pow, Real.sq_sqrt (hκ i), Bool.not_true]
  · rw [integral_bool_eq, abs_of_nonneg]
    · have h := mul_one_sub_add_mul_le (a := g true) (hg false)
        ⟨measureReal_nonneg (μ := π i) (s := {true}), measureReal_le_one⟩
      rw [← Real.sqrt_sq (mul_nonneg (hg false).1 (sub_nonneg.2 (hg false).2))] at h
      simpa only [integral_bool_eq, sq_abs, ite_true, Bool.false_eq_true, ite_false, zero_mul,
        zero_pow two_ne_zero, add_zero, mul_pow √_, Real.sq_sqrt (hκ i), Bool.not_true] using h
    · have h := (convex_Icc (0 : ℝ) 1) (hg true) (hg false)
        (measureReal_nonneg (μ := π i) (s := {true})) (sub_nonneg.2 measureReal_le_one)
        (add_sub_cancel _ _)
      exact mul_nonneg h.1 (sub_nonneg.2 h.2)

/-- **The inequality with the variance function for the positive part of the differences**
(Boucheron, Lugosi and Massart, Exercise 10.8). Here `D i` is the positive part of the difference
between `f(X)` and the value of `f` when the bit `i` of `X` is flipped, and the weight of
`(D i) ^ 2` is `(1 - p) / (1 + p)`, where `p` is the probability of the value `X i` of the bit. The
book has the larger one of the weights for the two values. -/
theorem mul_one_sub_integral_pi_bool_le_posPart (π : ι → Measure Bool)
    [∀ i, IsProbabilityMeasure (π i)] {f : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    (∫ x, f x ∂Measure.pi π) * (1 - ∫ x, f x ∂Measure.pi π) ≤
      ∫ x, √((f x * (1 - f x)) ^ 2 + ∑ i, (1 - (π i).real {x i}) / (1 + (π i).real {x i}) *
        max (f x - f (update x i !(x i))) 0 ^ 2) ∂Measure.pi π := by
  have hκ (i : ι) (y : Bool) : 0 ≤ (1 - (π i).real {y}) / (1 + (π i).real {y}) :=
    div_nonneg (sub_nonneg.2 measureReal_le_one) (by positivity)
  have key := apply_integral_pi_bool_le_of_convexOn (α := fun x => |x * (1 - x)|) (by fun_prop)
    (fun _ => abs_nonneg _) π
    (φ := fun i y u => √((1 - (π i).real {y}) / (1 + (π i).real {y})) * max u 0)
    (fun i y => ((convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)).smul
      (Real.sqrt_nonneg _))
    (fun i y u => mul_nonneg (Real.sqrt_nonneg _) (le_max_right _ _)) (fun i g hg => ?_) hf
  · refine (le_abs_self _).trans (key.trans_eq ?_)
    simp only [sq_abs, mul_pow √_, Real.sq_sqrt (hκ _ _)]
  · have hp : (π i).real {true} ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
    have h01 := (convex_Icc (0 : ℝ) 1) (hg true) (hg false) hp.1 (sub_nonneg.2 hp.2)
      (add_sub_cancel _ _)
    simp only [smul_eq_mul] at h01
    have h0 (y : Bool) : √((g y * (1 - g y)) ^ 2) = g y * (1 - g y) :=
      Real.sqrt_sq (mul_nonneg (hg y).1 (sub_nonneg.2 (hg y).2))
    have hfalse : (π i).real {false} = 1 - (π i).real {true} := by
      rw [probReal_singleton_true_eq_one_sub, sub_sub_cancel]
    simp only [integral_bool_eq, sq_abs, mul_pow √_, Real.sq_sqrt (hκ _ _), Bool.not_true,
      Bool.not_false]
    rw [abs_of_nonneg (mul_nonneg h01.1 (sub_nonneg.2 h01.2))]
    rcases le_total (g false) (g true) with h | h
    · rw [max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h)]
      simpa only [h0, zero_pow two_ne_zero, mul_zero, add_zero] using
        mul_one_sub_add_mul_le (a := g true) (hg false) hp
    · rw [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h), hfalse]
      have := mul_one_sub_add_mul_le (a := g false) (hg true)
        ⟨sub_nonneg.2 hp.2, sub_le_self 1 hp.1⟩
      simpa only [h0, zero_pow two_ne_zero, mul_zero, add_zero, zero_add, sub_sub_cancel,
        add_comm] using this

end ProbabilityTheory
