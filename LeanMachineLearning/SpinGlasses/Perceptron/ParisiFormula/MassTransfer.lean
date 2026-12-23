/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionWeightContinuity
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConstantPath
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TwoValuePath

/-!
# The first variation when mass is moved away from a constant path

A path with two values `a ≤ b` has the value `a` on `[0, x)` and `b` on `[x, 1)`. In the notation of
step paths it has two intervals, the weights `twoValues x 1` and the values `twoValues a b`. If `x`
tends to `1`, then the path is the constant path `a`, from which a small mass `1 - x` is moved to
the value `b`. If `x` tends to `0`, then it is the constant path `b`, from which the mass `x` is
moved to the value `a`.

This file computes the derivative of the value `V` of the recursion in the mass that is moved. It is
`-½ ∫ g over [a, b]` in the first case and `½ ∫ g over [a, b]` in the second case, where `g` is the
second moment of the derivative along the recursion of the constant path (`oneJumpSecondMoment`).
In both cases this is `-½ ∫ g over [c, v]` for the constant path `c` and the new value `v`. The
function `f` needs two bounded derivatives, and it does not have to be convex. For convex functions
the tangent inequality at the constant path gives one of the two bounds.

The proof changes the value of the moved mass from the constant to the new value, with the weights
fixed. The first variation of the recursion in the values gives an exact formula for every mass, and
the second moments are continuous in the weights.

## Main results

* `SpinGlasses.stepPathRecursion_sub_eq_integral`: the difference of the values at two step paths
  with the same partition is the integral of the first variation.
* `SpinGlasses.tendsto_stepPathRecursion_two_values_sub_div_one_sub`,
  `SpinGlasses.tendsto_stepPathRecursion_two_values_sub_div`: the two derivatives in the mass.
* `SpinGlasses.convexOn_stepPathRecursion_two_values_weight`: for convex `f`, the value is a convex
  function of the mass.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set
open scoped NNReal unitInterval

namespace SpinGlasses

variable {f : ℝ → ℝ} {D D₂ T a b x : ℝ} {k : ℕ} {ζ q q' : ℕ → ℝ}

/-! ### Paths with two values -/

/-- A path with the value `a` on `[0, x)` and the value `b` on `[x, 1)` is a step path. -/
theorem isStepPath_twoValues_weight (hx : x ∈ Ioo (0 : ℝ) 1) (ha : 0 ≤ a) (hab : a ≤ b) :
    IsStepPath 2 (twoValues x 1) (twoValues a b) where
  weight_zero := rfl
  weight_last := rfl
  strictMonoOn_weight := strictMonoOn_of_lt_add_one ordConnected_Iic fun p _ _ hp => by
    rcases p with _ | _ | p
    · simpa using hx.1
    · simpa using hx.2
    · exact absurd (mem_Iic.1 hp) (by omega)
  value_zero := rfl
  monotoneOn_value := (isStepPath_two_values ha hab).monotoneOn_value

/-- The value of the path on the two intervals. -/
theorem stepPath_twoValues_weight (x a b : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    stepPath 2 (twoValues x 1) (twoValues a b) u = if x ≤ u then b else a := by
  by_cases h : x ≤ u <;> simp [stepPath_def, Finset.sum_range_succ, hu, h]

/-- The standard deviations of the three levels of a path with two values. -/
theorem sqrt_increment_two_values (T a b : ℝ) {p : ℕ} (hp : p < 3) :
    √(Function.update (twoValues a b) (2 + 1) T (p + 1) - twoValues a b p) =
      √(if p = 0 then a else if p = 1 then b - a else T - b) := by
  interval_cases p <;> simp

/-- With the weight `1` at the second level the path is the constant path `a`. -/
theorem stepPathRecursion_two_values_weight_one (hf : Measurable f)
    (hO : f =O[⊤] fun x => 1 + |x|) (hab : a ≤ b) (hb : b ≤ T) :
    stepPathRecursion f T 2 (twoValues 1 1) (twoValues a b) =
      stepPathRecursion f T 1 (fun p => p) κ[a] := by
  rw [stepPathRecursion_def, stepPathRecursion_def]
  refine congrFun (parisiRecursion_eq_of_two_blocks (a := 1) (b := 2) (a' := 1) (b' := 1) (u := 0)
    (v := 1) hf hO (by simp) (by simp) (fun p hp => ?_) (by simp) ?_ ?_) 0
  · interval_cases p <;> rfl
  · simp
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero, Nat.reduceAdd]
    simp [Real.sq_sqrt (sub_nonneg.2 hab), Real.sq_sqrt (sub_nonneg.2 hb),
      Real.sq_sqrt (sub_nonneg.2 (hab.trans hb))]

/-- With the weight `0` at the second level the path is the constant path `b`. -/
theorem stepPathRecursion_two_values_weight_zero (hf : Measurable f)
    (hO : f =O[⊤] fun x => 1 + |x|) (ha : 0 ≤ a) (hab : a ≤ b) :
    stepPathRecursion f T 2 (twoValues 0 1) (twoValues a b) =
      stepPathRecursion f T 1 (fun p => p) κ[b] := by
  rw [stepPathRecursion_def, stepPathRecursion_def]
  refine congrFun (parisiRecursion_eq_of_two_blocks (a := 2) (b := 1) (a' := 1) (b' := 1) (u := 0)
    (v := 1) hf hO (fun p hp => ?_) (by simp) (by simp) (by simp) ?_ ?_) 0
  · interval_cases p <;> rfl
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp [Real.sq_sqrt (sub_nonneg.2 hab), Real.sq_sqrt ha,
      Real.sq_sqrt (ha.trans hab)]
  · simp

/-- A path with two equal values is a constant path. -/
theorem stepPathRecursion_two_values_self (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (hx : x ∈ Ioo (0 : ℝ) 1) (ha : 0 ≤ a) (haT : a ≤ T) :
    stepPathRecursion f T 2 (twoValues x 1) (twoValues a a) =
      stepPathRecursion f T 1 (fun p => p) κ[a] :=
  stepPathRecursion_eq_of_ae_eq hf hO (isStepPath_twoValues_weight hx ha le_rfl)
    (isStepPath_const ha) (by simpa) (by simpa) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [stepPath_twoValues_weight _ _ _ hu.1.le, stepPath_const _ hu.1.le, ite_self])

/-! ### The exact formulas for a fixed mass -/

/-- **The fundamental theorem for the recursion of step paths:** the difference of the values at two
step paths with the same partition is the integral of the first variation along the segment. -/
theorem stepPathRecursion_sub_eq_integral (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    (hf' : Differentiable ℝ (deriv f)) (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (h : IsStepPath k ζ q) (h' : IsStepPath k ζ q') (hT : q k ≤ T) (hT' : q' k ≤ T) :
    stepPathRecursion f T k ζ q' - stepPathRecursion f T k ζ q =
      -(∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * (q' (p + 1) - q (p + 1)) *
        ∫ t in (0 : ℝ)..1, stepPathDerivSecondMoment f T k ζ (fun p => q p + t * (q' p - q p))
          (p + 1)) / 2 := by
  have hc (p : ℕ) := continuous_stepPathDerivSecondMoment_segment hf hD hf'.continuous T k ζ q q' p
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (continuous_stepPathRecursion_segment (hf.lipschitzWith_of_abs_deriv_le hD) T k ζ q
      q').continuousOn (fun t ht => (hasDerivWithinAt_stepPathRecursion_segment hf hD hf' hD₂ h h'
        hT hT' (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [one_mul, add_sub_cancel, zero_mul, add_zero] at h1
  rw [← h1, intervalIntegral.integral_div, intervalIntegral.integral_neg,
    intervalIntegral.integral_finsetSum fun p _ =>
      ((hc (p + 1)).const_mul _).intervalIntegrable _ _]
  simp only [intervalIntegral.integral_const_mul]

/-- The value at a path with two values, compared with the constant path of the first value. -/
theorem stepPathRecursion_two_values_sub_left (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hx : x ∈ Ioo (0 : ℝ) 1) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ T) :
    stepPathRecursion f T 2 (twoValues x 1) (twoValues a b) -
        stepPathRecursion f T 1 (fun p => p) κ[a] =
      -((1 - x) * ∫ s in a..b,
        stepPathDerivSecondMoment f T 2 (twoValues x 1) (twoValues a s) 2) / 2 := by
  have hL := hf.lipschitzWith_of_abs_deriv_le hD
  have e (t : ℝ) : (fun p => twoValues a a p + t * (twoValues a b p - twoValues a a p)) =
      twoValues a (a + (b - a) * t) := by
    funext p
    rcases p with _ | _ | p <;> simp [mul_comm]
  rw [← stepPathRecursion_two_values_self hL.continuous.measurable hL.isBigO_one_add_abs hx ha
    (hab.trans hb), stepPathRecursion_sub_eq_integral hf hD hf' hD₂
      (isStepPath_twoValues_weight hx ha le_rfl) (isStepPath_twoValues_weight hx ha hab)
        (hab.trans hb) hb]
  have h := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
    (fun s => stepPathDerivSecondMoment f T 2 (twoValues x 1) (twoValues a s) 2) (b - a) a
  rw [mul_zero, add_zero, mul_one, add_sub_cancel, smul_eq_mul] at h
  rw [← h]
  simp [Finset.sum_range_succ, e, mul_assoc]

/-- The value at a path with two values, compared with the constant path of the second value. -/
theorem stepPathRecursion_two_values_sub_right (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hx : x ∈ Ioo (0 : ℝ) 1) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ T) :
    stepPathRecursion f T 2 (twoValues x 1) (twoValues a b) -
        stepPathRecursion f T 1 (fun p => p) κ[b] =
      (x * ∫ s in a..b,
        stepPathDerivSecondMoment f T 2 (twoValues x 1) (twoValues s b) 1) / 2 := by
  have hL := hf.lipschitzWith_of_abs_deriv_le hD
  have e (t : ℝ) : (fun p => twoValues a b p + t * (twoValues b b p - twoValues a b p)) =
      twoValues (a + (b - a) * t) b := by
    funext p
    rcases p with _ | _ | p <;> simp [mul_comm]
  rw [← stepPathRecursion_two_values_self hL.continuous.measurable hL.isBigO_one_add_abs hx
    (ha.trans hab) hb, ← neg_sub, stepPathRecursion_sub_eq_integral hf hD hf' hD₂
      (isStepPath_twoValues_weight hx ha hab)
        (isStepPath_twoValues_weight hx (ha.trans hab) le_rfl) hb hb]
  have h := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
    (fun s => stepPathDerivSecondMoment f T 2 (twoValues x 1) (twoValues s b) 1) (b - a) a
  rw [mul_zero, add_zero, mul_one, add_sub_cancel, smul_eq_mul] at h
  rw [← h]
  simp [Finset.sum_range_succ, e, mul_assoc, neg_div]

/-! ### The derivative in the mass -/

/-- The integral of the second moment over one of the two values is continuous in the mass. -/
private theorem continuous_integral_stepPathDerivSecondMoment (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Continuous (deriv f)) {q : ℝ → ℕ → ℝ} (hq : Continuous q)
    {p : ℕ} (hp : p ≤ 3) (T a b : ℝ) : Continuous fun x : I => ∫ s in a..b,
      stepPathDerivSecondMoment f T 2 (twoValues x 1) (q s) p := by
  have hupd : Continuous fun z : I × ℝ => Function.update (q z.2) (2 + 1) T :=
    (hq.comp continuous_snd).update _ continuous_const
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ a b
  refine continuous_parisiDerivSecondMoment_weight (P := I × ℝ) hf hD hf' (r := 3) hp
    (ζ := fun z => twoValues z.1 1)
    (δ := fun z p => √(Function.update (q z.2) (2 + 1) T (p + 1) - q z.2 p))
    (continuous_pi fun j => ?_) (fun z j _ => ?_) (by fun_prop) 0
  · rcases j with _ | _ | j
    · exact continuous_const
    · exact continuous_subtypeVal.comp continuous_fst
    · exact continuous_const
  · rcases j with _ | _ | j
    · exact ⟨le_rfl, zero_le_one⟩
    · exact z.1.property
    · exact ⟨zero_le_one, le_rfl⟩

/-- **The derivative of the value when mass is moved from the constant path** `a` **to the larger
value** `b`: it is `-½ ∫ g over [a, b]` for `g = oneJumpSecondMoment f T a`. -/
theorem tendsto_stepPathRecursion_two_values_sub_div_one_sub (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    Tendsto (fun e : ℝ => (stepPathRecursion f T 2 (twoValues (1 - e) 1) (twoValues a b) -
        stepPathRecursion f T 1 (fun p => p) κ[a]) / e) (𝓝[>] 0)
      (𝓝 (-(∫ s in a..b, oneJumpSecondMoment f T a s) / 2)) := by
  have hc := continuous_integral_stepPathDerivSecondMoment hf hD hf'.continuous (p := 2)
    (q := fun s => twoValues a s) (continuous_pi fun j => by
      rcases j with _ | _ | j <;> simp only [twoValues_zero, twoValues_one, twoValues_add_two,
        zero_add] <;> fun_prop) (by norm_num) T a b
  have h1 : ∫ s in a..b, stepPathDerivSecondMoment f T 2 (twoValues 1 1) (twoValues a s) 2 =
      ∫ s in a..b, oneJumpSecondMoment f T a s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hab] at hs
    rw [oneJumpSecondMoment_of_le _ _ hs.1, stepPathDerivSecondMoment_def]
    refine congrFun (parisiDerivSecondMoment_congr f (by norm_num) (fun p hp => ?_)
      fun p hp => sqrt_increment_two_values T a s hp) 0
    interval_cases p <;> simp
  have hlim : Tendsto (fun e : ℝ => projIcc 0 1 zero_le_one (1 - e)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((by fun_prop :
      Continuous fun e : ℝ => projIcc 0 1 zero_le_one (1 - e)).tendsto' 0 1 (by simp))
  have h := (((hc.tendsto 1).comp hlim).neg).div_const 2
  simp only [Icc.coe_one, h1] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with e he
  have he' : 1 - e ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [he.2], by linarith [he.1]⟩
  rw [stepPathRecursion_two_values_sub_left hf hD hf' hD₂ he' ha hab hb, Function.comp_apply,
    projIcc_of_mem _ (Ioo_subset_Icc_self he')]
  have := he.1.ne'
  field_simp
  ring

/-- **The derivative of the value when mass is moved from the constant path** `b` **to the smaller
value** `a`: it is `½ ∫ g over [a, b]` for `g = oneJumpSecondMoment f T b`. -/
theorem tendsto_stepPathRecursion_two_values_sub_div (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    Tendsto (fun e : ℝ => (stepPathRecursion f T 2 (twoValues e 1) (twoValues a b) -
        stepPathRecursion f T 1 (fun p => p) κ[b]) / e) (𝓝[>] 0)
      (𝓝 ((∫ s in a..b, oneJumpSecondMoment f T b s) / 2)) := by
  have hc := continuous_integral_stepPathDerivSecondMoment hf hD hf'.continuous (p := 1)
    (q := fun s => twoValues s b) (continuous_pi fun j => by
      rcases j with _ | _ | j <;> simp only [twoValues_zero, twoValues_one, twoValues_add_two,
        zero_add] <;> fun_prop) (by norm_num) T a b
  have h1 : ∫ s in a..b, stepPathDerivSecondMoment f T 2 (twoValues 0 1) (twoValues s b) 1 =
      ∫ s in a..b, oneJumpSecondMoment f T b s := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume b] with s hsb hs
    rw [uIoc_of_le hab] at hs
    rw [oneJumpSecondMoment_of_lt _ _ (hs.2.lt_of_ne hsb), stepPathDerivSecondMoment_def]
    refine congrFun (parisiDerivSecondMoment_congr f (by norm_num) (fun p hp => ?_)
      fun p hp => sqrt_increment_two_values T s b hp) 0
    interval_cases p <;> simp
  have hlim : Tendsto (fun e : ℝ => projIcc 0 1 zero_le_one e) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((by fun_prop :
      Continuous fun e : ℝ => projIcc 0 1 zero_le_one e).tendsto' 0 0 (by simp))
  have h := ((hc.tendsto 0).comp hlim).div_const 2
  simp only [Icc.coe_zero, h1] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with e he
  rw [stepPathRecursion_two_values_sub_right hf hD hf' hD₂ he ha hab hb, Function.comp_apply,
    projIcc_of_mem _ (Ioo_subset_Icc_self he)]
  have := he.1.ne'
  field_simp

/-- **The value is a convex function of the mass,** for a convex Lipschitz function `f`. -/
theorem convexOn_stepPathRecursion_two_values_weight {K : ℝ≥0} (hf : LipschitzWith K f)
    (hc : ConvexOn ℝ univ f) (T a b : ℝ) : ConvexOn ℝ (Icc 0 1) fun x =>
      stepPathRecursion f T 2 (twoValues x 1) (twoValues a b) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy s t hs ht hst => ?_⟩
  have hmem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (p : ℕ) (_ : p < 3) : 0 ≤ twoValues x 1 p := by
    rcases p with _ | _ | p
    exacts [le_rfl, hx.1, zero_le_one]
  have h := (convexOn_parisiRecursion_weight hf hc 3 fun p =>
    √(Function.update (twoValues a b) (2 + 1) T (p + 1) - twoValues a b p)).2
      (x := (twoValues x 1, 0)) (hmem hx) (y := (twoValues y 1, 0)) (hmem hy) hs ht hst
  have e : s • twoValues x 1 + t • twoValues y 1 = twoValues (s * x + t * y) 1 := by
    funext p
    rcases p with _ | _ | p <;> simp [hst]
  simpa only [Prod.smul_mk, Prod.mk_add_mk, e, mul_zero, add_zero, smul_eq_mul,
    stepPathRecursion_def] using h

end SpinGlasses
