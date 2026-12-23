/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.EvenDeriv
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianTiltedAbsMonotone
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionFirstVariation

/-!
# Comparison of Parisi recursions with different weights

Let the terminal function `f` of the Parisi recursion be even and convex. Then all the functions
`U p` of the recursion are even and convex, and the tilted chain preserves the functions that are
nondecreasing in the absolute value. This file proves that larger weights `ζ` give functions `U p`
that grow faster in `|x|`, and larger means `𝔼 A(Z r)` for `A` nondecreasing in the absolute value.
In particular the second moments `𝔼 (U p' (Z p)) ^ 2` are nondecreasing in the weights.

"`A` is nondecreasing in the absolute value" is written as `∀ x y, |x| ≤ |y| → A x ≤ A y`.

## Main declarations

* `SpinGlasses.parisiRecursion_comp_neg`, `SpinGlasses.parisiRecursion_neg`,
  `SpinGlasses.convexOn_parisiRecursion`.
* `SpinGlasses.parisiRecursionMean_le_of_abs_le`: the chain preserves the order in `|x|`.
* `SpinGlasses.parisiRecursion_sub_le_of_abs_le`: the difference of the two recursions is
  nondecreasing in `|x|`.
* `SpinGlasses.parisiRecursionMean_le_parisiRecursionMean`: comparison of the tilted means.
* `SpinGlasses.parisiDerivSecondMoment_le_parisiDerivSecondMoment`: comparison of the second moments
  of the derivatives.
* `SpinGlasses.parisiRecursion_sub_le_of_move_variance`: variance is moved to the earlier level.
* `SpinGlasses.parisiDerivSecondMoment_le_of_first_variance`: the variance of the first level.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, the proof of Theorem 3.5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set
open scoped NNReal

namespace SpinGlasses

variable {f f' A A' : ℝ → ℝ} {C D D₂ D' D₂' : ℝ} {r : ℕ} {ζ ζ' δ : ℕ → ℝ} {x x' : ℝ}

/-- **The recursion commutes with the reflection of the line,** because the Gaussian law is
symmetric. -/
theorem parisiRecursion_comp_neg (f : ℝ → ℝ) : ∀ (r : ℕ) (ζ δ : ℕ → ℝ) (x : ℝ),
    parisiRecursion (fun y => f (-y)) r ζ δ x = parisiRecursion f r ζ δ (-x)
  | 0, _, _, _ => rfl
  | r + 1, ζ, δ, x => by
    have e (F : ℝ → ℝ) : ∫ y, F (-(x + δ 0 * y)) ∂gaussianReal 0 1 =
        ∫ y, F (-x + δ 0 * y) ∂gaussianReal 0 1 := by
      rw [← integral_neg_gaussianReal]
      simp only [mul_neg, neg_add, neg_neg]
    simp only [parisiRecursion_succ, parisiRecursion_comp_neg f r]
    rcases eq_or_ne (ζ 0) 0 with h0 | h0
    · simp only [h0, logMeanExp_zero]
      exact e _
    · simp only [logMeanExp_of_ne_zero h0]
      rw [e fun z => Real.exp (ζ 0 * parisiRecursion f r (fun p => ζ (p + 1))
        (fun p => δ (p + 1)) z)]

/-- **The recursion of an even function is even.** -/
theorem parisiRecursion_neg (hf : f.Even) (r : ℕ) (ζ δ : ℕ → ℝ) :
    (parisiRecursion f r ζ δ).Even := fun x => by
  rw [← parisiRecursion_comp_neg, funext hf]

/-- **The recursion with nonnegative weights preserves convexity.** -/
theorem convexOn_parisiRecursion (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (hc : ConvexOn ℝ univ f) : ∀ {r : ℕ} {ζ : ℕ → ℝ} (δ : ℕ → ℝ), (∀ p < r, 0 ≤ ζ p) →
      ConvexOn ℝ univ (parisiRecursion f r ζ δ)
  | 0, _, _, _ => hc
  | r + 1, ζ, δ, hζ => by
    have hm := measurable_parisiRecursion hf r (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have hO' := isBigO_parisiRecursion hf hO r (fun p => ζ (p + 1)) fun p => δ (p + 1)
    refine convexOn_logMeanExp (hζ 0 r.succ_pos) convex_univ (fun y => ?_)
      (fun _ x _ => integrable_comp_gaussianReal_of_isBigO hm hO' x _)
      fun x _ => integrable_exp_mul_comp_gaussianReal_of_isBigO hm hO' _ x _
    exact (convexOn_parisiRecursion hf hO hc (fun p => δ (p + 1)) fun p hp =>
      hζ _ (Nat.succ_lt_succ hp)).translate_left (δ 0 * y)

/-- **The tilted chain preserves the functions that are nondecreasing in the absolute value,** for
an even terminal function and any weights. -/
theorem parisiRecursionMean_le_of_abs_le (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (hfe : f.Even) (hA : Measurable A) (hC : ∀ x, |A x| ≤ C)
    (hA' : ∀ x y, |x| ≤ |y| → A x ≤ A y) : ∀ (r : ℕ) (ζ δ : ℕ → ℝ) (x x' : ℝ), |x| ≤ |x'| →
      parisiRecursionMean f A r ζ δ x ≤ parisiRecursionMean f A r ζ δ x'
  | 0, _, _, x, x', h => hA' x x' h
  | r + 1, ζ, δ, _, _, h => integral_tilted_mul_comp_add_mul_le_of_abs_le
      (measurable_parisiRecursion hf r _ _) (isBigO_parisiRecursion hf hO r _ _)
      (parisiRecursion_neg hfe r _ _) (measurable_parisiRecursionMean hf hA r _ _)
      (abs_parisiRecursionMean_le f hC r _ _)
      (parisiRecursionMean_le_of_abs_le hf hO hfe hA hC hA' r _ _) (ζ 0) (δ 0) h

/-- The second moments of the derivatives are nondecreasing in the absolute value of the starting
point, for an even convex terminal function and nonnegative weights. -/
theorem parisiDerivSecondMoment_le_of_abs_le (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hfe : f.Even) (hc : ConvexOn ℝ univ f)
    (hζ : ∀ q < r, 0 ≤ ζ q) (δ : ℕ → ℝ) (p : ℕ) (h : |x| ≤ |x'|) :
    parisiDerivSecondMoment f r ζ δ p x ≤ parisiDerivSecondMoment f r ζ δ p x' := by
  have hm := hf.continuous.measurable
  have hO := (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
  obtain ⟨h1, h2, -⟩ := deriv_parisiRecursion hf hD (r - p) (fun q => ζ (p + q)) fun q => δ (p + q)
  have he := parisiRecursion_neg hfe (r - p) (fun q => ζ (p + q)) fun q => δ (p + q)
  rw [parisiDerivSecondMoment_def, parisiDerivSecondMoment_def]
  refine parisiRecursionMean_le_of_abs_le (C := D ^ 2) (measurable_parisiRecursion hm _ _ _)
    (isBigO_parisiRecursion hm hO _ _ _) he ((measurable_deriv _).pow_const 2) (fun z => ?_)
      (fun z w hzw => (convexOn_parisiRecursion hm hO hc _ fun q hq =>
        hζ _ (by omega)).sq_deriv_le_of_abs_le_of_even he h1 hzw) p ζ δ _ _ h
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (h2 z) 2

/-- Two levels with the weights `t` and `t'` and the variances `u` and `b - u`: the derivative in
`u` is `(t - t') / 2` times the second moment of the derivative at the second level. -/
private theorem hasDerivAt_parisiRecursion_two_levels (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (ζ : ℕ → ℝ) {b u : ℝ} (hu : u ∈ Ioo 0 b) (x : ℝ) :
    HasDerivAt (fun u => parisiRecursion f 2 ζ (fun p => √(if p = 0 then u else b - u)) x)
      ((ζ 0 - ζ 1) / 2 *
        parisiDerivSecondMoment f 2 ζ (fun p => √(if p = 0 then u else b - u)) 1 x) u := by
  have hpos : ∀ p : ℕ, ∀ v ∈ Ioo 0 b, 0 < if p = 0 then v else b - v := fun p v hv => by
    split_ifs
    exacts [hv.1, sub_pos.2 hv.2]
  have h := hasDerivAt_parisiRecursion_path (r := 2) hf hD hf' hD₂ isOpen_Ioo ζ
    (δ := fun p u => √(if p = 0 then u else b - u))
    (δ' := fun p u => (if p = 0 then 1 else -1) / (2 * √(if p = 0 then u else b - u)))
    (fun p _ v hv => by
      refine HasDerivAt.sqrt ?_ (hpos p v hv).ne'
      split_ifs
      exacts [hasDerivAt_id v, (hasDerivAt_id v).const_sub b])
    (fun p _ => by
      refine ContinuousOn.div (by fun_prop) (Continuous.continuousOn ?_) fun v hv =>
        (mul_pos two_pos (Real.sqrt_pos.2 (hpos p v hv))).ne'
      split_ifs <;> fun_prop) hu x
  refine h.congr_deriv ?_
  have hs := parisiRecursionMean_heat_sub (r := 2) (p := 0) hf hD hf' hD₂ two_pos ζ
    (fun p => √(if p = 0 then u else b - u)) x
  have hc : ∀ p : ℕ, √(if p = 0 then u else b - u) *
      ((if p = 0 then 1 else -1) / (2 * √(if p = 0 then u else b - u))) =
        (if p = 0 then 1 else -1) / 2 := fun p => by
    have := (Real.sqrt_pos.2 (hpos p u hu)).ne'
    field_simp
  rw [Finset.sum_range_succ, Finset.sum_range_one, hc, hc]
  simp only [zero_add, ite_true, one_ne_zero, ite_false] at hs ⊢
  linear_combination -hs / 2

/-- For an even convex function and weights `0 ≤ ζ 1 ≤ ζ 0`, the difference of the values at `x'`
and at `x` increases if a part of the variance is moved to the level with the larger weight. -/
private theorem monotoneOn_parisiRecursion_two_levels_sub (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hfe : f.Even) (hc : ConvexOn ℝ univ f)
    (h1 : 0 ≤ ζ 1) (h10 : ζ 1 ≤ ζ 0) (b : ℝ) (h : |x| ≤ |x'|) :
    MonotoneOn (fun u => parisiRecursion f 2 ζ (fun p => √(if p = 0 then u else b - u)) x' -
      parisiRecursion f 2 ζ (fun p => √(if p = 0 then u else b - u)) x) (Icc 0 b) := by
  have hL := hf.lipschitzWith_of_abs_deriv_le hD
  have hψ : ∀ x, Continuous fun u => parisiRecursion f 2 ζ
      (fun p => √(if p = 0 then u else b - u)) x := fun x => by
    -- elaborate the composition before comparing it with the goal (much cheaper unification)
    have h := (continuous_parisiRecursion (F := fun _ : ℝ => f) (hL.continuous.comp continuous_snd)
      (fun _ => hL) 2 ζ (δ := fun u p => √(if p = 0 then u else b - u))
      (continuous_pi fun p => by split_ifs <;> fun_prop)).comp
        (by fun_prop : Continuous fun u : ℝ => (u, x))
    exact h
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun u => (ζ 0 - ζ 1) / 2 *
      parisiDerivSecondMoment f 2 ζ (fun p => √(if p = 0 then u else b - u)) 1 x' -
        (ζ 0 - ζ 1) / 2 *
          parisiDerivSecondMoment f 2 ζ (fun p => √(if p = 0 then u else b - u)) 1 x)
    (convex_Icc _ _) ((hψ x').sub (hψ x)).continuousOn (fun u hu => ?_) fun u _ => ?_
  · rw [interior_Icc] at hu
    exact ((hasDerivAt_parisiRecursion_two_levels hf hD hf' hD₂ ζ hu x').fun_sub
      (hasDerivAt_parisiRecursion_two_levels hf hD hf' hD₂ ζ hu x)).hasDerivWithinAt
  · rw [← mul_sub]
    refine mul_nonneg (div_nonneg (sub_nonneg.2 h10) two_pos.le)
      (sub_nonneg.2 (parisiDerivSecondMoment_le_of_abs_le hf hD hfe hc (fun p hp => ?_) _ _ h))
    interval_cases p
    exacts [h1.trans h10, h1]

/-- The sign of the standard deviation has no effect. -/
private theorem logMeanExp_comp_abs_mul (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (t s x : ℝ) : logMeanExp (fun y => f (x + |s| * y)) (gaussianReal 0 1) t =
      logMeanExp (fun y => f (x + s * y)) (gaussianReal 0 1) t := by
  have := congrFun (parisiRecursion_succ_congr (f := f) (r := 0) (r' := 0) (ζ := fun _ => t)
    (ζ' := fun _ => t) (δ := fun _ => |s|) (δ' := fun _ => s) hf hO rfl (sq_abs s) rfl) x
  simpa only [parisiRecursion_succ, parisiRecursion_zero] using this

/-- **One level with a larger weight.** For an even convex function `f` and `0 ≤ t' ≤ t`, the
difference of the steps with the weights `t` and `t'` is nondecreasing in `|x|`. In the path that
replaces the weight `t'` by `t` on a part `u` of the variance, the derivative in `u` is half of
`t - t'` times the second moment of the derivative, which is nondecreasing in `|x|`. -/
private theorem logMeanExp_sub_weight_le_of_abs_le (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hfe : f.Even) (hc : ConvexOn ℝ univ f)
    {t t' : ℝ} (ht' : 0 ≤ t') (ht : t' ≤ t) (s : ℝ) (h : |x| ≤ |x'|) :
    logMeanExp (fun y => f (x + s * y)) (gaussianReal 0 1) t -
        logMeanExp (fun y => f (x + s * y)) (gaussianReal 0 1) t' ≤
      logMeanExp (fun y => f (x' + s * y)) (gaussianReal 0 1) t -
        logMeanExp (fun y => f (x' + s * y)) (gaussianReal 0 1) t' := by
  have hO := (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
  have h0 : ∀ x, parisiRecursion f 2 (fun p => if p = 0 then t else t')
      (fun p => √(if p = 0 then 0 else s ^ 2 - 0)) x =
        logMeanExp (fun y => f (x + s * y)) (gaussianReal 0 1) t' := fun x => by
    rw [parisiRecursion_succ_of_eq_zero _ _ _ (by simp), parisiRecursion_succ,
      ← logMeanExp_comp_abs_mul hf.continuous.measurable hO]
    simp [parisiRecursion_zero, Real.sqrt_sq_eq_abs]
  have h1 : ∀ x, parisiRecursion f 2 (fun p => if p = 0 then t else t')
      (fun p => √(if p = 0 then s ^ 2 else s ^ 2 - s ^ 2)) x =
        logMeanExp (fun y => f (x + s * y)) (gaussianReal 0 1) t := fun x => by
    rw [parisiRecursion_succ, parisiRecursion_succ_of_eq_zero _ _ _ (by simp),
      ← logMeanExp_comp_abs_mul hf.continuous.measurable hO]
    simp [parisiRecursion_zero, Real.sqrt_sq_eq_abs]
  have := monotoneOn_parisiRecursion_two_levels_sub (ζ := fun p => if p = 0 then t else t') hf hD
    hf' hD₂ hfe hc (by simpa using ht') (by simpa using ht) (s ^ 2) h
      (left_mem_Icc.2 (sq_nonneg s)) (right_mem_Icc.2 (sq_nonneg s)) (sq_nonneg s)
  simp only [h0, h1] at this
  linarith

/-- **Comparison of the recursions with different weights.** Let `f` and `f'` be two terminal
functions such that `f'` is even and convex and `f - f'` is nondecreasing in the absolute value, and
let `0 ≤ ζ' ≤ ζ`. Then the difference of the two recursions is nondecreasing in the absolute
value. -/
theorem parisiRecursion_sub_le_of_abs_le (hfm : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (hf : Differentiable ℝ f') (hD : ∀ x, |deriv f' x| ≤ D) (hf' : Differentiable ℝ (deriv f'))
    (hD₂ : ∀ x, |deriv (deriv f') x| ≤ D₂) (hfe : f'.Even) (hc : ConvexOn ℝ univ f')
    (hff : ∀ x y, |x| ≤ |y| → f x - f' x ≤ f y - f' y) : ∀ {r : ℕ} {ζ ζ' : ℕ → ℝ} (δ : ℕ → ℝ),
      (∀ p < r, 0 ≤ ζ' p) → (∀ p < r, ζ' p ≤ ζ p) → ∀ x x', |x| ≤ |x'| →
        parisiRecursion f r ζ δ x - parisiRecursion f' r ζ' δ x ≤
          parisiRecursion f r ζ δ x' - parisiRecursion f' r ζ' δ x'
  | 0, _, _, _, _, _, x, x', h => hff x x' h
  | r + 1, ζ, ζ', δ, h0, hζ, x, x', h => by
    have hm' := hf.continuous.measurable
    have hO' := (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
    obtain ⟨h1, h2, h3, h4⟩ := parisiRecursion_derivative_bounds hf hD hf' hD₂ r
      (fun p => ζ' (p + 1)) fun p => δ (p + 1)
    have he := parisiRecursion_neg hfe r (fun p => ζ' (p + 1)) fun p => δ (p + 1)
    have hc' := convexOn_parisiRecursion hm' hO' hc (ζ := fun p => ζ' (p + 1))
      (fun p => δ (p + 1)) fun p hp => h0 _ (Nat.succ_lt_succ hp)
    have hi := parisiRecursion_sub_le_of_abs_le hfm hO hf hD hf' hD₂ hfe hc hff
      (fun p => δ (p + 1)) (fun p hp => h0 _ (Nat.succ_lt_succ hp))
      fun p hp => hζ _ (Nat.succ_lt_succ hp)
    have ha := logMeanExp_sub_logMeanExp_le_of_abs_le (measurable_parisiRecursion hfm _ _ _)
      (isBigO_parisiRecursion hfm hO _ _ _) (measurable_parisiRecursion hm' _ _ _)
      (isBigO_parisiRecursion hm' hO' _ _ _) he hi ((h0 0 r.succ_pos).trans (hζ 0 r.succ_pos))
      (δ 0) h
    have hb := logMeanExp_sub_weight_le_of_abs_le h1 h2 h3 h4 he hc' (h0 0 r.succ_pos)
      (hζ 0 r.succ_pos) (δ 0) h
    simp only [parisiRecursion_succ]
    linarith

/-- **Comparison of the tilted means with different weights.** In the situation of
`parisiRecursion_sub_le_of_abs_le`, let `A` be nondecreasing in the absolute value and `A' ≤ A`.
Then the mean of `A'` along the chain of `(f', ζ')` is at most the mean of `A` along the chain of
`(f, ζ)`. -/
theorem parisiRecursionMean_le_parisiRecursionMean (hfm : Measurable f)
    (hO : f =O[⊤] fun x => 1 + |x|) (hf : Differentiable ℝ f') (hD : ∀ x, |deriv f' x| ≤ D)
    (hf' : Differentiable ℝ (deriv f')) (hD₂ : ∀ x, |deriv (deriv f') x| ≤ D₂)
    (hfe : f'.Even) (hc : ConvexOn ℝ univ f')
    (hff : ∀ x y, |x| ≤ |y| → f x - f' x ≤ f y - f' y) (hA : Measurable A) (hC : ∀ x, |A x| ≤ C)
    (hA' : Measurable A') (hC' : ∀ x, |A' x| ≤ C) (hAm : ∀ x y, |x| ≤ |y| → A x ≤ A y)
    (hAA : ∀ x, A' x ≤ A x) : ∀ {r : ℕ} {ζ ζ' : ℕ → ℝ} (δ : ℕ → ℝ), (∀ p < r, 0 ≤ ζ' p) →
      (∀ p < r, ζ' p ≤ ζ p) → ∀ x,
        parisiRecursionMean f' A' r ζ' δ x ≤ parisiRecursionMean f A r ζ δ x
  | 0, _, _, _, _, _, x => hAA x
  | r + 1, ζ, ζ', δ, h0, hζ, x => by
    have hm' := hf.continuous.measurable
    have hO' := (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
    have hfe' : f.Even := fun x => by
      linarith [hff _ _ (abs_neg x).le, hff _ _ (abs_neg x).ge, hfe x]
    have h0' : ∀ p < r, 0 ≤ ζ' (p + 1) := fun p hp => h0 _ (Nat.succ_lt_succ hp)
    have hζ' : ∀ p < r, ζ' (p + 1) ≤ ζ (p + 1) := fun p hp => hζ _ (Nat.succ_lt_succ hp)
    have hU := parisiRecursion_sub_le_of_abs_le hfm hO hf hD hf' hD₂ hfe hc hff
      (fun p => δ (p + 1)) h0' hζ'
    have hc' := convexOn_parisiRecursion hm' hO' hc (fun p => δ (p + 1)) h0'
    have he := parisiRecursion_neg hfe r (fun p => ζ' (p + 1)) fun p => δ (p + 1)
    have hM := parisiRecursionMean_le_of_abs_le hfm hO hfe' hA hC hAm r (fun p => ζ (p + 1))
      fun p => δ (p + 1)
    have hMm := measurable_parisiRecursionMean hfm hA r (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have hMC := abs_parisiRecursionMean_le (r := r) f hC (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have hi := integrable_exp_mul_comp_gaussianReal_of_isBigO (measurable_parisiRecursion hfm r
      (fun p => ζ (p + 1)) fun p => δ (p + 1)) (isBigO_parisiRecursion hfm hO r _ _) (ζ 0) x (δ 0)
    have hi' := integrable_exp_mul_comp_gaussianReal_of_isBigO (measurable_parisiRecursion hm' r
      (fun p => ζ' (p + 1)) fun p => δ (p + 1)) (isBigO_parisiRecursion hm' hO' r _ _) (ζ' 0) x
        (δ 0)
    have := isProbabilityMeasure_tilted hi'
    have hint : ∀ F : ℝ → ℝ, Integrable (fun y => parisiRecursionMean f A r (fun p => ζ (p + 1))
        (fun p => δ (p + 1)) (x + δ 0 * y)) ((gaussianReal 0 1).tilted F) := fun F =>
      .of_bound (hMm.comp (by fun_prop)).aestronglyMeasurable C (.of_forall fun y => hMC _)
    have hd : ∀ a b, |a| ≤ |b| →
        ζ 0 * parisiRecursion f r (fun p => ζ (p + 1)) (fun p => δ (p + 1)) a -
            ζ' 0 * parisiRecursion f' r (fun p => ζ' (p + 1)) (fun p => δ (p + 1)) a ≤
          ζ 0 * parisiRecursion f r (fun p => ζ (p + 1)) (fun p => δ (p + 1)) b -
            ζ' 0 * parisiRecursion f' r (fun p => ζ' (p + 1)) (fun p => δ (p + 1)) b :=
        fun a b hab => by
      have h1 := mul_le_mul_of_nonneg_left (hU a b hab) ((h0 0 r.succ_pos).trans (hζ 0 r.succ_pos))
      have h2 := mul_le_mul_of_nonneg_left (hc'.le_of_abs_le_of_even he hab)
        (sub_nonneg.2 (hζ 0 r.succ_pos))
      linarith
    rw [parisiRecursionMean_succ, parisiRecursionMean_succ]
    refine (integral_mono (integrable_parisiRecursionMean hm' hO' hA' hC' r _ _ _ _ _) (hint _)
      fun y => parisiRecursionMean_le_parisiRecursionMean hfm hO hf hD hf' hD₂ hfe hc hff hA hC
        hA' hC' hAm hAA (fun p => δ (p + 1)) h0' hζ' _).trans
      (integral_tilted_le_integral_tilted hi' hi (hint _) (hint _) fun y z => ?_)
    rcases le_total |x + δ 0 * y| |x + δ 0 * z| with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hM _ _ h)) (sub_nonpos.2 (hd _ _ h))
    · exact mul_nonneg (sub_nonneg.2 (hM _ _ h)) (sub_nonneg.2 (hd _ _ h))

/-- **The second moments of the derivatives are nondecreasing in the weights.** More generally, they
increase if the weights increase and if a function that is nondecreasing in the absolute value is
added to the terminal function `f'`. -/
theorem parisiDerivSecondMoment_le_parisiDerivSecondMoment (hg : Differentiable ℝ f)
    (hgD : ∀ x, |deriv f x| ≤ D) (hf : Differentiable ℝ f') (hD : ∀ x, |deriv f' x| ≤ D)
    (hf' : Differentiable ℝ (deriv f')) (hD₂ : ∀ x, |deriv (deriv f') x| ≤ D₂)
    (hfe : f'.Even) (hc : ConvexOn ℝ univ f') (hfc : ConvexOn ℝ univ f)
    (hff : ∀ x y, |x| ≤ |y| → f x - f' x ≤ f y - f' y) (h0 : ∀ p < r, 0 ≤ ζ' p)
    (hζ : ∀ p < r, ζ' p ≤ ζ p) (δ : ℕ → ℝ) {p : ℕ} (hp : p ≤ r) (x : ℝ) :
    parisiDerivSecondMoment f' r ζ' δ p x ≤ parisiDerivSecondMoment f r ζ δ p x := by
  have hm := hg.continuous.measurable
  have hO := (hg.lipschitzWith_of_abs_deriv_le hgD).isBigO_one_add_abs
  have hm' := hf.continuous.measurable
  have hO' := (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
  have hfe' : f.Even := fun x => by
    linarith [hff _ _ (abs_neg x).le, hff _ _ (abs_neg x).ge, hfe x]
  obtain ⟨h1, h2, -⟩ := deriv_parisiRecursion hg hgD (r - p) (fun q => ζ (p + q))
    fun q => δ (p + q)
  obtain ⟨h1', h2', h3', h4'⟩ := parisiRecursion_derivative_bounds hf hD hf' hD₂ (r - p)
    (fun q => ζ' (p + q)) fun q => δ (p + q)
  have hU := parisiRecursion_sub_le_of_abs_le hm hO hf hD hf' hD₂ hfe hc hff
    (r := r - p) (ζ := fun q => ζ (p + q)) (ζ' := fun q => ζ' (p + q)) (fun q => δ (p + q))
    (fun q hq => h0 _ (by omega)) fun q hq => hζ _ (by omega)
  have hc1 := convexOn_parisiRecursion hm hO hfc (r := r - p) (ζ := fun q => ζ (p + q))
    (fun q => δ (p + q)) fun q hq => (h0 _ (by omega)).trans (hζ _ (by omega))
  have hc1' := convexOn_parisiRecursion hm' hO' hc (r := r - p) (ζ := fun q => ζ' (p + q))
    (fun q => δ (p + q)) fun q hq => h0 _ (by omega)
  have he := parisiRecursion_neg hfe' (r - p) (fun q => ζ (p + q)) fun q => δ (p + q)
  have he' := parisiRecursion_neg hfe (r - p) (fun q => ζ' (p + q)) fun q => δ (p + q)
  have hsq : ∀ {a : ℝ}, |a| ≤ D → |a ^ 2| ≤ D ^ 2 := fun ha => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [parisiDerivSecondMoment_def, parisiDerivSecondMoment_def]
  exact parisiRecursionMean_le_parisiRecursionMean (measurable_parisiRecursion hm _ _ _)
    (isBigO_parisiRecursion hm hO _ _ _) h1' h2' h3' h4' he' hc1' hU
    ((measurable_deriv _).pow_const 2) (fun z => hsq (h2 z)) ((measurable_deriv _).pow_const 2)
    (fun z => hsq (h2' z)) (fun z w hzw => hc1.sq_deriv_le_of_abs_le_of_even he h1 hzw)
    (hc1'.sq_deriv_le_sq_deriv_of_sub_le he' h1' h1 hU) δ (fun q hq => h0 _ (by omega))
    (fun q hq => hζ _ (by omega)) x

/-- **Splitting a level.** Two levels with the same weight and with the variance of one level in two
parts give the same recursion. -/
private theorem parisiRecursion_split_level (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (r : ℕ) (ζ δ : ℕ → ℝ) {a b : ℝ} (h : δ 0 ^ 2 = a ^ 2 + b ^ 2) :
    parisiRecursion f (r + 1) ζ δ = parisiRecursion f (r + 2) (fun p => ζ (p - 1))
      fun p => if p = 0 then a else if p = 1 then b else δ (p - 1) := funext fun x => by
  have hm := measurable_parisiRecursion hf r (fun p => ζ (p + 1)) fun p => δ (p + 1)
  have hO' := isBigO_parisiRecursion hf hO r (fun p => ζ (p + 1)) fun p => δ (p + 1)
  simp only [parisiRecursion_succ]
  exact (logMeanExp_logMeanExp_comp_gaussianReal hm h
    (fun _ => integrable_comp_gaussianReal_of_isBigO hm hO' x _)
    (integrable_exp_mul_comp_gaussianReal_of_isBigO hm hO' _ x _)).symm

/-- **Moving variance to the earlier level.** Let the weights of two levels be `0 ≤ ζ 0 ≤ ζ 1`. If
the variance `b` is moved from the second level to the first one, then the function that the two
levels produce from an even convex function `f` grows more slowly in `|x|`. -/
theorem parisiRecursion_sub_le_of_move_variance (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hfe : f.Even) (hc : ConvexOn ℝ univ f)
    (h0 : 0 ≤ ζ 0) (h01 : ζ 0 ≤ ζ 1) {δ δ' : ℕ → ℝ} {b : ℝ}
    (h1 : δ' 0 ^ 2 = δ 0 ^ 2 + b ^ 2) (h2 : δ 1 ^ 2 = b ^ 2 + δ' 1 ^ 2) (h : |x| ≤ |x'|) :
    parisiRecursion f 2 ζ δ x - parisiRecursion f 2 ζ δ' x ≤
      parisiRecursion f 2 ζ δ x' - parisiRecursion f 2 ζ δ' x' := by
  have hm := hf.continuous.measurable
  have hO := (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
  have e' := parisiRecursion_split_level hm hO 1 ζ δ' h1
  have e : parisiRecursion f 2 ζ δ = parisiRecursion f 3 (fun p => if p = 0 then ζ 0 else ζ 1)
      fun p => if p = 0 then δ 0 else if p = 1 then b else δ' (p - 1) := by
    have := parisiRecursion_split_level (a := b) (b := δ' 1) hm hO 0 (fun p => ζ (p + 1))
      (fun p => δ (p + 1)) h2
    funext x
    rw [parisiRecursion_succ, this, parisiRecursion_succ (r := 2)]
    simp only [ite_true]
    refine congrArg (fun F => logMeanExp F (gaussianReal 0 1) (ζ 0)) (funext fun y => ?_)
    refine congrFun (parisiRecursion_congr f (fun p hp => ?_) fun p hp => ?_) _ <;>
      interval_cases p <;> simp
  rw [e, e']
  refine parisiRecursion_sub_le_of_abs_le hm hO hf hD hf' hD₂ hfe hc (fun _ _ _ => by simp) _
    (fun p hp => ?_) (fun p hp => ?_) x x' h <;> interval_cases p
  exacts [h0, h0, h0.trans h01, le_rfl, h01, le_rfl]

/-- **The second moments are nondecreasing in the variance of the first level,** if the first weight
is `0`. The first step is then a Gaussian step without tilt, from the starting point `0`, and the
functions at the levels `1, …, r` do not change. -/
theorem parisiDerivSecondMoment_le_of_first_variance (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hfe : f.Even) (hc : ConvexOn ℝ univ f) (h0 : ζ 0 = 0)
    (hζ : ∀ q < r, 0 ≤ ζ q) {δ δ' : ℕ → ℝ} (hδ0 : |δ 0| ≤ |δ' 0|)
    (hδ : ∀ q, q + 1 < r → δ (q + 1) = δ' (q + 1)) {p : ℕ} (hp : p + 1 ≤ r) :
    parisiDerivSecondMoment f r ζ δ (p + 1) 0 ≤ parisiDerivSecondMoment f r ζ δ' (p + 1) 0 := by
  obtain ⟨r, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  have e : ∀ δ : ℕ → ℝ, parisiDerivSecondMoment f (r + 1) ζ δ (p + 1) 0 =
      ∫ y, parisiDerivSecondMoment f r (fun q => ζ (q + 1)) (fun q => δ (q + 1)) p (δ 0 * y)
        ∂gaussianReal 0 1 := fun δ => by
    simp only [parisiDerivSecondMoment_def, parisiRecursionMean_succ, h0, zero_mul, tilted_const,
      zero_add, Nat.add_sub_add_right, show ∀ q, p + 1 + q = p + q + 1 by omega]
  have hM : ∀ δ : ℕ → ℝ, Integrable (fun y => parisiDerivSecondMoment f r (fun q => ζ (q + 1))
      (fun q => δ (q + 1)) p (δ 0 * y)) (gaussianReal 0 1) := fun δ => by
    refine .of_bound (Measurable.aestronglyMeasurable ?_) (D ^ 2) (.of_forall fun y => ?_)
    · simp only [parisiDerivSecondMoment_def]
      exact (measurable_parisiRecursionMean (measurable_parisiRecursion hf.continuous.measurable
        _ _ _) ((measurable_deriv _).pow_const 2) _ _ _).comp (measurable_const_mul _)
    · rw [Real.norm_of_nonneg (parisiDerivSecondMoment_nonneg _ _ _ _ _ _)]
      exact parisiDerivSecondMoment_le hf hD _ _ _ _ _
  rw [e, e, ← parisiDerivSecondMoment_congr (δ := fun q => δ (q + 1)) f (by omega)
    (fun _ _ => rfl) fun q hq => hδ q (by omega)]
  refine integral_mono (hM δ) ?_ fun y => parisiDerivSecondMoment_le_of_abs_le hf hD hfe hc
    (fun q hq => hζ _ (by omega)) _ p ?_
  · rw [parisiDerivSecondMoment_congr (δ := fun q => δ (q + 1)) f (by omega)
      (fun _ _ => rfl) fun q hq => hδ q (by omega)]
    exact hM δ'
  · rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right hδ0 (abs_nonneg y)

end SpinGlasses
