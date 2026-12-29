/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogCoshShift
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.DerivSecondMomentOfWeight
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.SecondMomentContinuity
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LogMeanExpIntegrable

/-!
# The second moment of the derivative at the final time

For the terminal function `f x = log (2 cosh (x + h))` the derivative is `tanh (x + h)`, and its
square is smaller than `1`. This file bounds the tilted mean of the square at the final time `T`
away from `1`, uniformly in the weights: it is at most `1 - exp (-T) * (1 - tanh² h)`.

The number `1 - tanh²` is `4 exp (-2 f)`. The tilted mean of `exp (-2 f)` is at least
`exp (U(-f) - U(f))`, where `U` is the recursion. Gaussian smoothing adds at most `T / 2` to
`f`, for all weights in `[0, 1]`.

## Main results

* `SpinGlasses.parisiRecursion_le_add_sum`, `SpinGlasses.neg_sub_sum_le_parisiRecursion_neg`: the
  growth of the recursion for a function with `𝔼 exp f (x + d Z) ≤ exp (f x + κ d²)`.
* `SpinGlasses.exp_neg_le_parisiRecursionMean_exp_neg_two_mul`: the tilted mean of `exp (-2 f)`.
* `SpinGlasses.parisiDerivSecondMoment_log_cosh_le`,
  `SpinGlasses.parisiDerivSecondMomentOfWeight_log_cosh_le`: the bounds for `log (2 cosh (x + h))`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set

namespace SpinGlasses

variable {f w : ℝ → ℝ} {κ h T : ℝ}

section Growth

variable (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
  (hE : ∀ x d, ∫ y, Real.exp (f (x + d * y)) ∂gaussianReal 0 1 ≤ Real.exp (f x + κ * d ^ 2))
include hf hO hE

/-- If Gaussian smoothing of `exp f` with the variance `d²` multiplies it by at most
`exp (κ d²)`, then the recursion adds at most `κ` times the total variance to `f`, for weights in
`[0, 1]`. -/
theorem parisiRecursion_le_add_sum : ∀ {r : ℕ} {ζ : ℕ → ℝ} (δ : ℕ → ℝ),
    (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) → ∀ x,
      parisiRecursion f r ζ δ x ≤ f x + κ * ∑ p ∈ Finset.range r, δ p ^ 2
  | 0, _, _, _, x => by simp [parisiRecursion_zero]
  | r + 1, ζ, δ, hζ, x => by
    have hm := measurable_parisiRecursion hf r (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have hU := isBigO_parisiRecursion hf hO r (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have hi := integrable_exp_mul_comp_gaussianReal_of_isBigO hm hU 1 x (δ 0)
    have hi' := integrable_exp_mul_comp_gaussianReal_of_isBigO hf hO 1 x (δ 0)
    simp only [one_mul] at hi hi'
    rw [parisiRecursion_succ, Finset.sum_range_succ']
    refine (logMeanExp_le_log_integral_exp (integrable_comp_gaussianReal_of_isBigO hm hU x _) hi
      (hζ 0 r.succ_pos)).trans ((Real.log_le_iff_le_exp (integral_exp_pos hi)).2 ?_)
    calc _ ≤ ∫ y, Real.exp (f (x + δ 0 * y)) * Real.exp (κ * ∑ p ∈ Finset.range r, δ (p + 1) ^ 2)
          ∂gaussianReal 0 1 := integral_mono hi (hi'.mul_const _) fun y => by
            rw [← Real.exp_add]
            exact Real.exp_le_exp.2 (parisiRecursion_le_add_sum (fun p => δ (p + 1))
              (fun p hp => hζ _ (Nat.succ_lt_succ hp)) _)
      _ ≤ Real.exp (f x + κ * δ 0 ^ 2) * Real.exp (κ * ∑ p ∈ Finset.range r, δ (p + 1) ^ 2) := by
        rw [integral_mul_const]
        exact mul_le_mul_of_nonneg_right (hE x (δ 0)) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; ring_nf

/-- In the situation of `parisiRecursion_le_add_sum`, the recursion of `-f` is at least `-f` minus
`κ` times the total variance. -/
theorem neg_sub_sum_le_parisiRecursion_neg : ∀ {r : ℕ} {ζ : ℕ → ℝ} (δ : ℕ → ℝ),
    (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) → ∀ x,
      -f x - κ * ∑ p ∈ Finset.range r, δ p ^ 2 ≤ parisiRecursion (fun x => -f x) r ζ δ x
  | 0, _, _, _, x => by simp [parisiRecursion_zero]
  | r + 1, ζ, δ, hζ, x => by
    have hn : Measurable fun x => -f x := hf.neg
    have hm := measurable_parisiRecursion hn r (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have hU := isBigO_parisiRecursion hn hO.neg_left r (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have hi := integrable_exp_mul_comp_gaussianReal_of_isBigO hm hU 1 x (δ 0)
    have hi' := integrable_exp_mul_comp_gaussianReal_of_isBigO hf hO 1 x (δ 0)
    have h1 := integrable_comp_gaussianReal_of_isBigO hf hO x (δ 0)
    have h2 := integrable_comp_gaussianReal_of_isBigO hm hU x (δ 0)
    simp only [one_mul] at hi hi'
    have h3 : ∫ y, f (x + δ 0 * y) ∂gaussianReal 0 1 ≤ f x + κ * δ 0 ^ 2 :=
      (integral_le_logMeanExp h1 hi' (right_mem_Icc.2 zero_le_one)).trans (by
        rw [logMeanExp_one]
        exact (Real.log_le_iff_le_exp (integral_exp_pos hi')).2 (hE x (δ 0)))
    have h4 := integral_mono (h1.neg.sub (integrable_const (κ * ∑ p ∈ Finset.range r,
      δ (p + 1) ^ 2))) h2 fun y => neg_sub_sum_le_parisiRecursion_neg (fun p => δ (p + 1))
        (fun p hp => hζ _ (Nat.succ_lt_succ hp)) (x + δ 0 * y)
    rw [integral_sub' h1.neg (integrable_const _), integral_neg'] at h4
    simp only [integral_const, probReal_univ, one_smul] at h4
    rw [parisiRecursion_succ, Finset.sum_range_succ']
    refine le_trans ?_ (integral_le_logMeanExp h2 hi (hζ 0 r.succ_pos))
    linarith

/-- The tilted mean of `exp (-2 min(f, n))`. -/
private theorem exp_neg_le_parisiRecursionMean_exp_neg_two_mul_min (h0 : ∀ x, 0 ≤ f x) {r : ℕ}
    {ζ : ℕ → ℝ} (δ : ℕ → ℝ) (hζ : ∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) (x : ℝ) (n : ℕ) :
    Real.exp (-(2 * f x) - 2 * κ * ∑ p ∈ Finset.range r, δ p ^ 2) ≤
      parisiRecursionMean f (fun x => Real.exp (-(2 * min (f x) n))) r ζ δ x := by
  have hBm : Measurable fun x => -(2 * min (f x) n) := by fun_prop
  have hB (x : ℝ) : |-(2 * min (f x) n)| ≤ 2 * n := by
    rw [abs_neg, abs_of_nonneg (mul_nonneg zero_le_two (le_min (h0 x) n.cast_nonneg))]
    linarith [min_le_right (f x) n]
  have h1 := parisiRecursion_add_sub_le_log_parisiRecursionMean_exp hf hO hBm hB δ hζ x
  have h2 := parisiRecursion_le_parisiRecursion (r := r) (ζ := ζ) (f := fun x => -f x)
    (g := fun x => f x + -(2 * min (f x) n)) hf.neg hO.neg_left (hf.add hBm)
    (hO.add (isBigO_one_add_abs_of_forall_abs_le hB)) (fun x => by linarith [min_le_left (f x) n])
    δ (fun _ _ => le_rfl) x
  have h3 := neg_sub_sum_le_parisiRecursion_neg hf hO hE δ hζ x
  have h4 := parisiRecursion_le_add_sum hf hO hE δ hζ x
  have hpos : 0 < parisiRecursionMean f (fun x => Real.exp (-(2 * min (f x) n))) r ζ δ x :=
    (Real.exp_pos _).trans_le (exp_neg_le_parisiRecursionMean_exp hf hO hBm hB r ζ δ x)
  exact (Real.le_log_iff_exp_le hpos).1 (le_trans (by linarith) h1)

/-- **The tilted mean of `exp (-2 f)`,** for a nonnegative function `f` in the situation of
`parisiRecursion_le_add_sum`, is at least `exp (-2 f)` times `exp (-2 κ T)`, where `T` is the total
variance. -/
theorem exp_neg_le_parisiRecursionMean_exp_neg_two_mul (h0 : ∀ x, 0 ≤ f x) {r : ℕ} {ζ : ℕ → ℝ}
    (δ : ℕ → ℝ) (hζ : ∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    Real.exp (-(2 * f x) - 2 * κ * ∑ p ∈ Finset.range r, δ p ^ 2) ≤
      parisiRecursionMean f (fun x => Real.exp (-(2 * f x))) r ζ δ x := by
  have hb {y : ℝ} (hy : 0 ≤ y) : |Real.exp (-(2 * y))| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    linarith
  have hone (x : ℝ) : |(fun _ => (1 : ℝ)) x| ≤ 1 := by simp
  have hlim : Tendsto (fun n : ℕ => parisiRecursionMean f (fun x => Real.exp (-(2 * f x))) r ζ δ x
      + Real.exp (-n)) atTop
        (𝓝 (parisiRecursionMean f (fun x => Real.exp (-(2 * f x))) r ζ δ x)) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_add
      (parisiRecursionMean f (fun x => Real.exp (-(2 * f x))) r ζ δ x)
  -- `exp (-2 min f n)` is at most `exp (-2 f) + exp (-n)`
  refine ge_of_tendsto' hlim fun n =>
    (exp_neg_le_parisiRecursionMean_exp_neg_two_mul_min hf hO hE h0 δ hζ x n).trans ?_
  have h5 := parisiRecursionMean_mono hf hO (A := fun x => Real.exp (-(2 * min (f x) n)))
    (B := fun x => Real.exp (-(2 * f x)) + Real.exp (-n) * 1) (D := 1 + 1) (by fun_prop)
    (fun x => hb (le_min (h0 x) n.cast_nonneg)) (by fun_prop)
    (fun x => (abs_add_le _ _).trans (add_le_add (hb (h0 x)) (by
      rw [mul_one, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; simp))) (fun x => by
        rcases le_total (f x) n with h | h
        · rw [min_eq_left h]
          linarith [Real.exp_pos (-n)]
        · rw [min_eq_right h, mul_one]
          linarith [Real.exp_pos (-(2 * f x)), Real.exp_le_exp.2
            (show -(2 * (n : ℝ)) ≤ -n by linarith [n.cast_nonneg (α := ℝ)])]) r ζ δ x
  rwa [parisiRecursionMean_add_const_mul hf hO (by fun_prop) (fun x => hb (h0 x)) measurable_const
    hone, parisiRecursionMean_const hf hO, mul_one] at h5

end Growth

/-- **The second moment of `tanh` at the final level,** for the terminal function
`log (2 cosh (x + h))` and for all weights in `[0, 1]`. -/
theorem parisiDerivSecondMoment_log_cosh_le (h : ℝ) {r : ℕ} {ζ : ℕ → ℝ} (δ : ℕ → ℝ)
    (hζ : ∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    parisiDerivSecondMoment (fun x => Real.log (2 * Real.cosh (x + h))) r ζ δ r x ≤
      1 - Real.exp (-∑ p ∈ Finset.range r, δ p ^ 2) * (1 - Real.tanh (x + h) ^ 2) := by
  obtain ⟨hf, hD, -⟩ := Real.log_two_mul_cosh_add_derivative_bounds h
  set f : ℝ → ℝ := fun x => Real.log (2 * Real.cosh (x + h)) with hfd
  have hm := hf.continuous.measurable
  have hO := (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
  have h0 (x : ℝ) : 0 ≤ f x := Real.log_nonneg (by linarith [Real.one_le_cosh (x + h)])
  have hexp (x : ℝ) : Real.exp (-(2 * f x)) = (1 - Real.tanh (x + h) ^ 2) / 4 := by
    have hc := Real.cosh_pos (x + h)
    have hexpf : Real.exp (f x) = 2 * Real.cosh (x + h) := Real.exp_log (by positivity)
    rw [Real.exp_neg, two_mul, Real.exp_add]
    rw [hexpf, Real.one_sub_tanh_sq]
    field_simp
    norm_num
  have hE (x d : ℝ) : ∫ y, Real.exp (f (x + d * y)) ∂gaussianReal 0 1 ≤
      Real.exp (f x + 1 / 2 * d ^ 2) := by
    have hi := integrable_exp_mul_comp_gaussianReal_of_isBigO hm hO 1 x d
    simp only [one_mul] at hi
    refine (Real.log_le_iff_le_exp (integral_exp_pos hi)).1 (le_of_eq ?_)
    have h1 := parisiRecursion_eq_of_sum_sq_eq hm hO (r := 1) (r' := 1) (ζ := fun _ => 1)
      (ζ' := fun _ => 1) (δ := fun _ => d) (δ' := fun _ => √(d ^ 2)) (fun _ _ => rfl)
      (fun _ _ => rfl) (by simp [Real.sq_sqrt (sq_nonneg d)])
    have h2 := congrFun h1 x
    simp only [parisiRecursion_succ, parisiRecursion_zero, logMeanExp_one] at h2
    rw [h2]
    have h3 := congrFun (log_integral_exp_log_two_mul_cosh_add h (sq_nonneg d)) x
    exact h3.trans (by rw [hfd]; ring)
  have key := exp_neg_le_parisiRecursionMean_exp_neg_two_mul hm hO hE h0 δ hζ x
  have hone (x : ℝ) : |(fun _ => (1 : ℝ)) x| ≤ 1 := by simp
  have hsq (x : ℝ) : |Real.exp (-(2 * f x))| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    linarith [h0 x]
  have e : (fun z => deriv f z ^ 2) = fun z => 1 + -4 * Real.exp (-(2 * f z)) := by
    funext z
    rw [hexp, hfd, (((Real.hasDerivAt_log_two_mul_cosh (z + h)).comp_add_const z h)).deriv]
    ring
  rw [parisiDerivSecondMoment_def]
  simp only [Nat.sub_self, parisiRecursion_zero]
  rw [e, parisiRecursionMean_add_const_mul hm hO measurable_const hone (by fun_prop) hsq,
    parisiRecursionMean_const hm hO]
  have hexponent : -(2 * f x) - 2 * (1 / 2) * ∑ p ∈ Finset.range r, δ p ^ 2 =
    -∑ p ∈ Finset.range r, δ p ^ 2 + -(2 * f x) := by ring
  rw [hexponent, Real.exp_add, hexp] at key
  linarith

/-- **The second moment of `tanh` at the final time is bounded away from `1`,** uniformly in the
weight function. -/
theorem parisiDerivSecondMomentOfWeight_log_cosh_le (h : ℝ) (hT : 0 < T)
    (hw : MonotoneOn w (Icc 0 T)) (hw01 : MapsTo w (Icc 0 T) (Icc 0 1)) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    parisiDerivSecondMomentOfWeight (fun x => Real.log (2 * Real.cosh (x + h))) T w t ≤
      1 - Real.exp (-T) * (1 - Real.tanh h ^ 2) := by
  obtain ⟨hf, hD, hf', hD₂, -⟩ := Real.log_two_mul_cosh_add_derivative_bounds h
  have hTT := right_mem_Icc.2 hT.le
  refine (monotoneOn_parisiDerivSecondMomentOfWeight hf hD hf' hD₂ hw hw01 ht hTT ht.2).trans
    (le_of_tendsto (tendsto_parisiDerivSecondMomentOfWeight hf hD hf' hD₂ hw hw01 hTT) ?_)
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (0 : ℝ) < N := by positivity
  have h1 := parisiDerivSecondMoment_log_cosh_le h (r := N) (ζ := fun p => w (p * (T / N)))
    (fun _ => √(T / N)) (fun p hp => hw01 ⟨by positivity, (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 hp.le) (by positivity)).trans_eq (mul_div_cancel₀ T hN'.ne')⟩) 0
  have hvar : ∑ _p ∈ Finset.range N, √(T / N) ^ 2 = T := by
    rw [Finset.sum_const, Finset.card_range, Real.sq_sqrt (by positivity), nsmul_eq_mul]
    exact mul_div_cancel₀ T hN'.ne'
  rw [hvar, zero_add] at h1
  rwa [show T / (T / N) = N by field_simp, Nat.floor_natCast]

end SpinGlasses
