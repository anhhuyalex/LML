/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# The Laplace transform of a nonnegative variable and its variance

For a nonnegative random variable `V` with mean `v`, the number `𝔼 exp (-V)` lies between
`exp (-v)` and `exp (-v) + Var V / 2`. The upper bound is quadratic in the fluctuation of `V`; the
bound `|𝔼 exp (-V) - exp (-v)| ≤ 𝔼 |V - v|` is only linear.

These bounds measure how far a Gaussian law with a random variance is from the Gaussian law with
the mean variance.

## Main results

* `Real.exp_neg_le_tangent_add_sq`: `exp (-x) ≤ exp (-v) - exp (-v) (x - v) + (x - v) ^ 2 / 2`
  for `x, v ≥ 0`.
* `ProbabilityTheory.integral_exp_neg_sub_exp_neg_integral_mem_Icc`: the two bounds with the
  variance.
* `ProbabilityTheory.abs_integral_exp_neg_sub_exp_neg_integral_le`: the bound with the mean absolute
  deviation.
* `ProbabilityTheory.variance_sum_le_mul_sq_sum`: if `Var X_j ≤ c v_j ^ 2` with `v_j ≥ 0`, then
  `Var ∑ X_j ≤ c (∑ v_j) ^ 2`, without independence.
-/

@[expose] public section

open MeasureTheory

/-- **Tangent line with a quadratic remainder:** on the nonnegative half-line the second derivative
of `x ↦ exp (-x)` is at most one. -/
theorem Real.exp_neg_le_tangent_add_sq {x v : ℝ} (hx : 0 ≤ x) (hv : 0 ≤ v) :
    exp (-x) ≤ exp (-v) - exp (-v) * (x - v) + (x - v) ^ 2 / 2 := by
  have hd (y : ℝ) : HasDerivAt (fun y => exp (-v) - exp (-v) * (y - v) + (y - v) ^ 2 / 2 - exp (-y))
      (y - v - (exp (-v) - exp (-y))) y := by
    have h1 := (hasDerivAt_id y).sub_const v
    have h2 := (((h1.const_mul (exp (-v))).const_sub (exp (-v))).add ((h1.pow 2).div_const 2)).sub
      (hasDerivAt_id y).neg.exp
    refine h2.congr_deriv ?_
    simp
    ring
  have hlip {y : ℝ} (hy : 0 ≤ y) : |exp (-v) - exp (-y)| ≤ |y - v| := by
    have h := Real.abs_exp_sub_exp_le (neg_nonpos.2 hv) (neg_nonpos.2 hy)
    rwa [exp_zero, one_mul, neg_sub_neg] at h
  have hc : Continuous fun y => exp (-v) - exp (-v) * (y - v) + (y - v) ^ 2 / 2 - exp (-y) :=
    continuous_iff_continuousAt.2 fun y => (hd y).continuousAt
  rcases le_total v x with h | h
  · have hm := monotoneOn_of_deriv_nonneg (convex_Icc v x) hc.continuousOn
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => by
        rw [interior_Icc] at hy
        have := (abs_le.1 ((hlip (hv.trans hy.1.le)).trans_eq (abs_of_pos (sub_pos.2 hy.1)))).2
        rw [(hd y).deriv]
        linarith
    have := hm (Set.left_mem_Icc.2 h) (Set.right_mem_Icc.2 h) h
    simp only [sub_self, mul_zero, sub_zero] at this
    linarith
  · have hm := antitoneOn_of_deriv_nonpos (convex_Icc x v) hc.continuousOn
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => by
        rw [interior_Icc] at hy
        have := (abs_le.1 ((hlip (hx.trans hy.1.le)).trans_eq (abs_of_neg (sub_neg.2 hy.2)))).1
        rw [(hd y).deriv]
        linarith
    have := hm (Set.left_mem_Icc.2 h) (Set.right_mem_Icc.2 h) h
    simp only [sub_self, mul_zero, sub_zero] at this
    linarith

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The exponential of minus a nonnegative variable is integrable. -/
theorem integrable_exp_neg_of_nonneg [IsFiniteMeasure P] {V : Ω → ℝ} (hV : AEStronglyMeasurable V P)
    (hV0 : 0 ≤ᵐ[P] V) : Integrable (fun ω => Real.exp (-V ω)) P := by
  refine .of_bound (Real.continuous_exp.comp_aestronglyMeasurable hV.neg) 1 ?_
  filter_upwards [hV0] with ω h
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 h)

/-- **The Laplace transform at one of a nonnegative variable** exceeds `exp (-𝔼 V)` by at most half
of the variance. The lower bound is Jensen's inequality. -/
theorem integral_exp_neg_sub_exp_neg_integral_mem_Icc [IsProbabilityMeasure P] {V : Ω → ℝ}
    (hV : MemLp V 2 P) (hV0 : 0 ≤ᵐ[P] V) :
    ∫ ω, Real.exp (-V ω) ∂P - Real.exp (-∫ ω, V ω ∂P) ∈ Set.Icc 0 (variance V P / 2) := by
  have hi := hV.integrable one_le_two
  have he := integrable_exp_neg_of_nonneg hi.1 hV0
  have hv := integral_nonneg_of_ae hV0
  set v := ∫ ω, V ω ∂P with hvdef
  have hc : Integrable (fun ω => V ω - v) P := hi.sub (integrable_const v)
  have hsq : Integrable (fun ω => (V ω - v) ^ 2) P := (hV.sub (memLp_const v)).integrable_sq
  have hc0 : ∫ ω, (V ω - v) ∂P = 0 := by
    rw [integral_sub hi (integrable_const v), integral_const, probReal_univ, one_smul, sub_self]
  have hlin : Integrable (fun ω => Real.exp (-v) - Real.exp (-v) * (V ω - v)) P :=
    (integrable_const _).sub (hc.const_mul _)
  have hint : ∫ ω, (Real.exp (-v) - Real.exp (-v) * (V ω - v)) ∂P = Real.exp (-v) := by
    rw [integral_sub (integrable_const _) (hc.const_mul _), integral_const_mul, hc0]
    simp
  refine ⟨sub_nonneg.2 ?_, ?_⟩
  · refine hint.symm.trans_le (integral_mono hlin he fun ω => ?_)
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(V ω - v))) (Real.exp_pos (-v)).le
    rw [← Real.exp_add, show -v + -(V ω - v) = -V ω by ring] at h
    linarith
  · have h := integral_mono_ae he (hlin.add (hsq.div_const 2)) (by
      filter_upwards [hV0] with ω h using Real.exp_neg_le_tangent_add_sq h hv)
    simp only [Pi.add_apply] at h
    rw [integral_add hlin (hsq.div_const 2), hint, integral_div] at h
    rw [variance_eq_integral hi.aemeasurable]
    linarith

/-- The Laplace transform at one of a nonnegative variable differs from `exp (-𝔼 V)` by at most the
mean absolute deviation. -/
theorem abs_integral_exp_neg_sub_exp_neg_integral_le [IsProbabilityMeasure P] {V : Ω → ℝ}
    (hV : Integrable V P) (hV0 : 0 ≤ᵐ[P] V) :
    |∫ ω, Real.exp (-V ω) ∂P - Real.exp (-∫ ω, V ω ∂P)| ≤ ∫ ω, |V ω - ∫ ω', V ω' ∂P| ∂P := by
  have hv := integral_nonneg_of_ae hV0
  set v := ∫ ω, V ω ∂P
  have he := integrable_exp_neg_of_nonneg hV.1 hV0
  have h : ∫ ω, Real.exp (-V ω) ∂P - Real.exp (-v) =
      ∫ ω, (Real.exp (-V ω) - Real.exp (-v)) ∂P := by
    rw [integral_sub he (integrable_const _)]
    simp
  rw [h, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (g := fun ω => |V ω - v|)
    (hV.sub (integrable_const v)).abs ?_
  filter_upwards [hV0] with ω h
  have := Real.abs_exp_sub_exp_le (neg_nonpos.2 h) (neg_nonpos.2 hv)
  rwa [Real.exp_zero, one_mul, neg_sub_neg, abs_sub_comm v] at this

/-- **Standard deviations are subadditive.** If `Var X_j ≤ c v_j ^ 2` with `v_j ≥ 0`, then
`Var (∑ X_j) ≤ c (∑ v_j) ^ 2`. The variables need not be independent. -/
theorem variance_sum_le_mul_sq_sum [IsFiniteMeasure P] {ι : Type*} {s : Finset ι} {X : ι → Ω → ℝ}
    (hX : ∀ i ∈ s, MemLp (X i) 2 P) {c : ℝ} {v : ι → ℝ} (hv : ∀ i ∈ s, 0 ≤ v i)
    (h : ∀ i ∈ s, variance (X i) P ≤ c * v i ^ 2) :
    variance (fun ω => ∑ i ∈ s, X i ω) P ≤ c * (∑ i ∈ s, v i) ^ 2 := by
  wlog hc : 0 ≤ c generalizing c
  · have hc' := (not_le.1 hc).le
    have h0 : ∀ i ∈ s, v i = 0 := fun i hi => by
      have := (variance_nonneg (X i) P).trans (h i hi)
      exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm (by nlinarith) (sq_nonneg _))
    have := this (c := 0) (fun i hi => (h i hi).trans (by simp [h0 i hi])) le_rfl
    simpa [Finset.sum_eq_zero h0] using this
  rw [variance_fun_sum' hX, sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hs {k : ι} (hk : k ∈ s) : √(variance (X k) P) ≤ √c * v k := by
    rw [← Real.sqrt_sq (hv k hk), ← Real.sqrt_mul hc]
    exact Real.sqrt_le_sqrt (h k hk)
  refine (le_abs_self _).trans
    ((abs_covariance_le_sqrt_variance_mul_sqrt_variance (hX i hi) (hX j hj)).trans ?_)
  refine (mul_le_mul (hs hi) (hs hj) (Real.sqrt_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg c) (hv i hi))).trans_eq ?_
  rw [mul_mul_mul_comm, Real.mul_self_sqrt hc]

end ProbabilityTheory
