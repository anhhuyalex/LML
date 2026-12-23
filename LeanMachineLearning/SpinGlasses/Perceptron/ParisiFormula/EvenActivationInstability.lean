/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetricInstability
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.TanhSecondMoment
import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianLogMeanExp
import TauCeti.Probability.Distributions.Gaussian.Poincare

/-!
# Replica symmetry fails for even activations

Let `F x = log 𝔼 exp f(x + √(1 - q) ξ)`. If a constant overlap path `q = 𝔼 tanh² (z √r)` with
`r > 0` minimizes the variational formula of the Ising perceptron, then `r ≤ α 𝔼 F'(√q z)²`, which
is one half of the second replica-symmetric equation. For an even activation `f` the function `F'`
is odd, and the Gaussian Poincaré inequality gives `𝔼 F'(√q z)² ≤ q 𝔼 F''(√q z)²`. The
corresponding inequality for `tanh` is strict: `q < r 𝔼 (1 - tanh² (z √r))²`. The product of the
three inequalities is

`1 < α 𝔼 F''(√q z)² 𝔼 (1 - tanh² (z √r))²`,

so the constant path is beyond the Almeida–Thouless line and is not a minimizer. Hence, for an even
activation, the only constant path that can be a minimizer is `0`, and it is not one if
`α F''(0)² > 1`. No numerical computation is needed.

The example is `f x = log cosh (β x)`, where `F''(0) = β²`. For this activation the partition
function of the perceptron is the one of a bipartite model with two groups of `±1` spins. So for
`α β⁴ > 1` no constant path is a minimizer.

## Main results

* `SpinGlasses.le_mul_integral_deriv_sq_of_const_minimizer`: a constant minimizer satisfies
  `r ≤ α 𝔼 F'(√q z)²`, for every activation of bounded oscillation.
* `SpinGlasses.one_lt_mul_integral_mul_integral_of_even`: for an even activation this inequality
  implies the instability condition.
* `SpinGlasses.perceptronParisiValue_lt_const_of_even`: for an even activation a constant path
  `q > 0` is not a minimizer, and `q = 0` is not one if `α F''(0)² > 1`.
* `SpinGlasses.perceptronParisiValue_lt_const_log_cosh`: the example `f x = log cosh (β x)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

variable {f : ℝ → ℝ} {C α β q r : ℝ}

/-! ### The derivative of the recursion along constant paths -/

/-- A function of bounded oscillation has linear growth. -/
private theorem isBigO_one_add_abs_of_oscillation (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) :
    f =O[⊤] fun x => 1 + |x| :=
  Asymptotics.isBigO_top.2 ⟨|f 0| + |C|, fun x => by
    have h1 := (hC x 0).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    have h2 := abs_sub_abs_le_abs_sub (f x) (f 0)
    rw [sub_zero] at h1
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    nlinarith [mul_nonneg (abs_nonneg (f 0)) (abs_nonneg x)]⟩

/-- The second moment of the first derivative at a constant path `s`: it is `𝔼 F'(√s z)²` for
`F x = log 𝔼 exp f(x + √(T - s) ξ)`. -/
theorem stepPathDerivSecondMoment_const (f : ℝ → ℝ) (T s : ℝ) :
    stepPathDerivSecondMoment f T 1 (fun p => p) (fun p => if p = 0 then 0 else s) 1 =
      ∫ z, deriv (fun x => Real.log (∫ y, Real.exp (f (x + √(T - s) * y)) ∂gaussianReal 0 1))
        (√s * z) ^ 2 ∂gaussianReal 0 1 := by
  rw [stepPathDerivSecondMoment_def, parisiDerivSecondMoment_def, parisiRecursionMean_succ]
  have e : parisiRecursion f 1 (fun p => ((0 + 1 + p : ℕ) : ℝ)) (fun p => √(Function.update
      (fun p => if p = 0 then 0 else s) (1 + 1) T (0 + 1 + p + 1) -
        if 0 + 1 + p = 0 then 0 else s)) = fun x =>
          Real.log (∫ y, Real.exp (f (x + √(T - s) * y)) ∂gaussianReal 0 1) := funext fun x => by
    simp [parisiRecursion_succ, parisiRecursion_zero, logMeanExp_one]
  rw [e]
  simp [parisiRecursionMean_zero]

/-- **The derivative of the recursion along the constant paths** `a q` at `a = 1`, for an activation
of bounded oscillation, which may be discontinuous. -/
theorem hasDerivWithinAt_stepPathRecursion_const (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (hq : 0 ≤ q) (hq1 : q < 1) :
    HasDerivWithinAt (fun a =>
      stepPathRecursion f 1 1 (fun p => p) (fun p => if p = 0 then 0 else a * q))
      (-(q * ∫ z, deriv (fun x => Real.log (∫ y, Real.exp (f (x + √(1 - q) * y))
        ∂gaussianReal 0 1)) (√q * z) ^ 2 ∂gaussianReal 0 1) / 2) (Icc 0 1) 1 := by
  obtain ⟨h1, D, D₂, h2⟩ := exists_bounds_deriv_log_integral_exp_comp_add_gaussianReal hf hC
    (s := √(1 - q)) (Real.sqrt_pos.2 (sub_pos.2 hq1)).ne'
  obtain ⟨h3, -, h4⟩ := (contDiff_succ_iff_deriv (n := 1)).1 h1
  have h5 := h4.differentiable one_ne_zero
  have hO := isBigO_one_add_abs_of_oscillation hC
  have h := hasDerivWithinAt_stepPathRecursion_segment h3 (fun x => (h2 x).1) h5
    (fun x => (h2 x).2) (isStepPath_const le_rfl) (isStepPath_const hq) (T := q)
    (by simpa using hq) (by simp) (right_mem_Icc.2 zero_le_one)
  have e (a : ℝ) : (fun p : ℕ => (if p = 0 then 0 else 0) +
      a * ((if p = 0 then 0 else q) - if p = 0 then 0 else 0)) =
        fun p => if p = 0 then 0 else a * q := funext fun p => by split_ifs <;> simp
  simp only [e] at h
  simp only [Finset.sum_range_one, one_mul, stepPathDerivSecondMoment_const, sub_self,
    Real.sqrt_zero, zero_mul, add_zero, integral_const, probReal_univ, one_smul, Real.log_exp,
    zero_add, one_ne_zero, ite_false, sub_zero, Nat.cast_one, Nat.cast_zero] at h
  refine h.congr (fun a ha => ?_) ?_
  · exact stepPathRecursion_eq_of_smoothing hf hO (isStepPath_const (mul_nonneg ha.1 hq))
      (by simpa using mul_le_of_le_one_left hq ha.2) hq1.le
  · exact stepPathRecursion_eq_of_smoothing hf hO (isStepPath_const (mul_nonneg zero_le_one hq))
      (by simp) hq1.le

/-! ### One half of the second replica-symmetric equation -/

/-- **A constant minimizer satisfies one half of the second replica-symmetric equation.** Let
`r > 0` and `q = 𝔼 tanh² (z √r)`, and let the variational value be attained at the constant path
`q`. Then `r ≤ α 𝔼 F'(√q z)²` for `F x = log 𝔼 exp f(x + √(1 - q) ξ)`. -/
theorem le_mul_integral_deriv_sq_of_const_minimizer (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (hα : 0 ≤ α) (hr : 0 < r)
    (hq : q = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1)
    (hmin : ((α * stepPathRecursion f 1 1 (fun p => p) (fun p => if p = 0 then 0 else q) : ℝ) :
      EReal) + isingEntropy (stepPath 1 (fun p => p) (fun p => if p = 0 then 0 else q)) ≤
        perceptronParisiValue f α) :
    r ≤ α * ∫ z, deriv (fun x => Real.log (∫ y, Real.exp (f (x + √(1 - q) * y))
      ∂gaussianReal 0 1)) (√q * z) ^ 2 ∂gaussianReal 0 1 := by
  have hq01 : q ∈ Ioo (0 : ℝ) 1 := hq ▸ integral_tanh_sq_sqrt_mem_Ioo hr
  have hO := isBigO_one_add_abs_of_oscillation hC
  obtain ⟨hi, he⟩ := integrable_and_integrable_exp_of_isBigO hf hO
  set V : ℝ → ℝ := fun a =>
    stepPathRecursion f 1 1 (fun p => p) (fun p => if p = 0 then 0 else a * q) with hV
  have hd := hasDerivWithinAt_stepPathRecursion_const hf hC hq01.1.le hq01.2
  refine le_of_forall_lt_imp_le_of_dense fun ρ hρ => ?_
  rcases lt_or_ge ρ 0 with hρ0 | hρ0
  · exact hρ0.le.trans (mul_nonneg hα (integral_nonneg fun _ => sq_nonneg _))
  have hlt : ∫ z, Real.tanh (z * √ρ) ^ 2 ∂gaussianReal 0 1 < q :=
    hq ▸ strictMonoOn_integral_tanh_sq_sqrt hρ0 hr.le hρ
  -- the comparison with the path `a q` for `a < 1` close to `1`
  have hev : ∀ᶠ a in 𝓝[Icc 0 1 \ {1}] (1 : ℝ), α * slope V 1 a ≤ -(ρ * q) / 2 := by
    have h1 : ∀ᶠ a in 𝓝 (1 : ℝ), ∫ z, Real.tanh (z * √ρ) ^ 2 ∂gaussianReal 0 1 < a * q :=
      ((continuous_mul_const q).tendsto 1).eventually_const_lt (by rwa [one_mul])
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with a h2 h3
    have ha1 : a < 1 := h3.1.2.lt_of_ne h3.2
    have ha : a * q ≤ q := mul_le_of_le_one_left hq01.1.le h3.1.2
    obtain ⟨t, ht, hta⟩ := intermediate_value_Icc hρ.le
      (continuous_integral_tanh_sq_sqrt (gaussianReal 0 1)).continuousOn
      ⟨h2.le, ha.trans_eq hq⟩
    have ht0 : 0 ≤ t := hρ0.trans ht.1
    have h4 := perceptronParisiValue_le_perceptronRSFunctional_sub_log_two hf hi he hα ht0 hta.symm
    have h5 := (perceptronRSFunctional_sub_log_two_le f α ht0 hq01.1.le).trans hmin
    rw [EReal.coe_le_coe_iff] at h5
    have h6 := h5.trans h4
    rw [perceptronRSFunctional_eq_stepPathRecursion_add f α ht0 hq01.1.le,
      perceptronRSFunctional_eq_stepPathRecursion_add f α ht0 (mul_nonneg h3.1.1 hq01.1.le)] at h6
    have h7 : V 1 = stepPathRecursion f 1 1 (fun p => p) (fun p => if p = 0 then 0 else q) := by
      simp [hV]
    have h8 : α * (V a - V 1) ≥ t * q * (1 - a) / 2 := by
      rw [h7]
      simp only [hV]
      linarith
    have h9 : ρ * q * (1 - a) ≤ t * q * (1 - a) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht.1 hq01.1.le) (sub_nonneg.2 ha1.le)
    rw [slope_def_field, ← mul_div_assoc, div_le_iff_of_neg (sub_neg.2 ha1)]
    linarith
  have hne : (𝓝[Icc 0 1 \ {1}] (1 : ℝ)).NeBot := by
    rw [Icc_sdiff_right]
    exact right_nhdsWithin_Ico_neBot zero_lt_one
  have h := le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.1 hd).const_mul α) hev
  refine le_of_mul_le_mul_right ?_ hq01.1
  linarith

/-! ### Even activations -/

/-- The mean of the square of the derivative of an even function, by the Gaussian Poincaré
inequality: `𝔼 F'(s z)² ≤ s² 𝔼 F''(s z)²`. -/
theorem integral_deriv_sq_le_of_even {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {D D₂ : ℝ}
    (hD : ∀ x, |deriv F x| ≤ D) (hD₂ : ∀ x, |deriv (deriv F) x| ≤ D₂) (he : ∀ x, F (-x) = F x)
    (s : ℝ) : ∫ z, deriv F (s * z) ^ 2 ∂gaussianReal 0 1 ≤
      s ^ 2 * ∫ z, deriv (deriv F) (s * z) ^ 2 ∂gaussianReal 0 1 := by
  obtain ⟨-, -, h1⟩ := (contDiff_succ_iff_deriv (n := 1)).1 hF
  have hodd (x : ℝ) : deriv F (-x) = -deriv F x := by
    have h := deriv_comp_neg (f := F) (x := x)
    rw [funext he] at h
    rw [h, neg_neg]
  have hd (z : ℝ) : deriv (fun z => deriv F (s * z)) z = s * deriv (deriv F) (s * z) := by
    have h := ((h1.differentiable one_ne_zero (s * z)).hasDerivAt.comp z
      ((hasDerivAt_id z).const_mul s)).deriv
    rw [mul_one, mul_comm] at h
    exact h
  have h := TauCeti.Probability.variance_le_integral_deriv_sq_gaussianReal
    (f := fun z => deriv F (s * z)) (h1.comp (contDiff_const.mul contDiff_id))
    ⟨D, fun z => hD _⟩ ⟨|s| * D₂, fun z => by
      rw [hd, abs_mul]; exact mul_le_mul_of_nonneg_left (hD₂ _) (abs_nonneg s)⟩
  have h0 : ∫ z, deriv F (s * z) ∂gaussianReal 0 1 = 0 := by
    have h2 := integral_neg_eq_self (fun z => deriv F (s * z)) (gaussianReal 0 1)
    simp only [mul_neg, hodd, integral_neg] at h2
    linarith
  have hm : Continuous fun z => deriv F (s * z) := h1.continuous.comp (continuous_const_mul s)
  rw [variance_of_integral_eq_zero hm.aemeasurable h0] at h
  simpa only [hd, mul_pow, integral_const_mul] using h

/-- **The instability condition holds at every solution for an even activation.** Let `f` be even
and of bounded oscillation, let `r > 0` and `q = 𝔼 tanh² (z √r)`, and let `r ≤ α 𝔼 F'(√q z)²`, for
example with equality, which is the second replica-symmetric equation. Then
`1 < α 𝔼 F''(√q z)² 𝔼 (1 - tanh² (z √r))²`. -/
theorem one_lt_mul_integral_mul_integral_of_even (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (heven : ∀ x, f (-x) = f x) (hα : 0 ≤ α)
    (hr : 0 < r) (hq : q = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1)
    (h : r ≤ α * ∫ z, deriv (fun x => Real.log (∫ y, Real.exp (f (x + √(1 - q) * y))
      ∂gaussianReal 0 1)) (√q * z) ^ 2 ∂gaussianReal 0 1) :
    1 < α * (∫ z, deriv (deriv fun x => Real.log (∫ y, Real.exp (f (x + √(1 - q) * y))
      ∂gaussianReal 0 1)) (√q * z) ^ 2 ∂gaussianReal 0 1) *
        ∫ z, (1 - Real.tanh (z * √r) ^ 2) ^ 2 ∂gaussianReal 0 1 := by
  have hq01 : q ∈ Ioo (0 : ℝ) 1 := hq ▸ integral_tanh_sq_sqrt_mem_Ioo hr
  obtain ⟨h1, D, D₂, h2⟩ := exists_bounds_deriv_log_integral_exp_comp_add_gaussianReal hf hC
    (s := √(1 - q)) (Real.sqrt_pos.2 (sub_pos.2 hq01.2)).ne'
  have h3 := integral_deriv_sq_le_of_even h1 (fun x => (h2 x).1) (fun x => (h2 x).2) (fun x => by
    rw [← integral_neg_eq_self _ (gaussianReal 0 1)]
    simp only [mul_neg, ← neg_add, heven]) √q
  have h4 := integral_tanh_sq_lt_sq_mul_integral (Real.sqrt_pos.2 hr).ne'
  rw [Real.sq_sqrt hq01.1.le] at h3
  simp only [mul_comm √r, Real.sq_sqrt hr.le, ← hq] at h4
  set A := ∫ z, deriv (deriv fun x => Real.log (∫ y, Real.exp (f (x + √(1 - q) * y))
      ∂gaussianReal 0 1)) (√q * z) ^ 2 ∂gaussianReal 0 1
  set B := ∫ z, (1 - Real.tanh (z * √r) ^ 2) ^ 2 ∂gaussianReal 0 1
  have h5 : r ≤ α * A * q := by linarith [mul_le_mul_of_nonneg_left h3 hα]
  have hA : 0 < α * A := pos_of_mul_pos_left (hr.trans_le h5) hq01.1.le
  have h6 := h5.trans_lt (mul_lt_mul_of_pos_left h4 hA)
  exact lt_of_mul_lt_mul_left (by linarith) hr.le

/-- Every number in `(0, 1)` is the overlap `𝔼 tanh² (z √r)` of some `r > 0`. -/
theorem exists_pos_integral_tanh_sq_sqrt_eq (hq : q ∈ Ioo (0 : ℝ) 1) :
    ∃ r > 0, q = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1 := by
  have hc := continuous_integral_tanh_sq_sqrt (gaussianReal 0 1)
  have h0 : ∀ᵐ z ∂gaussianReal 0 1, z ≠ 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
    exact Measure.ae_ne _ 0
  have hlim : Tendsto (fun r : ℝ => ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) atTop (𝓝 1) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := gaussianReal 0 1)
      (F := fun r z => Real.tanh (z * √r) ^ 2) (f := fun _ => (1 : ℝ)) (l := atTop) (fun _ => 1)
      (.of_forall fun r => by fun_prop)
      (.of_forall fun r => ae_of_all _ fun z => Real.abs_tanh_sq_le_one _) (integrable_const _)
      (h0.mono fun z hz => ?_)
    · simpa using h
    · have h1 := (Real.tendsto_tanh_atTop.comp
        (Real.tendsto_sqrt_atTop.const_mul_atTop (abs_pos.2 hz))).pow 2
      rw [one_pow] at h1
      refine h1.congr fun r => ?_
      rw [Function.comp_apply, ← abs_of_nonneg (Real.sqrt_nonneg r), ← abs_mul, ← Real.abs_tanh,
        sq_abs, abs_of_nonneg (Real.sqrt_nonneg r)]
  obtain ⟨R, hR, hR0⟩ := ((hlim.eventually_const_lt hq.2).and (eventually_ge_atTop 0)).exists
  obtain ⟨r, hr, hrq⟩ := intermediate_value_Icc hR0 hc.continuousOn ⟨by simpa using hq.1.le, hR.le⟩
  refine ⟨r, hr.1.lt_of_ne fun h => hq.1.ne' ?_, hrq.symm⟩
  rw [← hrq, ← h]
  simp

/-- **The entropy of the constant path** `1` is infinite. -/
theorem isingEntropy_const_one :
    isingEntropy (stepPath 1 (fun p => p) (fun p => if p = 0 then 0 else 1)) = ⊤ := by
  have hi : Integrable (fun z : ℝ => |z|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl).abs
  have hpos : 0 < ∫ z, |z| ∂gaussianReal 0 1 :=
    integral_pos_of_integrable_nonneg_ne_zero (x := 1) continuous_abs hi
      (fun z => abs_nonneg z) (by simp)
  refine (EReal.eq_top_iff_forall_lt _).2 fun y => ?_
  obtain ⟨r, hy, hr⟩ := (((Real.tendsto_sqrt_atTop.atTop_mul_const hpos).eventually_gt_atTop
    (y + Real.log 2)).and (eventually_ge_atTop 0)).exists
  have h := le_isingEntropy (stepPath 1 (fun p => p) fun p => if p = 0 then 0 else 1)
    (isStepPath_const hr)
  have hint : ∫ u in (0 : ℝ)..1, stepPath 1 (fun p => p) (fun p => if p = 0 then 0 else r) u *
      stepPath 1 (fun p => p) (fun p => if p = 0 then 0 else 1) u = r := by
    rw [intervalIntegral.integral_congr (g := fun _ => r) fun u hu => by
      rw [uIcc_of_le zero_le_one] at hu
      simp only [stepPath_const _ hu.1, mul_one]]
    simp
  rw [hint, isingFieldFunctional_of_one_interval (isStepPath_const hr)] at h
  refine (EReal.coe_lt_coe_iff.2 ?_).trans_le h
  have h1 : ∫ z, (√r * |z| - Real.log 2) ∂gaussianReal 0 1 ≤
      ∫ z, Real.log (Real.cosh (√r * z)) ∂gaussianReal 0 1 := by
    refine integral_mono ((hi.const_mul _).sub (integrable_const _))
      (by simpa using integrable_log_cosh_affine_gaussianReal √r 0) fun z => ?_
    have h2 := Real.abs_le_log_two_mul_cosh (√r * z)
    rw [Real.log_two_mul_cosh, abs_mul, abs_of_nonneg (Real.sqrt_nonneg r)] at h2
    linarith
  rw [integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul] at h1
  simp only [integral_const, probReal_univ, one_smul, one_ne_zero, ite_false] at h1 ⊢
  linarith

/-- **For an even activation no constant path `q > 0` is a minimizer.** Let `f` be even, measurable
and of bounded oscillation, for example bounded or Lipschitz. The value of the variational formula
is strictly smaller than the value at every constant path `q ∈ (0, 1]`. The same holds for `q = 0`
if `α F''(0)² > 1`, with `F x = log 𝔼 exp f(x + ξ)`. -/
theorem perceptronParisiValue_lt_const_of_even (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (heven : ∀ x, f (-x) = f x) (hα : 0 ≤ α)
    (hq : q ∈ Icc (0 : ℝ) 1) (h0 : q = 0 → 1 < α * deriv (deriv fun x =>
      Real.log (∫ y, Real.exp (f (x + y)) ∂gaussianReal 0 1)) 0 ^ 2) :
    (perceptronParisiValue f α : EReal) <
      ((α * stepPathRecursion f 1 1 (fun p => p) (fun p => if p = 0 then 0 else q) : ℝ) : EReal) +
        isingEntropy (stepPath 1 (fun p => p) fun p => if p = 0 then 0 else q) := by
  rcases hq.1.eq_or_lt with rfl | hq0
  · have h := perceptronParisiValue_lt_perceptronRSFunctional_of_one_lt (α := α) (r := 0) (q := 0)
      hf hC le_rfl (by simp) (by simpa using h0 rfl)
    rwa [← EReal.coe_lt_coe_iff, coe_perceptronRSFunctional_sub_log_two f α le_rfl (by simp)] at h
  rcases hq.2.eq_or_lt with rfl | hq1
  · rw [isingEntropy_const_one, EReal.coe_add_top]
    exact EReal.coe_lt_top _
  obtain ⟨r, hr, hqr⟩ := exists_pos_integral_tanh_sq_sqrt_eq ⟨hq0, hq1⟩
  by_contra hmin
  have h1 := le_mul_integral_deriv_sq_of_const_minimizer hf hC hα hr hqr (not_lt.1 hmin)
  have h2 := perceptronParisiValue_lt_perceptronRSFunctional_of_one_lt hf hC hr.le hqr
    (one_lt_mul_integral_mul_integral_of_even hf hC heven hα hr hqr h1)
  rw [← EReal.coe_lt_coe_iff, coe_perceptronRSFunctional_sub_log_two f α hr.le hqr] at h2
  exact hmin h2

/-- **Failure of replica symmetry for an explicit activation.** For `f x = log cosh (β x)` and
`α β⁴ > 1` no constant path is a minimizer of the variational formula of the Ising perceptron. -/
theorem perceptronParisiValue_lt_const_log_cosh (hα : 1 < α * β ^ 4) (hq : q ∈ Icc (0 : ℝ) 1) :
    (perceptronParisiValue (fun x => Real.log (Real.cosh (β * x))) α : EReal) <
      ((α * stepPathRecursion (fun x => Real.log (Real.cosh (β * x))) 1 1 (fun p => p)
        (fun p => if p = 0 then 0 else q) : ℝ) : EReal) +
          isingEntropy (stepPath 1 (fun p => p) fun p => if p = 0 then 0 else q) := by
  have hα0 : 0 ≤ α := by
    by_contra h
    linarith [mul_nonpos_of_nonpos_of_nonneg (not_le.1 h).le (by positivity : 0 ≤ β ^ 4)]
  refine perceptronParisiValue_lt_const_of_even (C := |β|) (by fun_prop) (fun x y => ?_)
    (fun x => by rw [mul_neg, Real.cosh_neg]) hα0 hq fun _ => ?_
  · refine (Real.abs_log_cosh_sub_log_cosh_le _ _).trans ?_
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg β)
  · have e : (fun x => Real.log (∫ y, Real.exp (Real.log (Real.cosh (β * (x + y))))
        ∂gaussianReal 0 1)) = fun x => Real.log (Real.cosh (β * x)) + β ^ 2 / 2 :=
      funext fun x => by
      simpa only [logMeanExp_one, mul_add] using logMeanExp_log_cosh_gaussianReal (β * x) β
    have h1 (x : ℝ) : HasDerivAt (fun x => Real.log (Real.cosh (β * x)) + β ^ 2 / 2)
        (Real.tanh (β * x) * β) x :=
      ((Real.hasDerivAt_log_cosh (β * x)).comp x (by simpa using (hasDerivAt_id x).const_mul β)
        ).add_const _
    have h2 : HasDerivAt (fun x => Real.tanh (β * x) * β) ((1 - Real.tanh (β * 0) ^ 2) * β * β) 0 :=
      ((Real.hasDerivAt_tanh_one_sub_sq (β * 0)).comp 0
        (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul β)).mul_const β
    rw [e, funext fun x => (h1 x).deriv, h2.deriv]
    simpa [← pow_two, ← pow_mul] using hα

end SpinGlasses
