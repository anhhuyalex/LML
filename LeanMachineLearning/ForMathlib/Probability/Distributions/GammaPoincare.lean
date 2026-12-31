/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.DensityIntegrationByParts
import LeanMachineLearning.ForMathlib.Probability.Moments.WeightedPoincareReal
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Poincaré inequalities for the Gamma and exponential laws

Let `ξ` have the Gamma law with shape `a` and rate `r`. Then
`Var f(ξ) ≤ r⁻¹ 𝔼 (ξ f'(ξ) ^ 2)`
for every function `f` that is differentiable on `(0, ∞)`. The constant is sharp: there is equality
for `f x = x`. The exponential law is the case `a = 1`.

The proof uses the weighted Poincaré inequality on the line. If `p` is the density, then
`(x p(x))' = (a - r x) p(x)`, so the tail integral of `x - a / r` is `s p(s) / r`.

## Main results

* `ProbabilityTheory.setIntegral_Ici_sub_mean_gammaMeasure`: the tail integral.
* `ProbabilityTheory.evariance_le_lintegral_id_mul_deriv_sq_gammaMeasure`: the inequality.
* `ProbabilityTheory.evariance_le_lintegral_id_mul_deriv_sq_expMeasure`: the exponential law.
* `ProbabilityTheory.integral_mul_generator_gammaMeasure`: the Dirichlet form of the square-root
  diffusion, which is the right-hand side of the Poincaré inequality.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 2.9(a), (c).
  Part (a) has the constant `2` in place of `1` for the exponential law with rate one.
-/

public section

open MeasureTheory Set Filter TauCeti.Probability
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {a r : ℝ}

private lemma mul_gammaPDFReal {x : ℝ} (hx : 0 < x) :
    x * gammaPDFReal a r x = r ^ a / Real.Gamma a * (x ^ a * Real.exp (-(r * x))) := by
  rw [gammaPDFReal_of_nonneg hx.le, Real.rpow_sub_one hx.ne']
  field_simp

private lemma hasDerivAt_mul_gammaPDFReal {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x => x * gammaPDFReal a r x) ((a - r * x) * gammaPDFReal a r x) x := by
  have h1 : HasDerivAt (fun x : ℝ => r ^ a / Real.Gamma a * (x ^ a * Real.exp (-(r * x))))
      (r ^ a / Real.Gamma a * (a * x ^ (a - 1) * Real.exp (-(r * x)) +
        x ^ a * (Real.exp (-(r * x)) * -(r * 1)))) x :=
    ((Real.hasDerivAt_rpow_const (.inl hx.ne')).mul
      (((hasDerivAt_id x).const_mul r).neg.exp)).const_mul _
  refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hx] with y hy using mul_gammaPDFReal hy
  · rw [gammaPDFReal_of_nonneg hx.le, Real.rpow_sub_one hx.ne']
    field_simp
    ring

private lemma tendsto_mul_gammaPDFReal_atTop (hr : 0 < r) :
    Tendsto (fun x => x * gammaPDFReal a r x) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a r hr).const_mul (r ^ a / Real.Gamma a)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [mul_gammaPDFReal hx, neg_mul]

/-- The tail integral of the centred variable for the Gamma law: it is `s p(s) / r`, where `p` is
the density. -/
theorem setIntegral_Ici_sub_mean_gammaMeasure (ha : 0 < a) (hr : 0 < r) {s : ℝ} (hs : 0 < s) :
    ∫ x in Ici s, (x - ∫ y, y ∂gammaMeasure a r) ∂gammaMeasure a r =
      r⁻¹ * (s * gammaPDFReal a r s) := by
  have := isProbabilityMeasure_gammaMeasure ha hr
  have hint : Integrable (fun x => gammaPDFReal a r x • (x - a / r)) :=
    (integrable_gammaMeasure_iff ha hr).1
      (((memLp_id_gammaMeasure ha hr).integrable one_le_two).sub (integrable_const _))
  have hlim : Tendsto (fun x => -(r⁻¹ * (x * gammaPDFReal a r x))) atTop (𝓝 0) := by
    simpa using ((tendsto_mul_gammaPDFReal_atTop (a := a) hr).const_mul r⁻¹).neg
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := s)
    (f' := fun x => gammaPDFReal a r x • (x - a / r)) (fun x hx =>
      ((hasDerivAt_mul_gammaPDFReal (hs.trans_le hx)).const_mul r⁻¹).neg.congr_deriv
        (by rw [smul_eq_mul]; field_simp; ring)) hint.integrableOn hlim
  rw [← integral_Ici_eq_integral_Ioi] at h
  rw [integral_id_gammaMeasure ha hr, ← integral_indicator measurableSet_Ici,
    integral_gammaMeasure_eq ha hr]
  simp only [← indicator_smul_apply]
  rw [integral_indicator measurableSet_Ici, h]
  simp

/-- **The Poincaré inequality for the Gamma law.** If `ξ` has the Gamma law with shape `a` and rate
`r`, then `Var f(ξ) ≤ r⁻¹ 𝔼 (ξ f'(ξ) ^ 2)` for every function `f` differentiable on `(0, ∞)`. There
is equality for `f x = x`. -/
theorem evariance_le_lintegral_id_mul_deriv_sq_gammaMeasure (ha : 0 < a) (hr : 0 < r) {f : ℝ → ℝ}
    (hf : ∀ x, 0 < x → DifferentiableAt ℝ f x) :
    evariance f (gammaMeasure a r) ≤
      ENNReal.ofReal r⁻¹ * ∫⁻ x, ENNReal.ofReal x * ‖deriv f x‖ₑ ^ 2 ∂gammaMeasure a r := by
  have := isProbabilityMeasure_gammaMeasure ha hr
  have hid : Integrable id (gammaMeasure a r) :=
    (memLp_id_gammaMeasure ha hr).integrable one_le_two
  refine (evariance_le_setLIntegral_deriv_sq_mul (I := Ioi 0) hid ordConnected_Ioi
    (ae_pos_gammaMeasure a r) hf (w := fun s => r⁻¹ * (s * gammaPDFReal a r s))
    (fun s hs => ((hasDerivAt_mul_gammaPDFReal hs).continuousAt.const_mul _).continuousWithinAt)
    (fun s hs => mul_pos (inv_pos.2 hr) (mul_pos hs (gammaPDFReal_pos ha hr hs)))
    fun s hs => (setIntegral_Ici_sub_mean_gammaMeasure ha hr hs).le).trans_eq ?_
  rw [gammaMeasure_eq_withDensity_restrict_Ioi, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gammaPDF a r) (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  simp only [Pi.mul_apply, gammaPDF]
  rw [ENNReal.ofReal_mul (inv_pos.2 hr).le, ENNReal.ofReal_mul (le_of_lt hs)]
  ring

/-- **The Poincaré inequality for the exponential law**, with the weight `ξ`:
`Var f(ξ) ≤ r⁻¹ 𝔼 (ξ f'(ξ) ^ 2)`. -/
theorem evariance_le_lintegral_id_mul_deriv_sq_expMeasure (hr : 0 < r) {f : ℝ → ℝ}
    (hf : ∀ x, 0 < x → DifferentiableAt ℝ f x) :
    evariance f (expMeasure r) ≤
      ENNReal.ofReal r⁻¹ * ∫⁻ x, ENNReal.ofReal x * ‖deriv f x‖ₑ ^ 2 ∂expMeasure r :=
  evariance_le_lintegral_id_mul_deriv_sq_gammaMeasure one_pos hr hf

/-- **Integration by parts for the Gamma law.** The generator `L g = x g'' + (a - r x) g'` of the
square-root (Cox-Ingersoll-Ross) diffusion satisfies `𝔼 (f L g) = - 𝔼 (x f' g')`. The statement is
for `h = g'`. -/
theorem integral_mul_generator_gammaMeasure (ha : 0 < a) (hr : 0 < r) {f h : ℝ → ℝ} {C : ℝ}
    (hf : ∀ x ∈ Ioi 0, DifferentiableAt ℝ f x) (hh : ∀ x ∈ Ioi 0, DifferentiableAt ℝ h x)
    (hfC : ∀ x ∈ Ioi 0, |f x| ≤ C) (hhC : ∀ x ∈ Ioi 0, |h x| ≤ C)
    (hfC' : ∀ x ∈ Ioi 0, |deriv f x| ≤ C) (hhC' : ∀ x ∈ Ioi 0, |deriv h x| ≤ C) :
    ∫ x, f x * (x * deriv h x + (a - r * x) * h x) ∂gammaMeasure a r =
      -∫ x, x * (deriv f x * h x) ∂gammaMeasure a r := by
  have := isProbabilityMeasure_gammaMeasure ha hr
  have hid : Integrable (fun x => x) (gammaMeasure a r) :=
    (memLp_id_gammaMeasure ha hr).integrable one_le_two
  have hrestr (F : ℝ → ℝ) : ∫ x, F x ∂gammaMeasure a r =
      ∫ x in Ioi 0, gammaPDFReal a r x * F x := by
    rw [← Measure.restrict_eq_self_of_ae_mem (s := Ioi 0) (ae_pos_gammaMeasure a r),
      ← integral_indicator measurableSet_Ioi, integral_gammaMeasure_eq ha hr]
    simp only [← indicator_smul_apply]
    rw [integral_indicator measurableSet_Ioi]
    rfl
  have hp1 : IntegrableOn (fun x => x * gammaPDFReal a r x) (Ioi 0) := by
    refine ((integrable_gammaMeasure_iff ha hr).1 hid).integrableOn.congr_fun
      (fun x _ => mul_comm _ _) measurableSet_Ioi
  have hp2 : IntegrableOn (fun x => (a - r * x) * gammaPDFReal a r x) (Ioi 0) := by
    refine ((integrable_gammaMeasure_iff ha hr).1
      ((integrable_const a).sub (hid.const_mul r))).integrableOn.congr_fun
      (fun x _ => mul_comm _ _) measurableSet_Ioi
  have hzero : Tendsto (fun x => x * gammaPDFReal a r x) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun x : ℝ => r ^ a / Real.Gamma a * (x ^ a * Real.exp (-(r * x))) :=
      continuous_const.mul ((Real.continuous_rpow_const ha.le).mul (by fun_prop))
    refine (tendsto_nhdsWithin_of_tendsto_nhds (by simpa [ha.ne'] using hc.tendsto 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx using (mul_gammaPDFReal hx).symm
  have hL : Tendsto (fun x => f x * (h x * (x * gammaPDFReal a r x))) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x => C * (C * |x * gammaPDFReal a r x|)) ?_ (by simpa using
      ((hzero.abs.const_mul C).const_mul C))
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hC : 0 ≤ C := (abs_nonneg _).trans (hfC x hx)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    gcongr
    exacts [hfC x hx, hhC x hx]
  have key := integral_Ioi_mul_deriv_mul_add_of_abs_le
    (fun x hx => hasDerivAt_mul_gammaPDFReal (a := a) (r := r) hx) hp1 hp2
    (tendsto_mul_gammaPDFReal_atTop hr) hf hh hfC hhC hfC' hhC' hL
  rw [neg_zero, zero_sub] at key
  rw [hrestr, hrestr]
  convert key using 2
  · ext x; ring
  · congr 1; ext x; ring

end ProbabilityTheory
