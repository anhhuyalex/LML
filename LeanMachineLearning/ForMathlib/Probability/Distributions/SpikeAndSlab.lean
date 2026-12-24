/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Laplace.Basic

/-!
# Spike and slab laws from soft thresholding

The positive part of `|U| - t`, for a Laplace variable `U`, has an atom at zero and an exponential
slab. Sampling a posterior with such a spike and slab prior therefore reduces to sampling a
density in `U`, which has no atom. This is the device of M. Fang, S. Mudur and M. Menon (and
coauthors), used in Appendix I.5 of Zavatone-Veth, *Statistical mechanics of Bayesian inference and
learning in neural networks* (2024).

## Main results

* `map_abs_laplaceMeasure`: `|U|` is exponential.
* `map_max_sub_expMeasure`: the positive part of `X - t` for exponential `X`, by memorylessness.
* `map_max_abs_sub_laplaceMeasure`: the spike and slab law, with atom `1 - w` for the threshold
  `t = -log w / r`.
* `map_pi_withDensity_max_abs_sub`: the same for a product prior with any likelihood.
* `hasDerivAt_comp_max_abs_sub_sub_mul_abs`: the drift of the Langevin sampler in `u`, which
  carries the factor `sign u` on the likelihood term.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal

/-- The absolute value of a centered Laplace variable of scale `r⁻¹` is exponential of rate
`r`. -/
theorem map_abs_laplaceMeasure {r : ℝ} (hr : 0 < r) :
    (laplaceMeasure 0 r⁻¹).map abs = expMeasure r := by
  have hb : 0 < r⁻¹ := inv_pos.2 hr
  have := isProbabilityMeasure_laplaceMeasure hb 0
  have := isProbabilityMeasure_expMeasure hr
  have : IsProbabilityMeasure ((laplaceMeasure 0 r⁻¹).map abs) :=
    ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x => ?_)
  rw [cdf_expMeasure_eq hr, cdf_eq_real, map_measureReal_apply (by fun_prop) measurableSet_Iic]
  split_ifs with hx
  swap
  · have h : abs ⁻¹' Iic x = (∅ : Set ℝ) :=
      eq_empty_of_forall_notMem fun u hu => hx ((abs_nonneg u).trans hu)
    rw [h, measureReal_empty]
  have h : abs ⁻¹' Iic x = Iic x \ Iio (-x) := by
    ext u
    simp [abs_le, and_comm]
  have : NullSingletonClass (laplaceMeasure 0 r⁻¹) := by
    rw [laplaceMeasure_eq_withDensity]
    infer_instance
  rw [h, measureReal_sdiff (Iio_subset_Iic_self.trans (Iic_subset_Iic.2 (by linarith)))
      measurableSet_Iio, measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real, ← cdf_eq_real,
    cdf_laplaceMeasure_eq hb, cdf_laplaceMeasure_eq hb, ite_eq_right hx.not_gt]
  rcases hx.eq_or_lt with rfl | hx'
  · simp
  rw [ite_eq_left (by linarith : -x < 0), sub_zero, sub_zero, div_inv_eq_mul, neg_mul, mul_comm x]
  ring

/-- The positive part of `X - t` for an exponential variable `X`: an atom at zero of mass
`1 - e^(-r t)` and, by memorylessness, the same exponential law with the remaining mass. -/
theorem map_max_sub_expMeasure {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    (expMeasure r).map (fun x => max (x - t) 0)
      = ENNReal.ofReal (1 - Real.exp (-(r * t))) • Measure.dirac 0
        + ENNReal.ofReal (Real.exp (-(r * t))) • expMeasure r := by
  have := isProbabilityMeasure_expMeasure hr
  refine Measure.ext fun A hA => ?_
  have hf : Measurable fun x : ℝ => max (x - t) 0 := by fun_prop
  have hIoi : expMeasure r (Ioi t) = ENNReal.ofReal (Real.exp (-(r * t))) := by
    rw [measure_Ioi_expMeasure hr, ite_eq_left ht]
  have hIic : expMeasure r (Ioi t)ᶜ = ENNReal.ofReal (1 - Real.exp (-(r * t))) := by
    rw [prob_compl_eq_one_sub measurableSet_Ioi, hIoi,
      ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]
  have h1 : ∫⁻ x in Ioi t, A.indicator 1 (max (x - t) 0) ∂expMeasure r
      = expMeasure r (Ioi t) * expMeasure r A := by
    rw [← lintegral_indicator_one hA,
      ← setLIntegral_Ioi_comp_sub_expMeasure ht (A.indicator 1)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [max_eq_left (sub_nonneg.2 (le_of_lt hx))]
  have h2 : ∫⁻ x in (Ioi t)ᶜ, A.indicator 1 (max (x - t) 0) ∂expMeasure r
      = A.indicator 1 0 * expMeasure r (Ioi t)ᶜ := by
    rw [← setLIntegral_const]
    refine setLIntegral_congr_fun measurableSet_Ioi.compl fun x hx => ?_
    rw [max_eq_right (sub_nonpos.2 (not_lt.1 hx))]
  rw [← lintegral_indicator_one hA, lintegral_map (measurable_one.indicator hA) hf,
    ← lintegral_add_compl _ (measurableSet_Ioi (a := t)), h1, h2, hIoi, hIic,
    add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ hA,
    smul_eq_mul, smul_eq_mul, add_comm, mul_comm]

/-- **Soft thresholding a Laplace variable gives a spike and slab law** ((I.89)-(I.92) of the
thesis): with `t = -log w / r`, the positive part of `|U| - t` vanishes with probability `1 - w`
and is exponential of rate `r` otherwise. -/
theorem map_max_abs_sub_laplaceMeasure {r w : ℝ} (hr : 0 < r) (hw : 0 < w) (hw1 : w ≤ 1) :
    (laplaceMeasure 0 r⁻¹).map (fun u => max (|u| - -Real.log w / r) 0)
      = ENNReal.ofReal (1 - w) • Measure.dirac 0 + ENNReal.ofReal w • expMeasure r := by
  have ht : 0 ≤ -Real.log w / r :=
    div_nonneg (neg_nonneg.2 (Real.log_nonpos hw.le hw1)) hr.le
  have he : Real.exp (-(r * (-Real.log w / r))) = w := by
    rw [mul_div_cancel₀ _ hr.ne', neg_neg, Real.exp_log hw]
  rw [show (fun u => max (|u| - -Real.log w / r) 0)
      = (fun x => max (x - -Real.log w / r) 0) ∘ abs from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), map_abs_laplaceMeasure hr,
    map_max_sub_expMeasure hr ht, he]

/-- **The spike and slab posterior is the image of a density without atoms**: for any likelihood
`L`, soft thresholding maps the law with density `L (c u)` against the Laplace product to the law
with density `L c` against the spike and slab product. -/
theorem map_pi_withDensity_max_abs_sub {ι : Type*} [Fintype ι] {r w : ℝ} (hr : 0 < r)
    (hw : 0 < w) (hw1 : w ≤ 1) {L : (ι → ℝ) → ℝ≥0∞} (hL : Measurable L) :
    ((Measure.pi fun _ : ι => laplaceMeasure 0 r⁻¹).withDensity
        (L ∘ fun u i => max (|u i| - -Real.log w / r) 0)).map
        (fun u i => max (|u i| - -Real.log w / r) 0)
      = (Measure.pi fun _ : ι => ENNReal.ofReal (1 - w) • Measure.dirac 0
          + ENNReal.ofReal w • expMeasure r).withDensity L := by
  have := isProbabilityMeasure_laplaceMeasure (inv_pos.2 hr) 0
  have := isProbabilityMeasure_expMeasure hr
  have hf : Measurable fun x : ℝ => max (|x| - -Real.log w / r) 0 := by fun_prop
  rw [map_withDensity_comp (by fun_prop) hL, Measure.pi_map_pi fun _ => hf.aemeasurable]
  simp only [map_max_abs_sub_laplaceMeasure hr hw hw1]

/-- **The drift of the Langevin sampler with a spike and slab prior** ((I.93) of the thesis, with
the missing factor `sign u`): the derivative of `ℓ (c u) - r |u|` for the soft threshold `c`. -/
theorem hasDerivAt_comp_max_abs_sub_sub_mul_abs {ℓ : ℝ → ℝ} {ℓ' r t u : ℝ} (hu : u ≠ 0)
    (hut : |u| ≠ t) (hℓ : t < |u| → HasDerivAt ℓ ℓ' (|u| - t)) :
    HasDerivAt (fun u => ℓ (max (|u| - t) 0) - r * |u|)
      ((if t < |u| then ℓ' else 0) * SignType.sign u - r * SignType.sign u) u := by
  have habs := hasDerivAt_abs hu
  refine HasDerivAt.sub ?_ (habs.const_mul r)
  have hev : ContinuousAt (fun u : ℝ => |u|) u := continuous_abs.continuousAt
  split_ifs with h
  · refine ((hℓ h).comp u (habs.sub_const t)).congr_of_eventuallyEq ?_
    filter_upwards [hev.eventually_const_lt h] with v hv
    rw [Function.comp_apply, max_eq_left (sub_nonneg.2 hv.le)]
  · rw [zero_mul]
    refine (hasDerivAt_const u (ℓ 0)).congr_of_eventuallyEq ?_
    filter_upwards [hev.eventually_lt_const (lt_of_le_of_ne (not_lt.1 h) hut)] with v hv
    rw [max_eq_right (sub_nonpos.2 hv.le)]
