/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.RegularOutputChannel
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.ParametrizedL2
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.AffineCompositionInMean
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothingOscillation

/-!
# Approximation of output channels by regular ones

Let `f · s` be probability densities with respect to a finite measure `ν`, which are measurable and
at most `K`. No continuity in the input `s` is assumed. For example, the output can be the sign of
`s`. Such a channel is close to a regular output channel, if the input is a Gaussian variable: with
a small probability replace the output by one with the constant density, and then add a small
independent Gaussian variable to the input.

## Main results

* `ProbabilityTheory.exists_isRegularOutputChannel_gaussian_smoothing`: a channel whose densities
  are bounded below is regular after the smoothing of the input.
* `ProbabilityTheory.tendsto_integral_integral_abs_gaussian_smoothing_sub`: the smoothed densities
  converge in `L¹` if the variance of the smoothing tends to zero.
* `ProbabilityTheory.exists_isRegularOutputChannel_integral_abs_sub_le`: the approximation in `L¹`.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395.
  The paper approximates the channel in the relaxation of its hypotheses. No source found for the
  mixture with the uniform output.
-/

public section

open MeasureTheory Real Set Filter
open scoped Topology

namespace ProbabilityTheory

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν] {f : Y → ℝ → ℝ}
  {K : ℝ}

/-- A density that is at most `K` can only exist if `K` is at least the uniform density. -/
private theorem measureReal_pos_and_inv_le (hf : ∀ y s, f y s ∈ Icc 0 K)
    (hf1 : ∀ s, ∫ y, f y s ∂ν = 1) : 0 < ν.real univ ∧ (ν.real univ)⁻¹ ≤ K := by
  have h1 : 1 ≤ K * ν.real univ := by
    have h := norm_integral_le_of_norm_le_const (μ := ν) (f := fun y => f y 0) (C := K)
      (.of_forall fun y => (norm_of_nonneg (hf y 0).1).trans_le (hf y 0).2)
    rwa [hf1, norm_one] at h
  have h2 : 0 < ν.real univ := measureReal_nonneg.lt_of_ne fun h => by
    rw [← h, mul_zero] at h1
    exact absurd h1 (not_le.2 one_pos)
  exact ⟨h2, (inv_le_iff_one_le_mul₀ h2).2 h1⟩

/-- **The Gaussian smoothing of an output channel is regular.** Let the densities `f` be measurable
with values in `[m, K]` for an `m > 0`. If an independent Gaussian variable with the standard
deviation `|δ| > 0` is added to the input, then the channel is regular with constant bounds. -/
theorem exists_isRegularOutputChannel_gaussian_smoothing (hfm : Measurable (Function.uncurry f))
    {m : ℝ} (hm : 0 < m) (hf : ∀ y s, f y s ∈ Icc m K) (hf1 : ∀ s, ∫ y, f y s ∂ν = 1) {δ : ℝ}
    (hδ : δ ≠ 0) : ∃ C, IsRegularOutputChannel ν
      (fun y s => ∫ w, f y (s + δ * w) ∂gaussianReal 0 1) (fun _ => C) (fun _ => m)
        fun _ => K := by
  have hpos (y : Y) (s : ℝ) : 0 < f y s := hm.trans_le (hf y s).1
  have hlm (y : Y) : Measurable fun s => log (f y s) := (hfm.of_uncurry_left (x := y)).log
  have hosc (y : Y) (s t : ℝ) : |log (f y s) - log (f y t)| ≤
      (log K - log m) * (1 + |s - t|) := by
    have h (s : ℝ) := And.intro (log_le_log hm (hf y s).1) (log_le_log (hpos y s) (hf y s).2)
    refine (abs_sub_le_of_le_of_le (h s).1 (h s).2 (h t).1 (h t).2).trans ?_
    exact le_mul_of_one_le_right (sub_nonneg.2 ((h 0).1.trans (h 0).2))
      (le_add_of_nonneg_right (abs_nonneg _))
  obtain ⟨D, hD⟩ := exists_abs_iteratedDeriv_log_integral_exp_comp_add_gaussianReal_le
    (log K - log m) |δ| (abs_pos.2 hδ) one_ne_zero
  obtain ⟨D', hD'⟩ := exists_abs_iteratedDeriv_log_integral_exp_comp_add_gaussianReal_le
    (log K - log m) |δ| (abs_pos.2 hδ) two_ne_zero
  have hint (y : Y) (s : ℝ) : Integrable (fun w => f y (s + δ * w)) (gaussianReal 0 1) :=
    .of_bound ((hfm.of_uncurry_left (x := y)).comp (by fun_prop)).aestronglyMeasurable K
      (.of_forall fun w => (norm_of_nonneg (hpos _ _).le).trans_le (hf _ _).2)
  have hmem (y : Y) (s : ℝ) : ∫ w, f y (s + δ * w) ∂gaussianReal 0 1 ∈ Icc m K := by
    constructor
    · simpa using integral_mono (integrable_const m) (hint y s) fun w => (hf y _).1
    · simpa using integral_mono (hint y s) (integrable_const K) fun w => (hf y _).2
  refine ⟨D + D' + D ^ 2, (hfm.comp (f := fun q : (Y × ℝ) × ℝ => (q.1.1, q.1.2 + δ * q.2))
      (by fun_prop)).integral_prod_right', measurable_const, measurable_const, measurable_const,
    fun y => ?_, fun _ => hm, hmem, fun s => ?_, integrable_const _⟩
  · have h1 := hD δ le_rfl le_rfl _ (hlm y) (hosc y)
    have h2 := hD' δ le_rfl le_rfl _ (hlm y) (hosc y)
    have h3 := contDiff_log_integral_exp_comp_add_gaussianReal (hlm y) (hosc y) hδ
    simp only [exp_log (hpos _ _), iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_zero]
      at h1 h2 h3
    simpa only [exp_log (hm.trans_le (hmem y _).1)] using
      hasLogBoundedDerivs_exp_of_deriv (h3.of_le (WithTop.coe_le_coe.2 le_top)) h1 h2
  · have h1 : Integrable (Function.uncurry fun y w => f y (s + δ * w))
        (ν.prod (gaussianReal 0 1)) :=
      .of_bound (hfm.comp (f := fun q : Y × ℝ => (q.1, s + δ * q.2))
        (by fun_prop)).aestronglyMeasurable K
          (.of_forall fun q => (norm_of_nonneg (hpos _ _).le).trans_le (hf _ _).2)
    rw [integral_integral_swap h1]
    simp [hf1]

/-- The distance of a channel and its Gaussian smoothing is at most the mean change of the density
if the noise is added to the input. -/
private theorem integral_integral_abs_sub_gaussian_smoothing_le
    (hfm : Measurable (Function.uncurry f)) (hf : ∀ y s, f y s ∈ Icc 0 K) (c δ : ℝ) :
    ∫ z, ∫ y, |f y (c * z) - ∫ w, f y (c * z + δ * w) ∂gaussianReal 0 1| ∂ν ∂gaussianReal 0 1 ≤
      ∫ p : Y × ℝ, ∫ z, |f p.1 (δ * p.2 + c * z) - f p.1 (0 + c * z)| ∂gaussianReal 0 1
        ∂ν.prod (gaussianReal 0 1) := by
  have hb (y : Y) (s t : ℝ) : ‖|f y s - f y t|‖ ≤ K := (abs_abs _).trans_le
    (abs_sub_le_of_nonneg_of_le (hf _ _).1 (hf _ _).2 (hf _ _).1 (hf _ _).2)
  have hi : Integrable (Function.uncurry fun (z : ℝ) (p : Y × ℝ) =>
      |f p.1 (δ * p.2 + c * z) - f p.1 (0 + c * z)|)
      ((gaussianReal 0 1).prod (ν.prod (gaussianReal 0 1))) :=
    .of_bound (continuous_abs.measurable.comp ((hfm.comp (f := fun q : ℝ × Y × ℝ =>
      (q.2.1, δ * q.2.2 + c * q.1)) (by fun_prop)).sub (hfm.comp (f := fun q : ℝ × Y × ℝ =>
        (q.2.1, 0 + c * q.1)) (by fun_prop)))).aestronglyMeasurable K (.of_forall fun _ => hb _ _ _)
  rw [← integral_integral_swap hi]
  refine integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)
    hi.integral_prod_left (hi.prod_right_ae.mono fun z hz => ?_)
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) hz.integral_prod_left
    (.of_forall fun y => ?_)).trans_eq (integral_prod _ hz).symm
  have h1 : Integrable (fun w => f y (c * z + δ * w)) (gaussianReal 0 1) :=
    .of_bound ((hfm.of_uncurry_left (x := y)).comp (by fun_prop)).aestronglyMeasurable K
      (.of_forall fun w => (norm_of_nonneg (hf _ _).1).trans_le (hf _ _).2)
  have h2 : f y (c * z) - ∫ w, f y (c * z + δ * w) ∂gaussianReal 0 1 =
      ∫ w, (f y (c * z) - f y (c * z + δ * w)) ∂gaussianReal 0 1 := by
    rw [integral_sub (integrable_const _) h1]
    simp
  beta_reduce
  rw [h2]
  refine abs_integral_le_integral_abs.trans_eq (integral_congr_ae (.of_forall fun w => ?_))
  simp only [Function.uncurry_apply_pair, zero_add, add_comm (δ * w), abs_sub_comm (f y (c * z))]

/-- **The Gaussian smoothing of a channel converges to the channel**, in `L¹` for a Gaussian input
with a positive variance. The channel need not be continuous in the input. -/
theorem tendsto_integral_integral_abs_gaussian_smoothing_sub (hfm : Measurable (Function.uncurry f))
    (hf : ∀ y s, f y s ∈ Icc 0 K) {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun δ => ∫ z, ∫ y, |f y (c * z) - ∫ w, f y (c * z + δ * w) ∂gaussianReal 0 1| ∂ν
      ∂gaussianReal 0 1) (𝓝 0) (𝓝 0) := by
  have hb (y : Y) (s t : ℝ) : |f y s - f y t| ≤ K :=
    abs_sub_le_of_nonneg_of_le (hf _ _).1 (hf _ _).2 (hf _ _).1 (hf _ _).2
  have hm (δ : ℝ) : Measurable fun q : (Y × ℝ) × ℝ =>
      |f q.1.1 (δ * q.1.2 + c * q.2) - f q.1.1 (0 + c * q.2)| :=
    continuous_abs.measurable.comp ((hfm.comp (f := fun q : (Y × ℝ) × ℝ =>
      (q.1.1, δ * q.1.2 + c * q.2)) (by fun_prop)).sub
        (hfm.comp (f := fun q : (Y × ℝ) × ℝ => (q.1.1, 0 + c * q.2)) (by fun_prop)))
  -- for a fixed output and a fixed noise the mean over the input tends to zero
  have h1 : Tendsto (fun δ => ∫ p : Y × ℝ, ∫ z, |f p.1 (δ * p.2 + c * z) - f p.1 (0 + c * z)|
      ∂gaussianReal 0 1 ∂ν.prod (gaussianReal 0 1)) (𝓝 0) (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := ν.prod (gaussianReal 0 1))
      (l := 𝓝 (0 : ℝ)) (F := fun δ p => ∫ z, |f p.1 (δ * p.2 + c * z) - f p.1 (0 + c * z)|
        ∂gaussianReal 0 1) (f := fun _ => 0) (fun _ => K)
      (.of_forall fun δ => (hm δ).integral_prod_right'.aestronglyMeasurable)
      (.of_forall fun δ => .of_forall fun p => (norm_integral_le_of_norm_le_const
        (.of_forall fun z => (abs_abs _).trans_le (hb _ _ _))).trans_eq (by simp))
      (integrable_const _) (.of_forall fun p => ?_)
    · simpa only [integral_zero] using h
    · refine tendsto_integral_abs_comp_add_mul_sub_gaussianReal (a := fun δ => δ * p.2)
        (b := fun _ => c) ?_ tendsto_const_nhds hc (hfm.of_uncurry_left (x := p.1))
        fun s => (abs_of_nonneg (hf _ _).1).trans_le (hf _ _).2
      simpa using (continuous_id.mul continuous_const).tendsto (0 : ℝ) (f := fun δ => δ * p.2)
  refine squeeze_zero (fun _ => integral_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _)
    (fun δ => integral_integral_abs_sub_gaussian_smoothing_le hfm hf c δ) h1

/-- **The mixture of an output channel with the uniform output**, which has the probability `ε`. The
density is bounded from below by a positive constant, and its distance to the original density in
`L¹` is at most `2 ε`. -/
private theorem mix_uniform_mem_Icc_and_integral_eq_one (hf : ∀ y s, f y s ∈ Icc 0 K)
    (hf1 : ∀ s, ∫ y, f y s ∂ν = 1) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) :
    0 < ε * (ν.real univ)⁻¹ ∧
      (∀ y s, (1 - ε) * f y s + ε * (ν.real univ)⁻¹ ∈ Icc (ε * (ν.real univ)⁻¹) K) ∧
      (∀ s, ∫ y, ((1 - ε) * f y s + ε * (ν.real univ)⁻¹) ∂ν = 1) ∧
      ∀ s, ∫ y, |f y s - ((1 - ε) * f y s + ε * (ν.real univ)⁻¹)| ∂ν ≤ 2 * ε := by
  obtain ⟨hν, hνK⟩ := measureReal_pos_and_inv_le hf hf1
  have hε1 := sub_nonneg.2 hε.2
  have hi (s : ℝ) : Integrable (fun y => f y s) ν :=
    .of_integral_ne_zero ((hf1 s).trans_ne one_ne_zero)
  have h1 (a b s : ℝ) : ∫ y, (a * f y s + b * (ν.real univ)⁻¹) ∂ν = a + b := by
    rw [integral_add ((hi s).const_mul _) (integrable_const _), integral_const_mul, hf1]
    rw [integral_const, smul_eq_mul, mul_left_comm, mul_inv_cancel₀ hν.ne']
    simp only [mul_one]
  refine ⟨mul_pos hε.1 (inv_pos.2 hν), fun y s => ⟨le_add_of_nonneg_left
    (mul_nonneg hε1 (hf y s).1), ?_⟩, fun s => by rw [h1]; ring, fun s => ?_⟩
  · have h3 := mul_le_mul_of_nonneg_left (hf y s).2 hε1
    have h4 := mul_le_mul_of_nonneg_left hνK hε.1.le
    linarith
  · refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
      (((hi s).const_mul ε).add (integrable_const (ε * (ν.real univ)⁻¹)))
      (.of_forall fun y => ?_)).trans_eq ((h1 ε ε s).trans (two_mul ε).symm)
    have h3 := mul_nonneg hε.1.le (hf y s).1
    have h4 := mul_nonneg hε.1.le (inv_pos.2 hν).le
    rw [Pi.add_apply]
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The triangle inequality for the mean distance of output channels in `L¹`. -/
private theorem integral_integral_abs_sub_triangle {g h : Y → ℝ → ℝ}
    (hfm : Measurable (Function.uncurry f)) (hgm : Measurable (Function.uncurry g))
    (hhm : Measurable (Function.uncurry h)) (hf : ∀ y s, f y s ∈ Icc 0 K)
    (hg : ∀ y s, g y s ∈ Icc 0 K) (hh : ∀ y s, h y s ∈ Icc 0 K) (c : ℝ) :
    ∫ z, ∫ y, |f y (c * z) - h y (c * z)| ∂ν ∂gaussianReal 0 1 ≤
      ∫ z, ∫ y, |f y (c * z) - g y (c * z)| ∂ν ∂gaussianReal 0 1 +
        ∫ z, ∫ y, |g y (c * z) - h y (c * z)| ∂ν ∂gaussianReal 0 1 := by
  have hi {a b : Y → ℝ → ℝ} (ham : Measurable (Function.uncurry a))
      (hbm : Measurable (Function.uncurry b)) (ha : ∀ y s, a y s ∈ Icc 0 K)
      (hb : ∀ y s, b y s ∈ Icc 0 K) : Integrable
        (Function.uncurry fun z y => |a y (c * z) - b y (c * z)|) ((gaussianReal 0 1).prod ν) :=
    .of_bound (continuous_abs.measurable.comp ((ham.comp (f := fun q : ℝ × Y => (q.2, c * q.1))
      (by fun_prop)).sub (hbm.comp (f := fun q : ℝ × Y => (q.2, c * q.1))
        (by fun_prop)))).aestronglyMeasurable K (.of_forall fun _ => (abs_abs _).trans_le
          (abs_sub_le_of_nonneg_of_le (ha _ _).1 (ha _ _).2 (hb _ _).1 (hb _ _).2))
  have i1 := hi hfm hgm hf hg
  have i2 := hi hgm hhm hg hh
  refine (integral_mono_ae (hi hfm hhm hf hh).integral_prod_left
    (i1.integral_prod_left.add i2.integral_prod_left) ?_).trans_eq
      (integral_add i1.integral_prod_left i2.integral_prod_left)
  filter_upwards [i1.prod_right_ae, i2.prod_right_ae] with z h1 h2
  exact (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (h1.add h2)
    (.of_forall fun _ => abs_sub_le _ _ _)).trans_eq (integral_add h1 h2)

/-- **Approximation of an output channel by regular ones.** Let the densities `f` be measurable with
values in `[0, K]`, with respect to a finite measure `ν`. For a Gaussian input with the variance
`c ^ 2` there is a regular channel with constant bounds, whose density `g` is also at most `K`, such
that the mean distance of `f` and `g` in `L¹` is at most `η`. -/
theorem exists_isRegularOutputChannel_integral_abs_sub_le (hfm : Measurable (Function.uncurry f))
    (hf : ∀ y s, f y s ∈ Icc 0 K) (hf1 : ∀ s, ∫ y, f y s ∂ν = 1) (c : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ (g : Y → ℝ → ℝ) (C m : ℝ), IsRegularOutputChannel ν g (fun _ => C) (fun _ => m)
      (fun _ => K) ∧ ∫ z, ∫ y, |f y (c * z) - g y (c * z)| ∂ν ∂gaussianReal 0 1 ≤ η := by
  have hε : min 1 (η / 4) ∈ Ioc (0 : ℝ) 1 := ⟨lt_min one_pos (by positivity), min_le_left _ _⟩
  have hε4 : 2 * min 1 (η / 4) ≤ η / 2 := by linarith [min_le_right 1 (η / 4)]
  generalize min 1 (η / 4) = ε at hε hε4
  obtain ⟨hm, hd, hd1, hfd⟩ := mix_uniform_mem_Icc_and_integral_eq_one hf hf1 hε
  have hdm : Measurable (Function.uncurry fun y s => (1 - ε) * f y s + ε * (ν.real univ)⁻¹) :=
    (hfm.const_mul _).add_const _
  generalize ε * (ν.real univ)⁻¹ = m at *
  obtain ⟨d, hdef⟩ : ∃ d : Y → ℝ → ℝ, d = fun y s => (1 - ε) * f y s + m := ⟨_, rfl⟩
  simp only [← congrFun₂ hdef] at hd hd1 hfd
  rw [← hdef] at hdm
  rcases eq_or_ne c 0 with rfl | hc
  · -- the input is zero, and the channel can be replaced by one that does not depend on the input
    refine ⟨fun y _ => d y 0, 0, m, ⟨(hdm.of_uncurry_right (y := 0)).comp measurable_fst,
      measurable_const, measurable_const, measurable_const,
      fun y => .const (hm.trans_le (hd y 0).1), fun _ => hm, fun y _ => hd y 0, fun _ => hd1 0,
      integrable_const _⟩, ?_⟩
    simp only [zero_mul, integral_const, probReal_univ, one_smul]
    linarith [hfd 0]
  · have hd0 (y : Y) (s : ℝ) : d y s ∈ Icc 0 K := ⟨hm.le.trans (hd y s).1, (hd y s).2⟩
    obtain ⟨δ, hδη, hδ⟩ := (((tendsto_integral_integral_abs_gaussian_smoothing_sub (ν := ν) hdm hd0
      hc).mono_left nhdsWithin_le_nhds).eventually_le_const (half_pos hη)).and
        self_mem_nhdsWithin |>.exists (f := 𝓝[≠] (0 : ℝ))
    obtain ⟨C, hC⟩ := exists_isRegularOutputChannel_gaussian_smoothing (ν := ν) hdm hm hd hd1 hδ
    refine ⟨_, C, m, hC, ?_⟩
    have hg (y : Y) (s : ℝ) := And.intro (hC.density_pos y s).le (hC.mem_Icc y s).2
    refine (integral_integral_abs_sub_triangle hfm hdm hC.measurable_density hf hd0 hg c).trans ?_
    have h1 : ∫ z, ∫ y, |f y (c * z) - d y (c * z)| ∂ν ∂gaussianReal 0 1 ≤ 2 * ε := by
      have h2 := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1) (C := 2 * ε)
        (f := fun z => ∫ y, |f y (c * z) - d y (c * z)| ∂ν) (.of_forall fun z =>
          (norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _)).trans_le (hfd _))
      rw [probReal_univ, mul_one] at h2
      exact (le_abs_self _).trans h2
    linarith

end ProbabilityTheory
