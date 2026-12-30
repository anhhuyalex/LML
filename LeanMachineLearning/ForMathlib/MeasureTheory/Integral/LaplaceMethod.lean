/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.QuadraticTaylor
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedLaplace
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Measure.Support
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedZeroTemperature
import LeanMachineLearning.ForMathlib.Probability.LaplaceLogLimit

/-!
# Sharp asymptotic formula for Laplace's method

For a measurable function `f : ℝ → ℝ` on a measurable set `s ∈ 𝓝 x₀` that achieves a
well-separated global maximum on `s` at `x₀` and satisfies the local quadratic expansion
`f x - f x₀ - (f'' / 2) (x - x₀)² = o((x - x₀)²)` with `f'' < 0`:
`∫ x in s, exp (β f x) / (exp (β f x₀) * √(2π / (β (-f'')))) → 1` as `β → ∞`.

We also deduce the interval `[a, b]` specializations (Krzakala--Zdeborová, Chapter 1,
Theorem 2 and (1.13)) under `ContDiffOn ℝ 2 f (Icc a b)` as well as under pointwise second
differentiability at `x₀` only, together with the logarithmic and ratio forms.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

section SharpLaplace

/-- A negative quadratic expansion at `x₀` together with separation away from `x₀` forces `x₀` to
be an almost everywhere maximum. -/
private theorem ae_le_of_isLittleO_sub_sq_of_forall_le_sub {μ : Measure ℝ} {f : ℝ → ℝ}
    {x₀ f'' : ℝ}
    (hf_quad : (fun x : ℝ => f x - f x₀ - (f'' / 2) * (x - x₀) ^ 2) =o[𝓝 x₀]
      fun x : ℝ => (x - x₀) ^ 2)
    (hf'' : f'' < 0)
    (hsep : ∀ δ > 0, ∃ η > 0, ∀ᵐ x ∂μ, δ ≤ |x - x₀| → f x ≤ f x₀ - η) :
    ∀ᵐ x ∂μ, f x ≤ f x₀ := by
  have hev : ∀ᶠ x in 𝓝 x₀, f x ≤ f x₀ := by
    filter_upwards [hf_quad.def (show (0 : ℝ) < -f'' / 2 by linarith)] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (x - x₀))] at hx
    linarith [(abs_le.1 hx).2]
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨η, hη, hae⟩ := hsep δ hδ
  filter_upwards [hae] with x hx
  rcases lt_or_ge (|x - x₀|) δ with h | h
  · exact hball (by rwa [Real.dist_eq])
  · exact (hx h).trans (by linarith)

/-- **The Laplace integral near the minimum of the exponent**: if `d` is measurable with
`d x = c (x - x₀)² + o((x - x₀)²)` at `x₀`, and `d x ≥ (c / 2) (x - x₀)²` on the ball `U` of
radius `δ` around `x₀`, then `√β ∫_U exp (-β d) → √(π / c)`. After the substitution
`x = x₀ + y / √β` this is dominated convergence with the bound `exp (-(c / 2) y²)`. -/
private theorem tendsto_sqrt_mul_setIntegral_ball_exp_neg_mul {d : ℝ → ℝ} (hdm : Measurable d)
    {x₀ c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hquad : (fun x => d x - c * (x - x₀) ^ 2) =o[𝓝 x₀] fun x => (x - x₀) ^ 2)
    (hlow : ∀ x ∈ Metric.ball x₀ δ, c / 2 * (x - x₀) ^ 2 ≤ d x) :
    Tendsto (fun β : ℝ => √β * ∫ x in Metric.ball x₀ δ, Real.exp (-(β * d x))) atTop
      (𝓝 √(Real.pi / c)) := by
  set F : ℝ → ℝ → ℝ := fun β => (Metric.ball x₀ δ).indicator fun x => Real.exp (-(β * d x))
  have hF (β : ℝ) : Measurable (F β) :=
    (Measurable.exp (by fun_prop)).indicator measurableSet_ball
  have hFU {β x : ℝ} (hx : x ∈ Metric.ball x₀ δ) : F β x = Real.exp (-(β * d x)) :=
    indicator_of_mem hx _
  have hsq {β : ℝ} (hβ : 0 < β) (y : ℝ) : β * ((√β)⁻¹ * y) ^ 2 = y ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hβ.le, mul_inv_cancel_left₀ hβ.ne']
  have key : Tendsto (fun β : ℝ => ∫ y, F β (x₀ + (√β)⁻¹ * y)) atTop
      (𝓝 (∫ y, Real.exp (-c * y ^ 2))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => Real.exp (-(c / 2) * y ^ 2))
      (.of_forall fun β => ((hF β).comp (by fun_prop)).aestronglyMeasurable) ?_
      (integrable_exp_neg_mul_sq (half_pos hc)) (ae_of_all _ fun y => ?_)
    · filter_upwards [eventually_gt_atTop 0] with β hβ
      refine ae_of_all _ fun y => ?_
      by_cases hy : x₀ + (√β)⁻¹ * y ∈ Metric.ball x₀ δ
      · have h := mul_le_mul_of_nonneg_left (hlow _ hy) hβ.le
        rw [add_sub_cancel_left, mul_left_comm, hsq hβ] at h
        rw [hFU hy, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.2 (by linarith)
      · rw [show F β _ = 0 from indicator_of_notMem hy _, norm_zero]
        exact (Real.exp_pos _).le
    · have hx : Tendsto (fun β : ℝ => x₀ + (√β)⁻¹ * y) atTop (𝓝 x₀) := by
        simpa using ((tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).mul_const y).const_add x₀
      -- `β d (x₀ + y / √β) - c y² = β o(y² / β) = o(1)`
      have ho := ((Asymptotics.isBigO_refl (fun β : ℝ => β) atTop).mul_isLittleO
        (hquad.comp_tendsto hx)).trans_isBigO (Asymptotics.IsBigO.of_bound (y ^ 2) (g := fun _ =>
          (1 : ℝ)) ((eventually_gt_atTop 0).mono fun β hβ => by simp [hsq hβ]))
      have hd := ((Asymptotics.isLittleO_one_iff ℝ).1 ho).add_const (c * y ^ 2)
      rw [zero_add] at hd
      refine ((Real.continuous_exp.tendsto _).comp hd.neg).congr' ?_ |>.trans (by simp)
      filter_upwards [eventually_gt_atTop 0, hx (Metric.ball_mem_nhds x₀ hδ)] with β hβ hy
      rw [hFU (mem_preimage.1 hy)]
      simp only [Function.comp_apply, add_sub_cancel_left]
      congr 2
      linear_combination -c * hsq hβ y
  rw [integral_gaussian] at key
  refine key.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with β hβ
  calc ∫ y, F β (x₀ + (√β)⁻¹ * y) = |((√β)⁻¹)⁻¹| • ∫ y, F β (x₀ + y) :=
        Measure.integral_comp_mul_left (fun y => F β (x₀ + y)) _
    _ = √β * ∫ x, F β x := by
        rw [integral_add_left_eq_self (F β), inv_inv, abs_of_nonneg (Real.sqrt_nonneg β),
          smul_eq_mul]
    _ = _ := by rw [integral_indicator measurableSet_ball]

/-- **The Laplace integral away from the minimum of the exponent**: if `d ≥ η > 0` almost
everywhere and `exp (-β₀ d)` is integrable, then `√β ∫ exp (-β d) → 0`. -/
private theorem tendsto_sqrt_mul_integral_exp_neg_mul_of_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {d : X → ℝ} {β₀ η : ℝ} (hη : 0 < η) (hd : ∀ᵐ x ∂μ, η ≤ d x)
    (hint : Integrable (fun x => Real.exp (-(β₀ * d x))) μ) :
    Tendsto (fun β : ℝ => √β * ∫ x, Real.exp (-(β * d x)) ∂μ) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) η hη).mul_const
    (Real.exp (β₀ * η) * ∫ x, Real.exp (-(β₀ * d x)) ∂μ)
  rw [zero_mul] at h
  refine squeeze_zero' (.of_forall fun β => mul_nonneg (Real.sqrt_nonneg _)
    (integral_nonneg fun _ => (Real.exp_pos _).le)) ?_ h
  filter_upwards [eventually_ge_atTop β₀] with β hβ
  rw [← Real.sqrt_eq_rpow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rw [← mul_assoc, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ => (Real.exp_pos _).le) (hint.const_mul _) ?_
  filter_upwards [hd] with x hx
  rw [← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.2 hβ)])

/-- **Sharp asymptotic formula for Laplace's method** on a measurable set `s ∈ 𝓝 x₀`:
if `f` is measurable, well-separated below `f x₀` a.e. on `s` outside
every ball around `x₀`, satisfies `f x - f x₀ - (f'' / 2) (x - x₀)² = o((x - x₀)²)` at `x₀`
with `f'' < 0`, and `exp (β₀ f)` is integrable on `s`, then
`(∫ x in s, exp (β f x)) / (exp (β f x₀) * √(2π / (β (-f'')))) → 1` as `β → ∞`. -/
theorem tendsto_setIntegral_exp_mul_div_exp_mul_sqrt_atTop {s : Set ℝ} (hs : MeasurableSet s)
    {f : ℝ → ℝ} {x₀ f'' β₀ : ℝ} (hfm : Measurable f) (hs_nhds : s ∈ 𝓝 x₀)
    (hf_quad : (fun x : ℝ => f x - f x₀ - (f'' / 2) * (x - x₀) ^ 2) =o[𝓝 x₀]
      fun x : ℝ => (x - x₀) ^ 2)
    (hf'' : f'' < 0)
    (hsep : ∀ δ > 0, ∃ η > 0, ∀ᵐ x ∂(volume.restrict s), δ ≤ |x - x₀| → f x ≤ f x₀ - η)
    (hint : IntegrableOn (fun x => Real.exp (β₀ * f x)) s) :
    Tendsto (fun β : ℝ => (∫ x in s, Real.exp (β * f x)) /
        (Real.exp (β * f x₀) * √(2 * Real.pi / (β * (-f'')))))
      atTop (𝓝 1) := by
  have hf_top := ae_le_of_isLittleO_sub_sq_of_forall_le_sub hf_quad hf'' hsep
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = -f'' / 2 := ⟨_, rfl⟩
  have hc : 0 < c := by linarith
  let d : ℝ → ℝ := fun x => f x₀ - f x
  have hdm : Measurable d := measurable_const.sub hfm
  have hquad : (fun x => d x - c * (x - x₀) ^ 2) =o[𝓝 x₀] fun x => (x - x₀) ^ 2 :=
    hf_quad.neg_left.congr_left fun x => by rw [hc_def]; ring
  have hlow : ∀ᶠ x in 𝓝 x₀, c / 2 * (x - x₀) ^ 2 ≤ d x := by
    filter_upwards [hquad.def (half_pos hc)] with x hx
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)] at hx
    linarith [(abs_le.1 hx).1]
  obtain ⟨δ, hδ, hU⟩ := Metric.mem_nhds_iff.1 (inter_mem hs_nhds hlow)
  obtain ⟨η, hη, hη_ae⟩ := hsep δ hδ
  have hexp (β x : ℝ) : Real.exp (β * f x) = Real.exp (β * f x₀) * Real.exp (-(β * d x)) := by
    rw [← Real.exp_add]
    exact congrArg Real.exp (by ring)
  have hd_int : IntegrableOn (fun x => Real.exp (-(β₀ * d x))) s := by
    refine (hint.const_mul (Real.exp (β₀ * f x₀))⁻¹).congr (ae_of_all _ fun x => ?_)
    simp only [hexp β₀ x, inv_mul_cancel_left₀ (Real.exp_pos _).ne']
  have htail : ∀ᵐ x ∂volume.restrict (s \ Metric.ball x₀ δ), η ≤ d x := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset hη_ae,
      ae_restrict_mem (hs.diff measurableSet_ball)] with x hx hxU
    have := hx (not_lt.1 fun h => hxU.2 (by rwa [Metric.mem_ball, Real.dist_eq]))
    linarith
  have hlim := ((tendsto_sqrt_mul_setIntegral_ball_exp_neg_mul hdm hc hδ hquad fun x hx =>
    (hU hx).2).add (tendsto_sqrt_mul_integral_exp_neg_mul_of_le hη htail
      (hd_int.mono_set sdiff_subset))).div_const √(Real.pi / c)
  rw [add_zero, div_self (Real.sqrt_pos.2 (div_pos Real.pi_pos hc)).ne'] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop β₀, eventually_gt_atTop 0] with β hβ hβ0
  have hsplit := integral_inter_add_sdiff (μ := volume) (measurableSet_ball (x := x₀) (ε := δ))
    (integrable_exp_neg_mul_of_le (d := d) (hf_top.mono fun _ hx => sub_nonneg.2 hx)
      hdm.aemeasurable hd_int hβ)
  rw [inter_eq_self_of_subset_right fun x hx => (hU hx).1] at hsplit
  have hsqrt : √(2 * Real.pi / (β * -f'')) = √(Real.pi / c) / √β := by
    rw [← Real.sqrt_div (div_pos Real.pi_pos hc).le, show -f'' = 2 * c by linarith]
    congr 1
    field_simp
  have hnum : ∫ x in s, Real.exp (β * f x) =
      Real.exp (β * f x₀) * ∫ x in s, Real.exp (-(β * d x)) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ (hexp β))
  rw [← mul_add, hsplit, hnum, hsqrt]
  field_simp

/-- Sequence (`n : ℕ`) form of `tendsto_setIntegral_exp_mul_div_exp_mul_sqrt_atTop`. -/
theorem tendsto_setIntegral_exp_natCast_mul_div_exp_mul_sqrt_atTop {s : Set ℝ}
    (hs : MeasurableSet s) {f : ℝ → ℝ} {x₀ f'' β₀ : ℝ} (hfm : Measurable f) (hs_nhds : s ∈ 𝓝 x₀)
    (hf_quad : (fun x : ℝ => f x - f x₀ - (f'' / 2) * (x - x₀) ^ 2) =o[𝓝 x₀]
      fun x : ℝ => (x - x₀) ^ 2)
    (hf'' : f'' < 0)
    (hsep : ∀ δ > 0, ∃ η > 0, ∀ᵐ x ∂(volume.restrict s), δ ≤ |x - x₀| → f x ≤ f x₀ - η)
    (hint : IntegrableOn (fun x => Real.exp (β₀ * f x)) s) :
    Tendsto (fun n : ℕ => (∫ x in s, Real.exp (n * f x)) /
        (Real.exp (n * f x₀) * √(2 * Real.pi / (n * (-f'')))))
      atTop (𝓝 1) :=
  (tendsto_setIntegral_exp_mul_div_exp_mul_sqrt_atTop hs hfm hs_nhds hf_quad hf'' hsep
    hint).comp tendsto_natCast_atTop_atTop

/-- **Weighted sharp Laplace asymptotic with a vector-valued amplitude** on a measurable set
`s ∈ 𝓝 x₀`: `(exp (β f x₀) √(2π / (β (-f''))))⁻¹ • ∫ x in s, exp (β f x) • g x → g x₀`. -/
theorem tendsto_setIntegral_exp_mul_smul_div_sqrt_atTop {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {s : Set ℝ} (hs : MeasurableSet s)
    {f : ℝ → ℝ} {g : ℝ → E} {x₀ f'' β₀ : ℝ} (hfm : Measurable f)
    (hs_nhds : s ∈ 𝓝 x₀)
    (hg_cont : ContinuousAt g x₀)
    (hf_quad : (fun x : ℝ => f x - f x₀ - (f'' / 2) * (x - x₀) ^ 2) =o[𝓝 x₀]
      fun x : ℝ => (x - x₀) ^ 2)
    (hf'' : f'' < 0)
    (hsep_U : ∀ U ∈ 𝓝 x₀, ∃ δ > 0, ∀ᵐ x ∂(volume.restrict s), x ∉ U → f x ≤ f x₀ - δ)
    (hint_f : IntegrableOn (fun x => Real.exp (β₀ * f x)) s)
    (hint_g : IntegrableOn (fun x => Real.exp (β₀ * f x) • g x) s) :
    Tendsto (fun β : ℝ => (Real.exp (β * f x₀) * √(2 * Real.pi / (β * (-f''))))⁻¹ •
        ∫ x in s, Real.exp (β * f x) • g x) atTop (𝓝 (g x₀)) := by
  have hsep : ∀ δ > 0, ∃ η > 0, ∀ᵐ x ∂(volume.restrict s), δ ≤ |x - x₀| → f x ≤ f x₀ - η := by
    intro δ hδ
    obtain ⟨η, hη, hη_ae⟩ := hsep_U (Metric.ball x₀ δ) (Metric.ball_mem_nhds x₀ hδ)
    refine ⟨η, hη, hη_ae.mono fun x hx hx_dist => hx ?_⟩
    simpa [Metric.mem_ball, Real.dist_eq, not_lt] using hx_dist
  have hf_top := ae_le_of_isLittleO_sub_sq_of_forall_le_sub hf_quad hf'' hsep
  have hf_cont : ContinuousAt f x₀ := by
    have hsq : Tendsto (fun x : ℝ => (x - x₀) ^ 2) (𝓝 x₀) (𝓝 0) := by
      have h : Continuous (fun x : ℝ => (x - x₀) ^ 2) := by fun_prop
      simpa using h.tendsto x₀
    have hquad : Tendsto (fun x : ℝ => f x₀ + (f'' / 2) * (x - x₀) ^ 2) (𝓝 x₀) (𝓝 (f x₀)) := by
      simpa using (hsq.const_mul (f'' / 2)).const_add (f x₀)
    have h := (hf_quad.trans_tendsto hsq).add hquad
    rw [zero_add] at h
    exact h.congr fun x => by ring
  have hx₀ : x₀ ∈ (volume.restrict s).support :=
    Measure.interior_inter_support
      ⟨mem_interior_iff_mem_nhds.2 hs_nhds, by simp [Measure.support_eq_univ]⟩
  have hratio := tendsto_integral_exp_mul_smul_div_integral_exp_mul_atTop
    (μ := volume.restrict s) hfm hf_cont hg_cont hx₀ hsep_U hint_f hint_g
  have hsharp := tendsto_setIntegral_exp_mul_div_exp_mul_sqrt_atTop hs hfm hs_nhds hf_quad
    hf'' hsep hint_f
  have hmul := hsharp.smul hratio
  rw [one_smul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop β₀] with β hβ_pos hβ_ge
  have hint_β : Integrable (fun x => Real.exp (β * f x)) (volume.restrict s) := by
    have h1 : Integrable (fun x => Real.exp (-(β * -f x))) (volume.restrict s) :=
      integrable_exp_neg_mul_of_le_of_ae_ge hfm.neg.aemeasurable
        (hf_top.mono fun _ hx => neg_le_neg hx) (by simpa using hint_f.integrable) hβ_ge
    simpa using h1
  have hpos_int : 0 < ∫ x in s, Real.exp (β * f x) := by
    have : NeZero (volume.restrict s) := ⟨fun h => by simp [h] at hx₀⟩
    exact integral_exp_pos hint_β
  rw [smul_smul, div_mul_eq_mul_div, mul_inv_cancel₀ hpos_int.ne', one_div]

/-- **Weighted sharp Laplace asymptotic** on a measurable set `s ∈ 𝓝 x₀`: multiplying the
ratio limit `(∫ x in s, g x exp (β f x)) / ∫ x in s, exp (β f x) → g x₀` with the sharp
unweighted asymptotic gives
`(∫ x in s, g x exp (β f x)) / (exp (β f x₀) √(2π / (β (-f'')))) → g x₀`. -/
theorem tendsto_setIntegral_mul_exp_div_exp_mul_sqrt_atTop {s : Set ℝ} (hs : MeasurableSet s)
    {f g : ℝ → ℝ} {x₀ f'' β₀ : ℝ} (hfm : Measurable f)
    (hs_nhds : s ∈ 𝓝 x₀)
    (hg_cont : ContinuousAt g x₀)
    (hf_quad : (fun x : ℝ => f x - f x₀ - (f'' / 2) * (x - x₀) ^ 2) =o[𝓝 x₀]
      fun x : ℝ => (x - x₀) ^ 2)
    (hf'' : f'' < 0)
    (hsep_U : ∀ U ∈ 𝓝 x₀, ∃ δ > 0, ∀ᵐ x ∂(volume.restrict s), x ∉ U → f x ≤ f x₀ - δ)
    (hint_f : IntegrableOn (fun x => Real.exp (β₀ * f x)) s)
    (hint_g : IntegrableOn (fun x => g x * Real.exp (β₀ * f x)) s) :
    Tendsto (fun β : ℝ => (∫ x in s, g x * Real.exp (β * f x)) /
        (Real.exp (β * f x₀) * √(2 * Real.pi / (β * (-f'')))))
      atTop (𝓝 (g x₀)) := by
  have hint_g' : IntegrableOn (fun x => Real.exp (β₀ * f x) • g x) s := by
    simpa only [smul_eq_mul, mul_comm] using hint_g
  refine (tendsto_setIntegral_exp_mul_smul_div_sqrt_atTop hs hfm hs_nhds hg_cont hf_quad
    hf'' hsep_U hint_f hint_g').congr fun β => ?_
  simp only [smul_eq_mul, div_eq_inv_mul, mul_comm (g _)]

/-- Every point of `Icc a b` (when `a < b`) lies in the support of `volume.restrict (Icc a b)`. -/
theorem mem_support_volume_restrict_Icc {a b x₀ : ℝ} (hab : a < b) (hx₀ : x₀ ∈ Icc a b) :
    x₀ ∈ (volume.restrict (Icc a b)).support := by
  refine (Measure.mem_support_iff_forall x₀).2 fun U hU => ?_
  obtain ⟨r, hr0, hr⟩ := Metric.mem_nhds_iff.1 hU
  have hsub : Ioo (max a (x₀ - r)) (min b (x₀ + r)) ⊆ U ∩ Icc a b := fun x hx =>
    ⟨hr (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            exact ⟨by linarith [hx.1, le_max_right a (x₀ - r)],
              by linarith [hx.2, min_le_right b (x₀ + r)]⟩),
      ⟨(le_max_left a (x₀ - r)).trans hx.1.le, hx.2.le.trans (min_le_left b (x₀ + r))⟩⟩
  have hlt : max a (x₀ - r) < min b (x₀ + r) := by
    simp only [max_lt_iff, lt_min_iff]
    exact ⟨⟨hab, by linarith [hx₀.2]⟩, ⟨by linarith [hx₀.1], by linarith⟩⟩
  rw [Measure.restrict_apply' measurableSet_Icc]
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_pos.2 (sub_pos.2 hlt)

/-- **Interval `[a, b]` sharp Laplace asymptotic** from local quadratic expansion at a unique
interior maximizer `x₀ ∈ (a, b)`:
`(∫ x in a..b, exp (β f x)) / (exp (β f x₀) * √(2π / (β (-f'')))) → 1` as `β → ∞`. -/
theorem tendsto_intervalIntegral_exp_mul_div_sqrt_atTop {a b x₀ f'' : ℝ} {f : ℝ → ℝ}
    (hx₀ : x₀ ∈ Ioo a b) (hf_cont : ContinuousOn f (Icc a b))
    (hmax : IsMaxOn f (Icc a b) x₀) (huniq : ∀ x ∈ Icc a b, f x = f x₀ → x = x₀)
    (hf_quad : (fun x : ℝ => f x - f x₀ - (f'' / 2) * (x - x₀) ^ 2) =o[𝓝 x₀]
      fun x : ℝ => (x - x₀) ^ 2)
    (hf'' : f'' < 0) :
    Tendsto (fun β : ℝ => (∫ x in a..b, Real.exp (β * f x)) /
        (Real.exp (β * f x₀) * √(2 * Real.pi / (β * (-f'')))))
      atTop (𝓝 1) := by
  have hab : a < b := hx₀.1.trans hx₀.2
  have hs_nhds : Icc a b ∈ 𝓝 x₀ := mem_nhds_iff.2 ⟨Ioo a b, Ioo_subset_Icc_self, isOpen_Ioo, hx₀⟩
  let f₀ : ℝ → ℝ := (Icc a b).piecewise f 0
  have hf₀_meas : Measurable f₀ := by
    classical exact hf_cont.measurable_piecewise continuous_zero.continuousOn measurableSet_Icc
  have hf₀_eq : ∀ x ∈ Icc a b, f₀ x = f x := fun x hx => Set.piecewise_eq_of_mem _ _ _ hx
  have hf₀_quad : (fun x : ℝ => f₀ x - f₀ x₀ - (f'' / 2) * (x - x₀) ^ 2) =o[𝓝 x₀]
      fun x : ℝ => (x - x₀) ^ 2 := by
    refine hf_quad.congr' ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [hs_nhds] with x hx
    rw [hf₀_eq x hx, hf₀_eq x₀ (Ioo_subset_Icc_self hx₀)]
  have hsep : ∀ δ > 0, ∃ η > 0,
      ∀ᵐ x ∂(volume.restrict (Icc a b)), δ ≤ |x - x₀| → f₀ x ≤ f₀ x₀ - η := by
    intro δ hδ
    obtain ⟨η, hη, h⟩ := exists_pos_forall_le_sub_of_isCompact isCompact_Icc hf_cont hmax huniq
      (Metric.ball_mem_nhds x₀ hδ)
    refine ⟨η, hη, ?_⟩
    rw [ae_restrict_iff' measurableSet_Icc]
    refine ae_of_all _ fun x hx hx_dist => ?_
    rw [hf₀_eq x hx, hf₀_eq x₀ (Ioo_subset_Icc_self hx₀)]
    refine h x hx ?_
    simpa [Metric.mem_ball, Real.dist_eq, not_lt] using hx_dist
  have hint : IntegrableOn (fun x => Real.exp (0 * f₀ x)) (Icc a b) := by
    simp only [zero_mul, Real.exp_zero]
    exact integrableOn_const measure_Icc_lt_top.ne
  have hmain := tendsto_setIntegral_exp_mul_div_exp_mul_sqrt_atTop measurableSet_Icc hf₀_meas
    hs_nhds hf₀_quad hf'' hsep hint
  rw [hf₀_eq x₀ (Ioo_subset_Icc_self hx₀)] at hmain
  refine hmain.congr fun β => ?_
  rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc]
  congr 1
  exact setIntegral_congr_fun measurableSet_Icc fun x hx => by rw [hf₀_eq x hx]

/-- **Theorem 2 (Laplace method) on `[a, b]`** (Krzakala--Zdeborová, Chapter 1, Section 1.2.2):
if `f` is `C²` on `[a, b]` with unique maximizer `x₀ ∈ (a, b)` and `f''(x₀) < 0`, then
`(∫ x in a..b, exp (n f x)) / (exp (n f x₀) √(2π / (n (-f''(x₀))))) → 1` as `n → ∞`. -/
theorem tendsto_intervalIntegral_exp_natCast_mul_div_sqrt_of_contDiffOn {a b x₀ : ℝ}
    {f : ℝ → ℝ} (hx₀ : x₀ ∈ Ioo a b) (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hmax : IsMaxOn f (Icc a b) x₀) (huniq : ∀ x ∈ Icc a b, f x = f x₀ → x = x₀)
    (hf'' : iteratedDeriv 2 f x₀ < 0) :
    Tendsto (fun n : ℕ => (∫ x in a..b, Real.exp (n * f x)) /
        (Real.exp (n * f x₀) * √(2 * Real.pi / (n * (-iteratedDeriv 2 f x₀)))))
      atTop (𝓝 1) := by
  have hs_nhds : Icc a b ∈ 𝓝 x₀ := mem_nhds_iff.2 ⟨Ioo a b, Ioo_subset_Icc_self, isOpen_Ioo, hx₀⟩
  have hlocal : IsLocalMax f x₀ := Filter.mem_of_superset hs_nhds fun _ hx => hmax hx
  have hquad := isLittleO_sub_taylor_two_of_contDiffOn hs_nhds hf hlocal
  exact (tendsto_intervalIntegral_exp_mul_div_sqrt_atTop hx₀ hf.continuousOn hmax huniq hquad
    hf'').comp tendsto_natCast_atTop_atTop

/-- **Logarithmic limit in Theorem 2 on `[a, b]`** (without requiring `C²` smoothness or unique
maximizer): if `f` is continuous on `[a, b]` and attains its maximum at `x₀ ∈ [a, b]` with
`a < b`, then `n⁻¹ log ∫ x in a..b, exp (n f x) → f x₀`. -/
theorem tendsto_inv_mul_log_intervalIntegral_exp_natCast_mul {a b x₀ : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hx₀ : x₀ ∈ Icc a b) (hf_cont : ContinuousOn f (Icc a b))
    (hmax : IsMaxOn f (Icc a b) x₀) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (∫ x in a..b, Real.exp (n * f x)))
      atTop (𝓝 (f x₀)) := by
  let f₀ : ℝ → ℝ := (Icc a b).piecewise f 0
  have hf₀_meas : Measurable f₀ := by
    classical exact hf_cont.measurable_piecewise continuous_zero.continuousOn measurableSet_Icc
  have hf₀_eq : ∀ x ∈ Icc a b, f₀ x = f x := fun x hx => Set.piecewise_eq_of_mem _ _ _ hx
  -- Continuity within `[a, b]` only, so that `x₀` may be an endpoint of `[a, b]`
  have hf₀_top : ∀ᵐ x ∂(volume.restrict (Icc a b)), f₀ x ≤ f₀ x₀ := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact ae_of_all _ fun x hx => by rw [hf₀_eq x hx, hf₀_eq x₀ hx₀]; exact hmax hx
  have hint : Integrable (fun x => Real.exp (0 * f₀ x)) (volume.restrict (Icc a b)) := by
    simp only [zero_mul, Real.exp_zero]
    exact (integrableOn_const measure_Icc_lt_top.ne :
      IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc a b))
  have hmain := (tendsto_inv_mul_log_integral_exp_mul_of_continuousWithinAt hf₀_meas hf₀_top
    (ae_restrict_mem measurableSet_Icc) ((hf_cont x₀ hx₀).congr hf₀_eq (hf₀_eq x₀ hx₀))
    (mem_support_volume_restrict_Icc hab hx₀) hint).comp tendsto_natCast_atTop_atTop
  rw [hf₀_eq x₀ hx₀] at hmain
  refine hmain.congr fun n => ?_
  rw [Function.comp_apply, intervalIntegral.integral_of_le hab.le,
    ← integral_Icc_eq_integral_Ioc]
  congr 2
  exact setIntegral_congr_fun measurableSet_Icc fun x hx => by rw [hf₀_eq x hx]

/-- **Equation (1.13) on `[a, b]`:** if `f` is continuous on `[a, b]` with unique maximizer
`x₀ ∈ (a, b)` and `g` is integrable on `[a, b]` and continuous at `x₀`, then
`(∫ x in a..b, g x exp (n f x)) / (∫ x in a..b, exp (n f x)) → g x₀`. -/
theorem tendsto_intervalIntegral_mul_exp_natCast_div {a b x₀ : ℝ} {f g : ℝ → ℝ}
    (hx₀ : x₀ ∈ Ioo a b) (hf_cont : ContinuousOn f (Icc a b))
    (hmax : IsMaxOn f (Icc a b) x₀) (huniq : ∀ x ∈ Icc a b, f x = f x₀ → x = x₀)
    (hg_int : IntegrableOn g (Icc a b)) (hg_cont : ContinuousAt g x₀) :
    Tendsto (fun n : ℕ =>
        (∫ x in a..b, g x * Real.exp (n * f x)) / ∫ x in a..b, Real.exp (n * f x))
      atTop (𝓝 (g x₀)) := by
  have hab : a < b := hx₀.1.trans hx₀.2
  have hs_nhds : Icc a b ∈ 𝓝 x₀ := mem_nhds_iff.2 ⟨Ioo a b, Ioo_subset_Icc_self, isOpen_Ioo, hx₀⟩
  let f₀ : ℝ → ℝ := (Icc a b).piecewise f 0
  have hf₀_meas : Measurable f₀ := by
    classical exact hf_cont.measurable_piecewise continuous_zero.continuousOn measurableSet_Icc
  have hf₀_eq : ∀ x ∈ Icc a b, f₀ x = f x := fun x hx => Set.piecewise_eq_of_mem _ _ _ hx
  have hμK : ∀ᵐ x ∂(volume.restrict (Icc a b)), x ∈ Icc a b := ae_restrict_mem measurableSet_Icc
  have hf₀_cont : ContinuousOn f₀ (Icc a b) :=
    hf_cont.congr hf₀_eq
  have hf₀_max : IsMaxOn f₀ (Icc a b) x₀ := by
    refine isMaxOn_iff.2 fun x hx => ?_
    rw [hf₀_eq x hx, hf₀_eq x₀ (Ioo_subset_Icc_self hx₀)]
    exact hmax hx
  have hf₀_uniq : ∀ x ∈ Icc a b, f₀ x = f₀ x₀ → x = x₀ := fun x hx heq => by
    rw [hf₀_eq x hx, hf₀_eq x₀ (Ioo_subset_Icc_self hx₀)] at heq
    exact huniq x hx heq
  have : IsFiniteMeasure (volume.restrict (Icc a b)) :=
    ⟨by simp [Measure.restrict_apply' measurableSet_Icc]⟩
  have hmain := (tendsto_integral_mul_exp_div_of_isCompact (μ := volume.restrict (Icc a b))
    hμK isCompact_Icc hf₀_meas hf₀_cont hs_nhds
    (mem_support_volume_restrict_Icc hab (Ioo_subset_Icc_self hx₀)) hf₀_max hf₀_uniq
    hg_int hg_cont).comp tendsto_natCast_atTop_atTop
  refine hmain.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Icc fun x hx => by rw [hf₀_eq x hx]
  · exact setIntegral_congr_fun measurableSet_Icc fun x hx => by rw [hf₀_eq x hx]

end SharpLaplace
