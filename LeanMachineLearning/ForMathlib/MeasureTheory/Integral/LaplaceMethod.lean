/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.QuadraticTaylor
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ShiftedGaussian
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedLaplace
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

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

section GaussianHelpers

/-- Exponential tail bound for a shifted Gaussian outside `Metric.ball x₀ δ`:
for `a > 0`, `δ > 0`, `β ≥ 1`,
`∫ x in (Metric.ball x₀ δ)ᶜ, exp (-β a (x - x₀)²) ≤ exp (-((β - 1) a δ²)) √(π / a)`. -/
theorem setIntegral_compl_ball_exp_neg_mul_sq_le {x₀ a δ β : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hβ : 1 ≤ β) :
    ∫ x in (Metric.ball x₀ δ)ᶜ, Real.exp (-(β * a) * (x - x₀) ^ 2) ≤
      Real.exp (-((β - 1) * a * δ ^ 2)) * √(Real.pi / a) := by
  have hint_a : Integrable (fun x : ℝ => Real.exp (-a * (x - x₀) ^ 2)) :=
    integrable_exp_neg_mul_sq_sub ha x₀
  have hint_ba : Integrable (fun x : ℝ => Real.exp (-(β * a) * (x - x₀) ^ 2)) :=
    integrable_exp_neg_mul_sq_sub (mul_pos (by linarith) ha) x₀
  calc ∫ x in (Metric.ball x₀ δ)ᶜ, Real.exp (-(β * a) * (x - x₀) ^ 2)
      ≤ ∫ x in (Metric.ball x₀ δ)ᶜ,
          Real.exp (-((β - 1) * a * δ ^ 2)) * Real.exp (-a * (x - x₀) ^ 2) := by
        refine setIntegral_mono_on hint_ba.integrableOn (hint_a.const_mul _).integrableOn
          measurableSet_ball.compl fun x hx => ?_
        have hx_ge : δ ≤ |x - x₀| := by
          simpa [Metric.mem_ball, Real.dist_eq, not_lt] using hx
        have hsq : δ ^ 2 ≤ (x - x₀) ^ 2 := by
          rw [← sq_abs (x - x₀)]
          exact pow_le_pow_left₀ hδ.le hx_ge 2
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have hmul : 0 ≤ (β - 1) * a * ((x - x₀) ^ 2 - δ ^ 2) :=
          mul_nonneg (mul_nonneg (sub_nonneg.2 hβ) ha.le) (sub_nonneg.2 hsq)
        linarith
    _ ≤ ∫ x : ℝ, Real.exp (-((β - 1) * a * δ ^ 2)) * Real.exp (-a * (x - x₀) ^ 2) :=
        setIntegral_le_integral (hint_a.const_mul _) (ae_of_all _ fun _ => by positivity)
    _ = Real.exp (-((β - 1) * a * δ ^ 2)) * √(Real.pi / a) := by
        rw [integral_const_mul, integral_exp_neg_mul_sq_sub x₀]

/-- The ratio of the local Gaussian integral on `Metric.ball x₀ δ` to the full Gaussian integral
`√(π / (β a))` tends to `1` as `β → ∞`. -/
theorem tendsto_setIntegral_ball_exp_neg_mul_sq_div_sqrt (x₀ : ℝ) {a δ : ℝ} (ha : 0 < a)
    (hδ : 0 < δ) :
    Tendsto (fun β : ℝ =>
        (∫ x in Metric.ball x₀ δ, Real.exp (-(β * a) * (x - x₀) ^ 2)) / √(Real.pi / (β * a)))
      atTop (𝓝 1) := by
  have hsqrt_eq : ∀ {β : ℝ}, 0 < β →
      √(Real.pi / a) / √(Real.pi / (β * a)) = √β := fun {β} hβ => by
    rw [← Real.sqrt_div (div_nonneg Real.pi_pos.le ha.le)]
    have hdiv : (Real.pi / a) / (Real.pi / (β * a)) = β := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [ha.ne', hβ.ne', hpi]
    rw [hdiv]
  have htail_lim : Tendsto (fun β : ℝ =>
      √β * Real.exp (-((β - 1) * a * δ ^ 2))) atTop (𝓝 0) := by
    have had : 0 < a * δ ^ 2 := mul_pos ha (sq_pos_of_pos hδ)
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) (a * δ ^ 2) had).const_mul
      (Real.exp (a * δ ^ 2))
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    rw [Real.sqrt_eq_rpow, ← mul_assoc, mul_comm (Real.exp (a * δ ^ 2)), mul_assoc, ← Real.exp_add]
    congr 2
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub htail_lim) tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
    have hβ_pos : 0 < β := by linarith
    have hs_pos : 0 < √(Real.pi / (β * a)) := Real.sqrt_pos.2 (by positivity)
    have hint_ba : Integrable (fun x : ℝ => Real.exp (-(β * a) * (x - x₀) ^ 2)) :=
      integrable_exp_neg_mul_sq_sub (mul_pos hβ_pos ha) x₀
    have hsplit := integral_add_compl (s := Metric.ball x₀ δ) measurableSet_ball hint_ba
    have hfull : ∫ x : ℝ, Real.exp (-(β * a) * (x - x₀) ^ 2) = √(Real.pi / (β * a)) :=
      integral_exp_neg_mul_sq_sub x₀
    have htail := setIntegral_compl_ball_exp_neg_mul_sq_le (x₀ := x₀) ha hδ hβ
    have hlow : √(Real.pi / (β * a)) - Real.exp (-((β - 1) * a * δ ^ 2)) * √(Real.pi / a) ≤
        ∫ x in Metric.ball x₀ δ, Real.exp (-(β * a) * (x - x₀) ^ 2) := by
      linarith
    calc 1 - √β * Real.exp (-((β - 1) * a * δ ^ 2))
        = (√(Real.pi / (β * a)) - Real.exp (-((β - 1) * a * δ ^ 2)) * √(Real.pi / a)) /
            √(Real.pi / (β * a)) := by
          rw [sub_div, div_self hs_pos.ne', mul_div_assoc, hsqrt_eq hβ_pos, mul_comm]
      _ ≤ _ := div_le_div_of_nonneg_right hlow hs_pos.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    have hs_pos : 0 < √(Real.pi / (β * a)) := Real.sqrt_pos.2 (by positivity)
    have hint_ba : Integrable (fun x : ℝ => Real.exp (-(β * a) * (x - x₀) ^ 2)) :=
      integrable_exp_neg_mul_sq_sub (mul_pos hβ ha) x₀
    have hle : ∫ x in Metric.ball x₀ δ, Real.exp (-(β * a) * (x - x₀) ^ 2) ≤
        √(Real.pi / (β * a)) := by
      calc ∫ x in Metric.ball x₀ δ, Real.exp (-(β * a) * (x - x₀) ^ 2)
          ≤ ∫ x : ℝ, Real.exp (-(β * a) * (x - x₀) ^ 2) :=
            setIntegral_le_integral hint_ba (ae_of_all _ fun _ => (Real.exp_pos _).le)
        _ = √(Real.pi / (β * a)) := integral_exp_neg_mul_sq_sub x₀
    exact (div_le_one hs_pos).2 hle

end GaussianHelpers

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
  set c : ℝ := -f'' / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have h2c : 2 * c = -f'' := by dsimp [c]; ring
  set β₁ : ℝ := max β₀ 0
  have hβ₁_ge : β₀ ≤ β₁ := le_max_left _ _
  set d : ℝ → ℝ := fun x => f x₀ - f x
  have hdm : Measurable d := measurable_const.sub hfm
  have hd0 : ∀ᵐ x ∂(volume.restrict s), 0 ≤ d x := hf_top.mono fun _ hx => sub_nonneg.2 hx
  have hint_d0 : Integrable (fun x => Real.exp (-(β₀ * d x))) (volume.restrict s) := by
    refine (hint.mul_const (Real.exp (-(β₀ * f x₀)))).congr (ae_of_all _ fun x => ?_)
    dsimp only
    rw [← Real.exp_add]; congr 1; dsimp [d]; ring
  have hint_d1 : Integrable (fun x => Real.exp (-(β₁ * d x))) (volume.restrict s) :=
    integrable_exp_neg_mul_of_le hd0 hdm.aemeasurable hint_d0 hβ₁_ge
  set Ctail : ℝ := ∫ x in s, Real.exp (-(β₁ * d x))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsqrt_cont : ContinuousAt (fun t : ℝ => √(c / t)) c :=
    (continuousAt_const.div continuousAt_id hc.ne').sqrt
  have hsqrt_ev : ∀ᶠ t in 𝓝 c, |√(c / t) - 1| < ε / 2 := by
    have h1 : √(c / c) = 1 := by rw [div_self hc.ne', Real.sqrt_one]
    have hmem : Metric.ball (1 : ℝ) (ε / 2) ∈ 𝓝 (√(c / c)) := by
      rw [h1]
      exact Metric.ball_mem_nhds 1 (half_pos hε)
    simpa [Real.dist_eq] using hsqrt_cont.eventually hmem
  obtain ⟨r, hr0, hr⟩ := Metric.eventually_nhds_iff.1 hsqrt_ev
  set ε₀ : ℝ := min (c / 2) (r / 2)
  have hε₀ : 0 < ε₀ := lt_min (half_pos hc) (half_pos hr0)
  have hε₀_lt_c : ε₀ < c := (min_le_left _ _).trans_lt (half_lt_self hc)
  have hlo : |√(c / (c + ε₀)) - 1| < ε / 2 := by
    refine hr ?_
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε₀]
    exact (min_le_right _ _).trans_lt (half_lt_self hr0)
  have hhi : |√(c / (c - ε₀)) - 1| < ε / 2 := by
    refine hr ?_
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hε₀]
    exact (min_le_right _ _).trans_lt (half_lt_self hr0)
  have hquad_ev := (Asymptotics.isLittleO_iff.1 hf_quad) hε₀
  obtain ⟨δ₀, hδ₀, hδ₀_prop⟩ := Metric.eventually_nhds_iff.1 hquad_ev
  obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.mem_nhds_iff.1 hs_nhds
  set δ : ℝ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  set U : Set ℝ := Metric.ball x₀ δ
  have hUs : U ⊆ s := fun x hx => hδ₁_sub ((Metric.ball_subset_ball (min_le_right _ _)) hx)
  have hU_sand : ∀ x ∈ U,
      -(c + ε₀) * (x - x₀) ^ 2 ≤ f x - f x₀ ∧ f x - f x₀ ≤ -(c - ε₀) * (x - x₀) ^ 2 := by
    intro x hx
    have hx0 : dist x x₀ < δ₀ := (Metric.ball_subset_ball (min_le_left _ _)) hx
    have hq := hδ₀_prop hx0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (x - x₀)), abs_le] at hq
    have hc_eq : f'' / 2 = -c := by dsimp [c]; ring
    rw [hc_eq] at hq
    constructor <;> linarith
  obtain ⟨η, hη, hη_ae⟩ := hsep δ hδ
  have h_low_lim := tendsto_setIntegral_ball_exp_neg_mul_sq_div_sqrt x₀ (add_pos hc hε₀) hδ
  have h_hi_lim := tendsto_setIntegral_ball_exp_neg_mul_sq_div_sqrt x₀ (sub_pos.2 hε₀_lt_c) hδ
  have h_tail_lim : Tendsto (fun β : ℝ =>
      (Real.exp (-(β - β₁) * η) * Ctail) / √(Real.pi / (β * c))) atTop (𝓝 0) := by
    have hsqrt_c : ∀ {β : ℝ}, 0 < β →
        (Real.exp (-(β - β₁) * η) * Ctail) / √(Real.pi / (β * c)) =
          (Ctail * Real.exp (β₁ * η) / √(Real.pi / c)) * (√β * Real.exp (-(β * η))) := by
      intro β hβ
      have h1 : √(Real.pi / (β * c)) = √(Real.pi / c) / √β := by
        rw [← Real.sqrt_div (div_nonneg Real.pi_pos.le hc.le)]
        congr 1
        field_simp [hc.ne', hβ.ne']
      have h2 : Real.exp (-(β - β₁) * η) = Real.exp (β₁ * η) * Real.exp (-(β * η)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h1, h2]
      field_simp [Real.sqrt_pos.2 (div_pos Real.pi_pos hc) |>.ne']
    have hdecay : Tendsto (fun β : ℝ => √β * Real.exp (-(β * η))) atTop (𝓝 0) := by
      have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) η hη
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
      rw [Real.sqrt_eq_rpow, neg_mul, mul_comm β η]
    have hprod := hdecay.const_mul (Ctail * Real.exp (β₁ * η) / √(Real.pi / c))
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    exact (hsqrt_c hβ).symm
  have h_eps_half : 0 < ε / 2 := half_pos hε
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop β₁,
    h_low_lim.eventually (Metric.ball_mem_nhds 1 (by
      have : 0 < (ε / 2) / (2 * √(c / (c + ε₀))) := by positivity
      exact this)),
    h_hi_lim.eventually (Metric.ball_mem_nhds 1 (by
      have : 0 < (ε / 4) / (2 * √(c / (c - ε₀))) := by positivity
      exact this)),
    h_tail_lim.eventually (gt_mem_nhds (half_pos h_eps_half))] with
    β hβ_pos hβ_ge hlow_ball hhi_ball htail_small
  have hZd : Integrable (fun x => Real.exp (-(β * d x))) (volume.restrict s) :=
    integrable_exp_neg_mul_of_le hd0 hdm.aemeasurable hint_d1 hβ_ge
  have h_split := integral_add_compl (s := U) (μ := volume.restrict s) measurableSet_ball hZd
  have hU_inter : (volume.restrict s).restrict U = volume.restrict U := by
    rw [Measure.restrict_restrict measurableSet_ball, Set.inter_eq_left.2 hUs]
  have hU_eq : ∫ x in U, Real.exp (-(β * d x)) ∂(volume.restrict s) =
      ∫ x in U, Real.exp (β * (f x - f x₀)) := by
    rw [hU_inter]
    refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
    congr 1; dsimp [d]; ring
  have h_low_U : ∫ x in U, Real.exp (-(β * (c + ε₀)) * (x - x₀) ^ 2) ≤
      ∫ x in U, Real.exp (β * (f x - f x₀)) := by
    refine setIntegral_mono_on
      (integrable_exp_neg_mul_sq_sub (mul_pos hβ_pos (add_pos hc hε₀)) x₀).integrableOn
      (by
        change Integrable _ (volume.restrict U)
        rw [← hU_inter]
        exact hZd.integrableOn.congr_fun
          (fun x _ => congrArg Real.exp (by dsimp [d]; ring)) measurableSet_ball)
      measurableSet_ball fun x hx => Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left (hU_sand x hx).1 hβ_pos.le
    linarith
  have h_hi_U : ∫ x in U, Real.exp (β * (f x - f x₀)) ≤
      ∫ x in U, Real.exp (-(β * (c - ε₀)) * (x - x₀) ^ 2) := by
    refine setIntegral_mono_on
      (by
        change Integrable _ (volume.restrict U)
        rw [← hU_inter]
        exact hZd.integrableOn.congr_fun
          (fun x _ => congrArg Real.exp (by dsimp [d]; ring)) measurableSet_ball)
      (integrable_exp_neg_mul_sq_sub (mul_pos hβ_pos (sub_pos.2 hε₀_lt_c)) x₀).integrableOn
      measurableSet_ball fun x hx => Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left (hU_sand x hx).2 hβ_pos.le
    linarith
  have h_tail_bound : ∫ x in Uᶜ, Real.exp (-(β * d x)) ∂(volume.restrict s) ≤
      Real.exp (-(β - β₁) * η) * Ctail := by
    calc ∫ x in Uᶜ, Real.exp (-(β * d x)) ∂(volume.restrict s)
        ≤ ∫ x in Uᶜ, Real.exp (-(β - β₁) * η) * Real.exp (-(β₁ * d x)) ∂(volume.restrict s) := by
          refine integral_mono_ae hZd.integrableOn (hint_d1.const_mul _).integrableOn ?_
          have hUc : MeasurableSet Uᶜ := measurableSet_ball.compl
          change ∀ᵐ x ∂((volume.restrict s).restrict Uᶜ), _
          rw [ae_restrict_iff' hUc]
          filter_upwards [hη_ae] with x hx_ae hxU
          have hx_dist : δ ≤ |x - x₀| := by
            simpa [U, Metric.mem_ball, Real.dist_eq, not_lt] using hxU
          have hdx : η ≤ d x := by have := hx_ae hx_dist; dsimp [d]; linarith
          rw [← Real.exp_add]
          have := mul_le_mul_of_nonneg_left hdx (sub_nonneg.2 hβ_ge)
          exact Real.exp_le_exp.2 (by linarith)
      _ ≤ ∫ x in s, Real.exp (-(β - β₁) * η) * Real.exp (-(β₁ * d x)) :=
          setIntegral_le_integral (hint_d1.const_mul _) (ae_of_all _ fun _ => by positivity)
      _ = Real.exp (-(β - β₁) * η) * Ctail := integral_const_mul _ _
  have h_tail_nonneg : 0 ≤ ∫ x in Uᶜ, Real.exp (-(β * d x)) ∂(volume.restrict s) :=
    integral_nonneg fun _ => (Real.exp_pos _).le
  have h_ratio_eq : (∫ x in s, Real.exp (β * f x)) /
        (Real.exp (β * f x₀) * √(2 * Real.pi / (β * (-f'')))) =
      (∫ x in s, Real.exp (-(β * d x))) / √(Real.pi / (β * c)) := by
    have h_num : ∫ x in s, Real.exp (β * f x) =
        Real.exp (β * f x₀) * ∫ x in s, Real.exp (-(β * d x)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hs fun x _ => ?_
      rw [← Real.exp_add]; congr 1; dsimp [d]; ring
    have h_den : 2 * Real.pi / (β * (-f'')) = Real.pi / (β * c) := by
      rw [← h2c]; field_simp
    rw [h_num, h_den, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  have h_full_eq : ∫ x in s, Real.exp (-(β * d x)) =
      (∫ x in U, Real.exp (β * (f x - f x₀))) +
        ∫ x in Uᶜ, Real.exp (-(β * d x)) ∂(volume.restrict s) := by
    rw [← h_split, hU_eq]
  have hs0 : 0 < √(Real.pi / (β * c)) := Real.sqrt_pos.2 (by positivity)
  have hs_lo : 0 < √(Real.pi / (β * (c + ε₀))) := Real.sqrt_pos.2 (by positivity)
  have hs_hi : 0 < √(Real.pi / (β * (c - ε₀))) := Real.sqrt_pos.2 (by positivity)
  have h_sqrt_lo_eq : √(Real.pi / (β * (c + ε₀))) / √(Real.pi / (β * c)) = √(c / (c + ε₀)) := by
    rw [← Real.sqrt_div (div_nonneg Real.pi_pos.le (by positivity))]
    congr 1; field_simp [Real.pi_pos.ne', hβ_pos.ne', hc.ne']
  have h_sqrt_hi_eq : √(Real.pi / (β * (c - ε₀))) / √(Real.pi / (β * c)) = √(c / (c - ε₀)) := by
    rw [← Real.sqrt_div (div_nonneg Real.pi_pos.le (by positivity))]
    congr 1; field_simp [Real.pi_pos.ne', hβ_pos.ne', hc.ne']
  have hlow_q := hlow_ball
  rw [Real.dist_eq, abs_lt] at hlow_q
  have hhi_q := hhi_ball
  rw [Real.dist_eq, abs_lt] at hhi_q
  have h_lower_bound : √(c / (c + ε₀)) - ε / 2 ≤
      (∫ x in s, Real.exp (-(β * d x))) / √(Real.pi / (β * c)) := by
    have h1 : (1 - (ε / 2) / (2 * √(c / (c + ε₀)))) * √(c / (c + ε₀)) ≤
        (∫ x in U, Real.exp (β * (f x - f x₀))) / √(Real.pi / (β * c)) := by
      have hdiv_lo : (1 - (ε / 2) / (2 * √(c / (c + ε₀)))) * √(Real.pi / (β * (c + ε₀))) ≤
          ∫ x in U, Real.exp (-(β * (c + ε₀)) * (x - x₀) ^ 2) := by
        have := hlow_q.1
        rw [← le_div_iff₀ hs_lo]
        linarith
      calc (1 - (ε / 2) / (2 * √(c / (c + ε₀)))) * √(c / (c + ε₀))
          = ((1 - (ε / 2) / (2 * √(c / (c + ε₀)))) * √(Real.pi / (β * (c + ε₀)))) /
              √(Real.pi / (β * c)) := by
            rw [mul_div_assoc, h_sqrt_lo_eq]
        _ ≤ (∫ x in U, Real.exp (-(β * (c + ε₀)) * (x - x₀) ^ 2)) / √(Real.pi / (β * c)) :=
            div_le_div_of_nonneg_right hdiv_lo hs0.le
        _ ≤ (∫ x in U, Real.exp (β * (f x - f x₀))) / √(Real.pi / (β * c)) :=
            div_le_div_of_nonneg_right h_low_U hs0.le
    have h2 : (1 - (ε / 2) / (2 * √(c / (c + ε₀)))) * √(c / (c + ε₀)) =
        √(c / (c + ε₀)) - ε / 4 := by
      have hsqpos : 0 < √(c / (c + ε₀)) := Real.sqrt_pos.2 (div_pos hc (add_pos hc hε₀))
      field_simp [hsqpos.ne']; ring
    have h3 : (∫ x in U, Real.exp (β * (f x - f x₀))) / √(Real.pi / (β * c)) ≤
        (∫ x in s, Real.exp (-(β * d x))) / √(Real.pi / (β * c)) := by
      rw [h_full_eq, add_div]
      linarith [div_nonneg h_tail_nonneg hs0.le]
    linarith
  have h_upper_bound : (∫ x in s, Real.exp (-(β * d x))) / √(Real.pi / (β * c)) ≤
      √(c / (c - ε₀)) + ε / 2 := by
    have h1 : (∫ x in U, Real.exp (β * (f x - f x₀))) / √(Real.pi / (β * c)) ≤
        (1 + (ε / 4) / (2 * √(c / (c - ε₀)))) * √(c / (c - ε₀)) := by
      have hdiv_hi : ∫ x in U, Real.exp (-(β * (c - ε₀)) * (x - x₀) ^ 2) ≤
          (1 + (ε / 4) / (2 * √(c / (c - ε₀)))) * √(Real.pi / (β * (c - ε₀))) := by
        have := hhi_q.2
        rw [← div_le_iff₀ hs_hi]
        linarith
      calc (∫ x in U, Real.exp (β * (f x - f x₀))) / √(Real.pi / (β * c))
          ≤ (∫ x in U, Real.exp (-(β * (c - ε₀)) * (x - x₀) ^ 2)) / √(Real.pi / (β * c)) :=
            div_le_div_of_nonneg_right h_hi_U hs0.le
        _ ≤ ((1 + (ε / 4) / (2 * √(c / (c - ε₀)))) * √(Real.pi / (β * (c - ε₀)))) /
              √(Real.pi / (β * c)) :=
            div_le_div_of_nonneg_right hdiv_hi hs0.le
        _ = (1 + (ε / 4) / (2 * √(c / (c - ε₀)))) * √(c / (c - ε₀)) := by
            rw [mul_div_assoc, h_sqrt_hi_eq]
    have h2 : (1 + (ε / 4) / (2 * √(c / (c - ε₀)))) * √(c / (c - ε₀)) =
        √(c / (c - ε₀)) + ε / 8 := by
      have hsqpos : 0 < √(c / (c - ε₀)) := Real.sqrt_pos.2 (div_pos hc (sub_pos.2 hε₀_lt_c))
      field_simp [hsqpos.ne']; ring
    have h3 : (∫ x in Uᶜ, Real.exp (-(β * d x)) ∂(volume.restrict s)) / √(Real.pi / (β * c)) ≤
        (Real.exp (-(β - β₁) * η) * Ctail) / √(Real.pi / (β * c)) :=
      div_le_div_of_nonneg_right h_tail_bound hs0.le
    rw [h_full_eq, add_div]
    linarith [htail_small]
  rw [Real.dist_eq, h_ratio_eq, abs_lt]
  rw [abs_lt] at hlo hhi
  constructor <;> linarith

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
    (hgm : AEStronglyMeasurable g (volume.restrict s)) (hs_nhds : s ∈ 𝓝 x₀)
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
    (μ := volume.restrict s) hfm hgm hf_cont hg_cont hx₀ hsep_U hint_f hint_g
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
  rw [smul_smul, div_eq_inv_mul, mul_assoc, mul_inv_cancel₀ hpos_int.ne', mul_one]

/-- **Weighted sharp Laplace asymptotic** on a measurable set `s ∈ 𝓝 x₀`: multiplying the
ratio limit `(∫ x in s, g x exp (β f x)) / ∫ x in s, exp (β f x) → g x₀` with the sharp
unweighted asymptotic gives
`(∫ x in s, g x exp (β f x)) / (exp (β f x₀) √(2π / (β (-f'')))) → g x₀`. -/
theorem tendsto_setIntegral_mul_exp_div_exp_mul_sqrt_atTop {s : Set ℝ} (hs : MeasurableSet s)
    {f g : ℝ → ℝ} {x₀ f'' β₀ : ℝ} (hfm : Measurable f)
    (hgm : AEStronglyMeasurable g (volume.restrict s)) (hs_nhds : s ∈ 𝓝 x₀)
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
  refine (tendsto_setIntegral_exp_mul_smul_div_sqrt_atTop hs hfm hgm hs_nhds hg_cont hf_quad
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
    intro x hx
    change f₀ x ≤ f₀ x₀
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
