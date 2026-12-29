/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy

/-!
# Real analyticity of an integral of a logarithm

If a positive function `f x a` of a real parameter `x` extends holomorphically in `x`, and the
variable `a` ranges over a compact set, then `x ↦ ∫ a, log (f x a) ∂μ` is real analytic. This is
`TauCeti.analyticOnNhd_integral_of_dominated` applied to the complex logarithm of the extension.

## Main results

* `MeasureTheory.analyticAt_integral_log`
-/

public section

open Set Metric Filter Function
open scoped Topology

namespace MeasureTheory

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
  {μ : Measure α} [IsFiniteMeasure μ]

/-- **An integral of a logarithm is analytic in a parameter** where the function is positive. Let
`F z a` be jointly continuous and holomorphic in `z`, equal to `f x a` for real `x`, and let `μ` be
carried by a compact set `s` on which `f x₀` is positive. Then `x ↦ ∫ a, log (f x a) ∂μ` is
analytic at `x₀`. -/
theorem analyticAt_integral_log {s : Set α} (hs : IsCompact s) (hμ : ∀ᵐ a ∂μ, a ∈ s)
    {f : ℝ → α → ℝ} {F : ℂ → α → ℂ} (hF : Continuous (uncurry F))
    (hd : ∀ a, Differentiable ℂ (F · a)) (hfF : ∀ (x : ℝ) a, F x a = f x a) {x₀ : ℝ}
    (hpos : ∀ a ∈ s, 0 < f x₀ a) :
    AnalyticAt ℝ (fun x ↦ ∫ a, Real.log (f x a) ∂μ) x₀ := by
  have hev : ∀ᶠ z in 𝓝 (x₀ : ℂ), ∀ a ∈ s, 0 < (F z a).re :=
    hs.eventually_forall_of_forall_eventually fun a ha ↦
      (Complex.continuous_re.comp hF).continuousAt.eventually_const_lt <| by
        simpa [hfF] using hpos a ha
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hev
  have hslit {z a} (hz : z ∈ closedBall (x₀ : ℂ) r) (ha : a ∈ s) : F z a ∈ Complex.slitPlane :=
    .inl (hball hz a ha)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (x₀ : ℂ) r).prod hs).exists_bound_of_continuousOn
    (f := fun p ↦ Complex.log (F p.1 p.2)) (hF.continuousOn.clog fun p hp ↦ hslit hp.1 hp.2)
  have hG : AnalyticOnNhd ℂ (fun z ↦ ∫ a, Complex.log (F z a) ∂μ) (ball (x₀ : ℂ) r) := by
    refine TauCeti.analyticOnNhd_integral_of_dominated isOpen_ball
      (fun z _ ↦ (Complex.measurable_log.comp
        (hF.comp (.prodMk_right z)).measurable).aestronglyMeasurable)
      (fun z hz ↦ ⟨ball (x₀ : ℂ) r, isOpen_ball.mem_nhds hz, fun _ ↦ C, integrable_const C, ?_⟩)
      ?_
    · filter_upwards [hμ] with a ha w hw
      exact hC (w, a) ⟨ball_subset_closedBall hw, ha⟩
    · filter_upwards [hμ] with a ha
      exact DifferentiableOn.clog (hd a).differentiableOn fun w hw ↦
        hslit (ball_subset_closedBall hw) ha
  refine (hG x₀ (mem_ball_self hr)).re_ofReal.congr ?_
  filter_upwards [Metric.ball_mem_nhds x₀ hr] with x hx
  have hx' : (x : ℂ) ∈ closedBall (x₀ : ℂ) r := by
    rw [mem_closedBall, Complex.isometry_ofReal.dist_eq]
    exact (mem_ball.1 hx).le
  have h : ∫ a, Complex.log (F x a) ∂μ = ((∫ a, Real.log (f x a) ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hμ] with a ha
    have h0 : 0 < f x a := by simpa [hfF] using hball hx' a ha
    rw [hfF, Complex.ofReal_log h0.le]
  rw [h, Complex.ofReal_re]

end MeasureTheory
