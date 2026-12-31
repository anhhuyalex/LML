/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Analytic logarithms of functions of several complex variables

A continuous branch of `log ∘ g` of an analytic function `g` is analytic, on any complex normed
space. With Mathlib's continuous branches this gives an analytic logarithm of a zero free analytic
function on a simply connected open set. For one variable these are
`TauCeti.differentiableAt_of_continuousOn_exp_comp` and
`TauCeti.exists_differentiableOn_eqOn_exp_comp`.

## Main results

* `Complex.analyticAt_of_exp_comp_eventuallyEq`
* `Complex.exists_analyticOnNhd_eqOn_exp_comp`
* `Complex.exists_analyticOnNhd_log_of_eq_one`: the branch vanishing at a point where `g = 1`.
-/

public section

open Filter Set
open scoped Topology

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A function which is continuous at `x₀` and is a logarithm of an analytic function near `x₀` is
analytic at `x₀`. -/
theorem analyticAt_of_exp_comp_eventuallyEq {L g : E → ℂ} {x₀ : E} (hL : ContinuousAt L x₀)
    (hg : AnalyticAt ℂ g x₀) (hexp : exp ∘ L =ᶠ[𝓝 x₀] g) : AnalyticAt ℂ L x₀ := by
  have hx₀ : exp (L x₀) = g x₀ := hexp.eq_of_nhds
  have h1 : AnalyticAt ℂ (fun x ↦ L x₀ + log (g x / g x₀)) x₀ := by
    refine analyticAt_const.add (AnalyticAt.clog (hg.div analyticAt_const ?_) ?_)
    · exact hx₀ ▸ exp_ne_zero _
    · rw [← hx₀, div_self (exp_ne_zero _)]
      exact one_mem_slitPlane
  refine h1.congr ?_
  have him : ∀ᶠ x in 𝓝 x₀, |(L x - L x₀).im| < Real.pi := by
    have : ContinuousAt (fun x ↦ |(L x - L x₀).im|) x₀ :=
      (continuous_im.continuousAt.comp (hL.sub continuousAt_const)).abs
    exact this.eventually_lt_const (by simpa using Real.pi_pos)
  filter_upwards [hexp, him] with x hx hxim
  replace hx : exp (L x) = g x := hx
  have h := abs_lt.1 hxim
  rw [← hx, ← hx₀, ← exp_sub, log_exp h.1 h.2.le, add_sub_cancel]

/-- **An analytic logarithm.** A zero free analytic function on a simply connected open set of a
complex normed space has an analytic logarithm there. -/
theorem exists_analyticOnNhd_eqOn_exp_comp {U : Set E} (hUc : IsSimplyConnected U)
    (hUo : IsOpen U) {g : E → ℂ} (hg : AnalyticOnNhd ℂ g U) (hg0 : ∀ x ∈ U, g x ≠ 0) :
    ∃ L : E → ℂ, AnalyticOnNhd ℂ L U ∧ EqOn (exp ∘ L) g U := by
  obtain ⟨L, hLc, hL⟩ := exists_continuousOn_eqOn_exp_comp hUc hUo hg.continuousOn
    fun ⟨x, hx, h⟩ ↦ hg0 x hx h
  exact ⟨L, fun x hx ↦ analyticAt_of_exp_comp_eventuallyEq (hLc.continuousAt (hUo.mem_nhds hx))
    (hg x hx) (hL.eventuallyEq_of_mem (hUo.mem_nhds hx)), hL⟩

/-- **The analytic logarithm normalised at a point** where the function is `1`. Its real part is
the logarithm of the norm. -/
theorem exists_analyticOnNhd_log_of_eq_one {U : Set E} (hUc : IsSimplyConnected U)
    (hUo : IsOpen U) {g : E → ℂ} (hg : AnalyticOnNhd ℂ g U) (hg0 : ∀ x ∈ U, g x ≠ 0) {x₀ : E}
    (hx₀ : x₀ ∈ U) (h1 : g x₀ = 1) :
    ∃ L : E → ℂ, AnalyticOnNhd ℂ L U ∧ L x₀ = 0 ∧
      ∀ x ∈ U, exp (L x) = g x ∧ (L x).re = Real.log ‖g x‖ := by
  obtain ⟨L, hLa, hL⟩ := exists_analyticOnNhd_eqOn_exp_comp hUc hUo hg hg0
  refine ⟨fun x ↦ L x - L x₀, fun x hx ↦ (hLa x hx).sub analyticAt_const, sub_self _,
    fun x hx ↦ ?_⟩
  have hexp : exp (L x - L x₀) = g x := by
    rw [exp_sub, show exp (L x) = g x from hL hx, show exp (L x₀) = g x₀ from hL hx₀, h1, div_one]
  exact ⟨hexp, by rw [← hexp, norm_exp, Real.log_exp]⟩

/-- A continuous logarithm of a positive function on a preconnected set which is real at one point
is real everywhere. -/
theorem im_eq_zero_of_exp_eq_ofReal {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) {f : X → ℂ} (hf : ContinuousOn f s)
    (h : ∀ x ∈ s, ∃ r : ℝ, 0 < r ∧ exp (f x) = r) {a : X} (ha : a ∈ s) (h0 : (f a).im = 0)
    {x : X} (hx : x ∈ s) : (f x).im = 0 := by
  have hcos (y : X) (hy : y ∈ s) : 0 < Real.cos (f y).im ∧ Real.sin (f y).im = 0 := by
    obtain ⟨r, hr, hfy⟩ := h y hy
    have hre := congrArg re hfy
    have him := congrArg im hfy
    rw [exp_re, ofReal_re] at hre
    rw [exp_im, ofReal_im] at him
    exact ⟨pos_of_mul_pos_right (hr.trans_eq hre.symm) (Real.exp_pos _).le,
      (mul_eq_zero.1 him).resolve_left (Real.exp_pos _).ne'⟩
  have hcont : ContinuousOn (fun y ↦ (f y).im) s := continuous_im.comp_continuousOn hf
  have hπ := Real.pi_pos
  have hlt : |(f x).im| < Real.pi := by
    by_contra! hle
    obtain ⟨y, hy, hfy⟩ : ∃ y ∈ s, |(f y).im| = Real.pi := by
      rcases le_total 0 (f x).im with hx0 | hx0
      · rw [abs_of_nonneg hx0] at hle
        obtain ⟨y, hy, hfy⟩ := hs.intermediate_value ha hx hcont ⟨h0.trans_le hπ.le, hle⟩
        exact ⟨y, hy, by simp only at hfy; rw [hfy, abs_of_pos Real.pi_pos]⟩
      · rw [abs_of_nonpos hx0] at hle
        obtain ⟨y, hy, hfy⟩ := hs.intermediate_value hx ha hcont
          (show -Real.pi ∈ Set.Icc (f x).im (f a).im from ⟨by linarith, by rw [h0]; linarith⟩)
        exact ⟨y, hy, by simp only at hfy; rw [hfy, abs_neg, abs_of_pos Real.pi_pos]⟩
    have := (hcos y hy).1
    rw [← Real.cos_abs, hfy, Real.cos_pi] at this
    linarith
  exact (Real.sin_eq_zero_iff_of_lt_of_lt (abs_lt.1 hlt).1 (abs_lt.1 hlt).2).1 (hcos x hx).2

end Complex
