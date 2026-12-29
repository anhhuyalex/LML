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

end Complex
