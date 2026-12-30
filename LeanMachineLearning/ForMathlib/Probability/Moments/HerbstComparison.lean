/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Moments.Basic
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.Probability.Concentration.EntropyMethod.Herbst
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.Convex
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Herbst's argument with a general comparison function

Let `K` be the cumulant generating function of `X`. Then
`Ent (exp (s X)) = (s K' s - K s) E exp (s X)`, so a bound for the entropy is a differential
inequality for `K`. If the entropy is at most `(s ψ' s - ψ s) E exp (s X)`, then
`K t ≤ t E X + ψ t`. For `ψ s = v s² / 2` this is Herbst's argument for sub-Gaussian variables,
`TauCeti.cgf_le_of_entropy_le`. For `ψ s = v (exp (b s) - b s - 1)` it gives the bounds of Bennett's
inequality.

## Main results

* `ProbabilityTheory.cgf_le_of_entropy_le_mul_deriv_sub`: the general comparison.
* `ProbabilityTheory.cgf_le_of_entropy_le_mul_exp_sub`: the case of Bennett's inequality.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Proposition 6.1 and the proof of Theorem 6.9.
-/

public section

open MeasureTheory Real Set Filter
open scoped Topology

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
  {t : ℝ}

/-- **Herbst's argument with a comparison function `ψ`.** If `ψ s / s → 0` for `s → 0` and
`Ent (exp (s X)) ≤ (s ψ' s - ψ s) E exp (s X)` for `0 < s < t`, then
`log E exp (t X) ≤ t E X + ψ t`. -/
theorem cgf_le_of_entropy_le_mul_deriv_sub (hX : Integrable X μ) (ht : 0 < t)
    (hint : Integrable (fun ω ↦ exp (t * X ω)) μ) {ψ ψ' : ℝ → ℝ}
    (hψ : ∀ s ∈ Ioo 0 t, HasDerivAt ψ (ψ' s) s) (hψ0 : Tendsto (fun s ↦ ψ s / s) (𝓝[>] 0) (𝓝 0))
    (hψt : ContinuousWithinAt ψ (Iio t) t)
    (hent : ∀ s ∈ Ioo 0 t,
      μ.entropy (fun ω ↦ exp (s * X ω)) ≤ (s * ψ' s - ψ s) * mgf X μ s) :
    cgf X μ t ≤ t * ∫ ω, X ω ∂μ + ψ t := by
  set m := ∫ ω, X ω ∂μ
  have hi (s : ℝ) (hs : s ∈ Ioo 0 t) : s ∈ interior (integrableExpSet X μ) :=
    Integrable.Ioo_subset_interior_integrableExpSet (a := 0) (by simp) hint hs
  have hd (s : ℝ) (hs : s ∈ Ioo 0 t) :
      HasDerivAt (fun r ↦ cgf X μ r - r * m - ψ r) (deriv (cgf X μ) s - 1 * m - ψ' s) s :=
    ((analyticAt_cgf (hi s hs)).differentiableAt.hasDerivAt.fun_sub
      ((hasDerivAt_id' s).mul_const m)).fun_sub (hψ s hs)
  have hlim : Tendsto (fun s ↦ (cgf X μ s - s * m - ψ s) / s) (𝓝[>] 0) (𝓝 0) := by
    have h := ((TauCeti.tendsto_cgf_div_nhdsGT_zero hX ht hint).sub_const m).sub hψ0
    rw [sub_self, sub_self] at h
    refine (tendsto_congr' ?_).1 h
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [sub_div, sub_div, mul_div_cancel_left₀ _ hs.ne']
  have key := TauCeti.le_mul_integral_of_differential_ineq (a := 0) (b := t) (f := fun s ↦ s)
    (G := fun s ↦ cgf X μ s - s * m - ψ s) (g := fun _ ↦ 0) differentiableOn_id
    (fun s hs ↦ hs.1) (fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt)
    continuousOn_const hlim (fun s hs ↦ ?_)
  · -- Continuity from the left holds also at the boundary of the domain of the moments.
    have hm := (TauCeti.continuousOn_mgf_Icc (a := 0) (by simp) hint t ⟨ht.le, le_rfl⟩)
      |>.mono_of_mem_nhdsWithin (mem_of_superset (Ioo_mem_nhdsLT ht) Ioo_subset_Icc_self)
    have hc : Tendsto (cgf X μ) (𝓝[<] t) (𝓝 (cgf X μ t)) := hm.tendsto.log (mgf_pos hint).ne'
    refine le_of_tendsto_of_tendsto hc
      (((continuous_mul_const m).continuousWithinAt (x := t)).add hψt) ?_
    filter_upwards [Ioo_mem_nhdsLT ht] with s hs
    have h := key s hs
    simp only [intervalIntegral.integral_zero, mul_zero] at h
    simp only [Pi.add_apply]
    linarith
  · have hM := mgf_pos (integrable_exp_mul_of_nonneg_of_le hint hs.1.le hs.2.le)
    have h := hent s hs
    rw [← div_le_iff₀ hM, TauCeti.entropy_exp_mul_div_mgf_eq (hi s hs)] at h
    rw [(hd s hs).deriv, deriv_id'']
    linarith

/-- The inequality `exp s - s - 1 ≤ s (exp s - 1) - (exp s - s - 1)` for `s ≥ 0`. -/
private theorem exp_sub_sub_one_le_mul_exp_sub {s : ℝ} (hs : 0 ≤ s) :
    exp s - s - 1 ≤ s * (exp s - 1) - (exp s - s - 1) := by
  have hd (x : ℝ) : HasDerivAt (fun x ↦ (x - 2) * exp x + x) (1 * exp x + (x - 2) * exp x + 1) x :=
    (((hasDerivAt_id' x).sub_const 2).fun_mul (hasDerivAt_exp x)).fun_add (hasDerivAt_id' x)
  have h := monotone_of_deriv_nonneg (fun x ↦ (hd x).differentiableAt) (fun x ↦ ?_) hs
  · simp only [zero_sub, exp_zero] at h
    linarith
  · rw [(hd x).deriv]
    have h := mul_le_mul_of_nonneg_right (one_sub_le_exp_neg x) (exp_pos x).le
    rw [← exp_add, neg_add_cancel, exp_zero] at h
    linarith

/-- **Herbst's argument for Bennett's inequality.** If
`Ent (exp (s X)) ≤ v (exp (b s) - b s - 1) E exp (s X)` for `0 < s < t`, then
`log E exp (t X) ≤ t E X + v (exp (b t) - b t - 1)`. -/
theorem cgf_le_of_entropy_le_mul_exp_sub (hX : Integrable X μ) (ht : 0 ≤ t)
    (hint : Integrable (fun ω ↦ exp (t * X ω)) μ) {v b : ℝ} (hv : 0 ≤ v) (hb : 0 ≤ b)
    (hent : ∀ s ∈ Ioo 0 t,
      μ.entropy (fun ω ↦ exp (s * X ω)) ≤ v * (exp (b * s) - b * s - 1) * mgf X μ s) :
    cgf X μ t ≤ t * ∫ ω, X ω ∂μ + v * (exp (b * t) - b * t - 1) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have hd (s : ℝ) : HasDerivAt (fun s ↦ v * (exp (b * s) - b * s - 1))
      (v * (exp (b * s) * b - b)) s :=
    (((hasDerivAt_const_mul b).exp.fun_sub (hasDerivAt_const_mul b)).sub_const 1).const_mul v
  refine cgf_le_of_entropy_le_mul_deriv_sub (ψ' := fun s ↦ v * (exp (b * s) * b - b)) hX ht hint
    (fun s _ ↦ hd s) ?_ (hd t).continuousAt.continuousWithinAt fun s hs ↦ (hent s hs).trans ?_
  · have h := (hd 0).tendsto_slope_zero_right
    simpa [div_eq_inv_mul] using h
  · refine mul_le_mul_of_nonneg_right ?_ mgf_nonneg
    linarith [mul_le_mul_of_nonneg_left
      (exp_sub_sub_one_le_mul_exp_sub (mul_nonneg hb hs.1.le)) hv]

end ProbabilityTheory
