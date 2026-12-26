/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.Primitive
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.BoundedVariation
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Stein's identity for locally Lipschitz functions

`E [g f (g)] = v E [f' (g)]` for `g ~ N (0, v)` and a locally Lipschitz `f`, with `f'` the
almost everywhere derivative. Unlike the version for everywhere differentiable functions, this
applies to the rectified linear unit and other piecewise smooth functions.

## Main results

* `MeasureTheory.integral_deriv_eq_zero_of_locallyLipschitz`: the derivative of an integrable
  locally Lipschitz function on the line, if integrable, has integral zero.
* `LocallyLipschitz.intervalIntegral_deriv`: the fundamental theorem of calculus.
* `LocallyLipschitz.integral_id_mul_gaussianReal`.

## References

* C. Stein, *Estimation of the mean of a multivariate normal distribution*, Annals of
  Statistics 9 (1981), Lemma 1.
-/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

/-- A locally Lipschitz function on the line is differentiable almost everywhere. -/
theorem LocallyLipschitz.ae_differentiableAt_real {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {F : ℝ → V} (hF : LocallyLipschitz F) :
    ∀ᵐ x, DifferentiableAt ℝ F x := by
  refine LocallyBoundedVariationOn.ae_differentiableAt fun a b _ _ => ?_
  obtain ⟨K, hK⟩ := hF.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc (a := a) (b := b))
  rw [univ_inter]
  rcases le_or_gt a b with h | h
  · simpa only [inter_self] using
      hK.locallyBoundedVariationOn a b (left_mem_Icc.2 h) (right_mem_Icc.2 h)
  · rw [Icc_eq_empty h.not_ge]
    simp [BoundedVariationOn]

/-- **The fundamental theorem of calculus** for a locally Lipschitz function. -/
theorem LocallyLipschitz.intervalIntegral_deriv {F : ℝ → ℝ} (hF : LocallyLipschitz F) (a b : ℝ) :
    ∫ x in a..b, deriv F x = F b - F a := by
  obtain ⟨K, hK⟩ := hF.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc (a := a) (b := b))
  exact hK.absolutelyContinuousOnInterval.integral_deriv_eq_sub

private lemma locallyIntegrable_deriv_of_locallyLipschitz {F : ℝ → ℝ} (hF : LocallyLipschitz F) :
    LocallyIntegrable (deriv F) := by
  refine locallyIntegrable_iff.2 fun s hs => ?_
  obtain ⟨a, b, hab⟩ : ∃ a b : ℝ, s ⊆ uIcc a b := by
    obtain ⟨r, hr⟩ := hs.isBounded.subset_closedBall 0
    refine ⟨-r, r, hr.trans ?_⟩
    rw [Real.closedBall_eq_Icc, zero_sub, zero_add]
    exact Icc_subset_uIcc
  obtain ⟨K, hK⟩ := hF.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc (a := a) (b := b))
  exact ((intervalIntegrable_iff' (by finiteness)).1
    hK.absolutelyContinuousOnInterval.intervalIntegrable_deriv).mono_set hab

/-- The derivative of an integrable locally Lipschitz function with integrable derivative
integrates to zero: the function has limits at `± ∞`, which integrability forces to vanish. -/
theorem MeasureTheory.integral_deriv_eq_zero_of_locallyLipschitz {F : ℝ → ℝ}
    (hF : LocallyLipschitz F) (hi : Integrable F) (hd : Integrable (deriv F)) :
    ∫ x, deriv F x = 0 := by
  have h (x : ℝ) : F x = F 0 + ∫ t in 0..x, deriv F t := by
    rw [hF.intervalIntegral_deriv, add_sub_cancel]
  exact integral_eq_zero_of_integrable_primitive hi hd h

open ProbabilityTheory in
/-- **Stein's identity for locally Lipschitz functions.** -/
theorem LocallyLipschitz.integral_id_mul_gaussianReal {f : ℝ → ℝ} (hf : LocallyLipschitz f)
    {v : ℝ≥0} (hxf : Integrable (fun x => x * f x) (gaussianReal 0 v))
    (hdf : Integrable (deriv f) (gaussianReal 0 v)) :
    ∫ x, x * f x ∂gaussianReal 0 v = v * ∫ x, deriv f x ∂gaussianReal 0 v := by
  exact integral_id_mul_gaussianReal_of_primitive
    (locallyIntegrable_deriv_of_locallyLipschitz hf)
    (fun x => by rw [hf.intervalIntegral_deriv, add_sub_cancel]) hxf
    (integrable_of_integrable_id_mul hf.continuous hxf) hdf
