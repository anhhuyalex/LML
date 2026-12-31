/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.JensenLog
import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcave.Concentration
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Second moments of a tilted Gaussian weight with a nonpositive potential

Let `G` be the probability measure on a Lebesgue measurable set `C` of a Euclidean space of
dimension `N` with density proportional to `exp (U σ - κ ‖σ‖² + ⟪h, σ⟫)`, where `U ≤ 0` on `C`. If
the normalizing constant is at least `exp (-a N)` and `‖h‖² ≤ a² N`, then `∫ ‖σ‖² dG` is at most of
order `N`, and `∫ ‖σ - z‖² dG` is at least of order `N` for every point `z`. Both bounds follow from
Jensen's inequality for the logarithm, and `U` need not be concave.

## Main declarations

* `MeasureTheory.integral_tilted_le_add_log`: the consequence of Jensen's inequality.
* `MeasureTheory.integral_norm_sq_tilted_restrict_le`: the upper bound for `∫ ‖σ‖² dG`.
* `MeasureTheory.le_integral_norm_sub_sq_tilted_restrict`: the lower bound for `∫ ‖σ - z‖² dG`.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Section 8.2, Equations (8.28) and
  (8.30). The book bounds the mass of balls instead of using Jensen's inequality.
-/

@[expose] public section

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {C : Set E} {V F U : E → ℝ}

/-- If `V + F ≤ A - q ‖σ - z‖²` on `C` and `G` has a density proportional to `exp V` on `C`, then
`∫ exp F dG ≤ exp A (π / q) ^ (N / 2) / ∫_C exp V`. -/
theorem integrable_exp_and_integral_exp_tilted_restrict_le (hCm : NullMeasurableSet C)
    (hZ : 0 < ∫ x in C, Real.exp (V x)) {A q : ℝ} (hq : 0 < q) (z : E)
    (hF : Integrable F ((volume.restrict C).tilted V))
    (hVF : ∀ x ∈ C, V x + F x ≤ A - q * ‖x - z‖ ^ 2) :
    Integrable (fun x => Real.exp (F x)) ((volume.restrict C).tilted V) ∧
      ∫ x, Real.exp (F x) ∂(volume.restrict C).tilted V ≤
        Real.exp A * (Real.pi / q) ^ (Module.finrank ℝ E / 2 : ℝ) / ∫ x in C, Real.exp (V x) := by
  have hV : IntegrableOn (fun x => Real.exp (V x)) C := by
    by_contra h
    rw [integral_undef h] at hZ
    exact lt_irrefl _ hZ
  have hg0 : Integrable fun x : E => Real.exp (-q * ‖x‖ ^ 2) := by
    refine .of_integral_ne_zero ?_
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hq]
    exact (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hg : Integrable fun x : E => Real.exp A * Real.exp (-q * ‖x - z‖ ^ 2) :=
    (hg0.comp_sub_right z).const_mul _
  have hgi : ∫ x : E, Real.exp A * Real.exp (-q * ‖x - z‖ ^ 2) =
      Real.exp A * (Real.pi / q) ^ (Module.finrank ℝ E / 2 : ℝ) := by
    rw [integral_const_mul, integral_sub_right_eq_self fun x : E => Real.exp (-q * ‖x‖ ^ 2),
      GaussianFourier.integral_rexp_neg_mul_sq_norm hq]
  have hle : ∀ x ∈ C, Real.exp (V x) * Real.exp (F x) ≤
      Real.exp A * Real.exp (-q * ‖x - z‖ ^ 2) := fun x hx => by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 ((hVF x hx).trans_eq (by ring))
  have hFm : AEStronglyMeasurable F (volume.restrict C) :=
    hF.1.mono_ac (absolutelyContinuous_tilted hV)
  have hVFi : IntegrableOn (fun x => Real.exp (V x) * Real.exp (F x)) C :=
    hg.integrableOn.mono' (hV.1.mul (Real.continuous_exp.comp_aestronglyMeasurable hFm))
      ((ae_restrict_mem₀ hCm).mono fun x hx => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact hle x hx)
  refine ⟨(integrable_tilted_iff hV _).2 hVFi, ?_⟩
  rw [integral_tilted]
  simp only [smul_eq_mul, div_mul_eq_mul_div]
  rw [integral_div]
  refine div_le_div_of_nonneg_right ?_ hZ.le
  rw [← hgi]
  exact (setIntegral_mono_ae_restrict hVFi hg.integrableOn
    ((ae_restrict_mem₀ hCm).mono hle)).trans
    (setIntegral_le_integral hg (.of_forall fun x => by positivity))

/-- If `V + F ≤ A - q ‖σ - z‖²` on `C` and `G` has a density proportional to `exp V` on `C`, then
`∫ F dG ≤ A + (N / 2) log (π / q) - log ∫_C exp V`. -/
theorem integral_tilted_le_add_log (hCm : NullMeasurableSet C)
    (hZ : 0 < ∫ x in C, Real.exp (V x)) {A q : ℝ} (hq : 0 < q) (z : E)
    (hF : Integrable F ((volume.restrict C).tilted V))
    (hVF : ∀ x ∈ C, V x + F x ≤ A - q * ‖x - z‖ ^ 2) :
    ∫ x, F x ∂(volume.restrict C).tilted V ≤ A + Module.finrank ℝ E / 2 * Real.log (Real.pi / q) -
      Real.log (∫ x in C, Real.exp (V x)) := by
  have hV : IntegrableOn (fun x => Real.exp (V x)) C := by
    by_contra h
    rw [integral_undef h] at hZ
    exact lt_irrefl _ hZ
  have : NeZero ((volume : Measure E).restrict C) := ⟨fun h => by simp [h] at hZ⟩
  have := isProbabilityMeasure_tilted hV
  obtain ⟨hexp, hbound⟩ := integrable_exp_and_integral_exp_tilted_restrict_le hCm hZ hq z hF hVF
  have key := integral_log_le_log_of_integral_le
    (.of_forall fun x => Real.exp_pos (F x)) hexp (by simpa only [Real.log_exp] using hF) hbound
  simp only [Real.log_exp] at key
  have hp : 0 < Real.pi / q := div_pos Real.pi_pos hq
  rwa [Real.log_div (by positivity) hZ.ne', Real.log_mul (Real.exp_pos _).ne' (by positivity),
    Real.log_exp, Real.log_rpow hp] at key

variable {κ a : ℝ} {h : E}

/-- **Upper bound for the second moment.** Let `U ≤ 0` on `C`, `‖h‖² ≤ a² N`, and let the
normalizing constant be at least `exp (-a N)`. Then
`∫ ‖σ‖² dG ≤ (2 / κ) (a + a² / κ + log (4 π / κ) / 2) N`. -/
theorem integral_norm_sq_tilted_restrict_le (hCm : NullMeasurableSet C) (hκ : 0 < κ)
    (hU : ∀ x ∈ C, U x ≤ 0) (hh : ‖h‖ ^ 2 ≤ a ^ 2 * Module.finrank ℝ E)
    (hZ : Real.exp (-(a * Module.finrank ℝ E)) ≤
      ∫ x in C, Real.exp (U x - κ * ‖x‖ ^ 2 + inner ℝ h x))
    (hL : Integrable (fun x => ‖x‖ ^ 2)
      ((volume.restrict C).tilted fun x => U x - κ * ‖x‖ ^ 2 + inner ℝ h x)) :
    ∫ x, ‖x‖ ^ 2 ∂(volume.restrict C).tilted (fun x => U x - κ * ‖x‖ ^ 2 + inner ℝ h x) ≤
      2 / κ * (a + a ^ 2 / κ + Real.log (4 * Real.pi / κ) / 2) * Module.finrank ℝ E := by
  have key := integral_tilted_le_add_log (F := fun x => κ / 2 * ‖x‖ ^ 2) (A := ‖h‖ ^ 2 / κ)
    (q := κ / 4) hCm ((Real.exp_pos _).trans_le hZ) (by positivity) 0 (hL.const_mul _)
    fun x hx => by
      have h1 : inner ℝ h x ≤ ‖h‖ ^ 2 / κ + κ / 4 * ‖x‖ ^ 2 := by
        refine (real_inner_le_norm h x).trans ?_
        have h2 : ‖h‖ ^ 2 / κ + κ / 4 * ‖x‖ ^ 2 - ‖h‖ * ‖x‖ = (‖h‖ - κ / 2 * ‖x‖) ^ 2 / κ := by
          field_simp
          ring
        linarith [div_nonneg (sq_nonneg (‖h‖ - κ / 2 * ‖x‖)) hκ.le]
      rw [sub_zero]
      linarith [hU x hx]
  have h3 := Real.log_le_log (Real.exp_pos _) hZ
  rw [Real.log_exp] at h3
  rw [integral_const_mul, show Real.pi / (κ / 4) = 4 * Real.pi / κ by field_simp] at key
  have h4 : ‖h‖ ^ 2 / κ ≤ a ^ 2 / κ * Module.finrank ℝ E := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hh hκ.le
  refine le_of_mul_le_mul_left (a := κ / 2) ?_ (by positivity)
  have h5 : κ / 2 * (2 / κ * (a + a ^ 2 / κ + Real.log (4 * Real.pi / κ) / 2) *
      Module.finrank ℝ E) =
      (a + a ^ 2 / κ + Real.log (4 * Real.pi / κ) / 2) * Module.finrank ℝ E := by field_simp
  rw [h5]
  linarith

/-- **Lower bound for the spread.** Under the hypotheses of `integral_norm_sq_tilted_restrict_le`,
`N ≤ π exp (2 a + a² / (2 κ) + 2) ∫ ‖σ - z‖² dG` for every point `z`. -/
theorem le_integral_norm_sub_sq_tilted_restrict (hCm : NullMeasurableSet C) (hκ : 0 < κ)
    (hU : ∀ x ∈ C, U x ≤ 0) (hh : ‖h‖ ^ 2 ≤ a ^ 2 * Module.finrank ℝ E)
    (hZ : Real.exp (-(a * Module.finrank ℝ E)) ≤
      ∫ x in C, Real.exp (U x - κ * ‖x‖ ^ 2 + inner ℝ h x)) (z : E)
    (hL : Integrable (fun x => ‖x - z‖ ^ 2)
      ((volume.restrict C).tilted fun x => U x - κ * ‖x‖ ^ 2 + inner ℝ h x)) :
    Module.finrank ℝ E ≤ Real.pi * Real.exp (2 * a + a ^ 2 / (2 * κ) + 2) *
      ∫ x, ‖x - z‖ ^ 2 ∂(volume.restrict C).tilted
        (fun x => U x - κ * ‖x‖ ^ 2 + inner ℝ h x) := by
  set q := Real.pi * Real.exp (2 * a + a ^ 2 / (2 * κ) + 2) with hq
  have hq0 : 0 < q := by positivity
  have key := integral_tilted_le_add_log (F := fun x => -q * ‖x - z‖ ^ 2) (A := ‖h‖ ^ 2 / (4 * κ))
    hCm ((Real.exp_pos _).trans_le hZ) hq0 z (hL.const_mul _) fun x hx => by
      have h1 : inner ℝ h x ≤ ‖h‖ ^ 2 / (4 * κ) + κ * ‖x‖ ^ 2 := by
        refine (real_inner_le_norm h x).trans ?_
        have h2 : ‖h‖ ^ 2 / (4 * κ) + κ * ‖x‖ ^ 2 - ‖h‖ * ‖x‖ =
            (‖h‖ - 2 * κ * ‖x‖) ^ 2 / (4 * κ) := by
          field_simp
          ring
        linarith [div_nonneg (sq_nonneg (‖h‖ - 2 * κ * ‖x‖)) (by positivity : 0 ≤ 4 * κ)]
      linarith [hU x hx]
  have h3 := Real.log_le_log (Real.exp_pos _) hZ
  rw [Real.log_exp] at h3
  have h4 : Real.log (Real.pi / q) = -(2 * a + a ^ 2 / (2 * κ) + 2) := by
    rw [hq, div_mul_cancel_left₀ Real.pi_pos.ne', Real.log_inv, Real.log_exp]
  have h5 : ‖h‖ ^ 2 / (4 * κ) ≤ a ^ 2 / (2 * κ) / 2 * Module.finrank ℝ E := by
    rw [div_div, div_mul_eq_mul_div, show 2 * κ * 2 = 4 * κ by ring]
    exact div_le_div_of_nonneg_right hh (by positivity)
  rw [integral_const_mul, h4] at key
  linarith

end MeasureTheory
