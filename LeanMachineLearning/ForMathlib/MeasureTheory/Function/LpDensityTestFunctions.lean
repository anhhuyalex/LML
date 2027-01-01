/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpProbabilityDensity
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.WithDensityOfReal
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# Bounded continuous test functions on the probability densities

For a probability measure `η` on a metric space, the functionals `X ↦ ∫ f X dη` with `f` a
continuous function bounded by `1` are `1`-Lipschitz on `L¹(η)`
(`abs_integral_mul_sub_le`), bounded by `1` on probability densities, and separate the points of
the set of probability densities (`exists_integral_mul_ne_of_ne`): two densities with the same
integral against every bounded continuous function define the same measure. These are the facts
about the space `𝒟` of Talagrand's (6.132) used in the proof of Theorem 6.7.13 (Section 6.7).
-/

@[expose] public section

open MeasureTheory
open scoped BoundedContinuousFunction ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {η : Measure α}

/-- **The test functionals are `1`-Lipschitz on `L¹(η)`.** -/
theorem abs_integral_mul_sub_le {f : α → ℝ} (hf : AEStronglyMeasurable f η) (hb : ∀ x, |f x| ≤ 1)
    (X Y : Lp ℝ 1 η) : |∫ x, f x * X x ∂η - ∫ x, f x * Y x ∂η| ≤ ‖X - Y‖ := by
  have hfb : ∀ x, ‖f x‖ ≤ 1 := fun x => by simpa using hb x
  have hXi : Integrable (fun x => f x * X x) η :=
    (L1.integrable_coeFn X).bdd_mul hf (Filter.Eventually.of_forall hfb)
  have hYi : Integrable (fun x => f x * Y x) η :=
    (L1.integrable_coeFn Y).bdd_mul hf (Filter.Eventually.of_forall hfb)
  rw [← integral_sub hXi hYi, L1.norm_eq_integral_norm]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ => abs_nonneg _) (L1.integrable_coeFn (X - Y)).norm ?_)
  filter_upwards [Lp.coeFn_sub X Y] with x hx
  rw [hx, Pi.sub_apply, ← mul_sub, abs_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (hb x)

/-- The test functionals are bounded by `1` on the probability densities. -/
theorem abs_integral_mul_le_one {f : α → ℝ} (hb : ∀ x, |f x| ≤ 1) {X : Lp ℝ 1 η}
    (hX : 0 ≤ᵐ[η] X) (hX1 : ∫ x, X x ∂η = 1) : |∫ x, f x * X x ∂η| ≤ 1 := by
  refine (abs_integral_le_integral_abs).trans ?_
  rw [← hX1]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    (L1.integrable_coeFn X) ?_
  filter_upwards [hX] with x hx
  rw [abs_mul, abs_of_nonneg (by simpa using hx : 0 ≤ X x)]
  exact mul_le_of_le_one_left (by simpa using hx) (hb x)

/-- Products of the test functionals are continuous on `L¹(η)`. -/
theorem continuous_prod_integral_mul {R : Type*} [Fintype R] {f : R → α → ℝ}
    (hf : ∀ s, AEStronglyMeasurable (f s) η) (hb : ∀ s x, |f s x| ≤ 1) :
    Continuous fun X : Lp ℝ 1 η => ∏ s, ∫ x, f s x * X x ∂η :=
  continuous_finsetProd _ fun s _ => (LipschitzWith.of_dist_le_mul (K := 1) fun X Y => by
    simpa [Real.dist_eq, dist_eq_norm] using abs_integral_mul_sub_le (hf s) (hb s) X Y).continuous

/-- Products of the test functionals are bounded by `1` on the probability densities. -/
theorem abs_prod_integral_mul_le_one {R : Type*} [Fintype R] {f : R → α → ℝ}
    (hb : ∀ s x, |f s x| ≤ 1) {X : Lp ℝ 1 η} (hX : 0 ≤ᵐ[η] X) (hX1 : ∫ x, X x ∂η = 1) :
    |∏ s, ∫ x, f s x * X x ∂η| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun s _ => abs_nonneg _) fun s _ =>
    abs_integral_mul_le_one (hb s) hX hX1

/-- **A class in `L¹` is determined by the measure it defines.** Two almost everywhere non
negative classes `X, Y` with `η.withDensity (ofReal X) = η.withDensity (ofReal Y)` are equal. -/
theorem eq_of_withDensity_ofReal_eq {X Y : Lp ℝ 1 η} (hX : 0 ≤ᵐ[η] X) (hY : 0 ≤ᵐ[η] Y)
    (h : η.withDensity (fun x => ENNReal.ofReal (X x)) =
      η.withDensity (fun x => ENNReal.ofReal (Y x))) : X = Y :=
  Lp.ext ((L1.integrable_coeFn X).ae_eq_of_withDensity_ofReal_eq
    (Lp.aestronglyMeasurable Y).aemeasurable hX hY h)

/-- **Bounded measurable functions separate the integrable functions.** If two integrable functions
are not almost everywhere equal, then some measurable function with values in `[-1, 1]` has
different integrals against them: the sign of their difference. -/
theorem exists_integral_mul_ne_of_not_ae_eq {g₁ g₂ : α → ℝ} (h₁ : Integrable g₁ η)
    (h₂ : Integrable g₂ η) (hne : ¬ g₁ =ᵐ[η] g₂) :
    ∃ h : α → ℝ, Measurable h ∧ (∀ x, |h x| ≤ 1) ∧ ∫ x, h x * g₁ x ∂η ≠ ∫ x, h x * g₂ x ∂η := by
  have hd := h₁.sub h₂
  obtain ⟨d, hdm, hde⟩ := hd.aestronglyMeasurable
  set h : α → ℝ := {x | 0 ≤ d x}.indicator (fun _ => 1) - {x | d x < 0}.indicator fun _ => 1 with hh
  have hhm : Measurable h :=
    (measurable_const.indicator (measurableSet_le measurable_const hdm.measurable)).sub
      (measurable_const.indicator (measurableSet_lt hdm.measurable measurable_const))
  have hhd (x : α) : h x * d x = |d x| ∧ |h x| ≤ 1 := by
    rcases le_or_gt 0 (d x) with hx | hx
    · simp [hh, hx, not_lt.2 hx, abs_of_nonneg hx]
    · simp [hh, hx, not_le.2 hx, abs_of_neg hx]
  have hi {g : α → ℝ} (hg : Integrable g η) : Integrable (fun x => h x * g x) η :=
    hg.bdd_mul (c := 1) hhm.aestronglyMeasurable (.of_forall fun x => (hhd x).2)
  refine ⟨h, hhm, fun x => (hhd x).2, fun he => hne ?_⟩
  have h1 : ∫ x, |(g₁ - g₂) x| ∂η = 0 := by
    rw [← sub_eq_zero.2 he, ← integral_sub (hi h₁) (hi h₂)]
    refine integral_congr_ae (hde.mono fun x hx => ?_)
    beta_reduce
    rw [← mul_sub, ← Pi.sub_apply, hx, (hhd x).1]
  have h2 := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hd.abs).1 h1
  exact h2.mono fun x hx => sub_eq_zero.1 (abs_eq_zero.1 hx)

/-- **The test functionals separate the probability densities.** Two probability densities with
the same integral against every continuous function bounded by `1` are equal. -/
theorem exists_integral_mul_ne_of_ne [TopologicalSpace α] [BorelSpace α] [HasOuterApproxClosed α]
    {X Y : Lp ℝ 1 η} (hX : 0 ≤ᵐ[η] X) (hY : 0 ≤ᵐ[η] Y)
    (hXY : X ≠ Y) : ∃ f : α →ᵇ ℝ, ‖f‖ ≤ 1 ∧ ∫ x, f x * X x ∂η ≠ ∫ x, f x * Y x ∂η := by
  by_contra hcon
  push Not at hcon
  have hfin : ∀ Z : Lp ℝ 1 η, ∫⁻ x, ENNReal.ofReal (Z x) ∂η ≠ ∞ := fun Z =>
    ne_of_lt (lt_of_le_of_lt (lintegral_ofReal_le_lintegral_eNorm _)
      (L1.integrable_coeFn Z).2)
  have hdens : ∀ {Z : Lp ℝ 1 η}, 0 ≤ᵐ[η] Z → ∀ φ : α →ᵇ ℝ,
      ∫ x, φ x ∂η.withDensity (fun x => ENNReal.ofReal (Z x)) = ∫ x, φ x * Z x ∂η := by
    intro Z hZ φ
    rw [integral_withDensity_eq_integral_toReal_smul₀
      (Lp.aestronglyMeasurable Z).aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [hZ] with x hx
    rw [ENNReal.toReal_ofReal (by simpa using hx), smul_eq_mul, mul_comm]
  have hfinm : ∀ {Z : Lp ℝ 1 η}, IsFiniteMeasure (η.withDensity fun x => ENNReal.ofReal (Z x)) :=
    fun {Z} => ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
                   exact lt_top_iff_ne_top.2 (hfin Z)⟩
  have hext : η.withDensity (fun x => ENNReal.ofReal (X x)) =
      η.withDensity (fun x => ENNReal.ofReal (Y x)) := by
    refine @ext_of_forall_integral_eq_of_IsFiniteMeasure _ _ _ _ _ _ _ hfinm hfinm fun φ => ?_
    set c : ℝ := ‖φ‖ + 1 with hc
    have hcpos : 0 < c := by positivity
    have h1 := hcon (c⁻¹ • φ) (by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hcpos]
      rw [inv_mul_le_iff₀ hcpos, mul_one]; linarith [norm_nonneg φ])
    rw [hdens hX, hdens hY]
    have h2 : ∀ Z : Lp ℝ 1 η, ∫ x, φ x * Z x ∂η = c * ∫ x, (c⁻¹ • φ) x * Z x ∂η := fun Z => by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      field_simp
    rw [h2 X, h2 Y, h1]
  exact hXY (eq_of_withDensity_ofReal_eq hX hY hext)

end MeasureTheory
