/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.IntegralSqrtSubSq
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.StieltjesInversion
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
public import TauCeti.Probability.Distributions.Semicircle.LocationScale

/-!
# The semicircle law

The density of the semicircle law (Wigner's law) is `x ↦ (2π)⁻¹ √(4 - x²)` on `[-2, 2]` and `0`
outside.  Since `Real.sqrt` of a negative number is `0`, the single formula
`(2π)⁻¹ √(4 - x²)` already vanishes for `|x| ≥ 2`, so no case distinction is needed and no
separate name is introduced for the density.

Krzakala--Zdeborová, Section 3.2.3 ("From Stieltjes to the spectrum").

* `integral_sqrt_four_sub_sq`: the area `2π` of the half disc of radius two (the case `r = 2` of
  `integral_sqrt_sq_sub_sq`).
* `integral_sqrt_four_sub_sq_div_two_pi`: the density integrates to one.
* `isProbabilityMeasure_withDensity_sqrt_four_sub_sq_div_two_pi`: the semicircle law is a
  probability measure.
* `resolventTransform_withDensity_semicircle`: **the Stieltjes transform** of the semicircle law
  at `z = -(p + p⁻¹)` with `‖p‖ < 1` is `p`, that is, the root of `p² + z p + 1 = 0` inside the
  unit disc. This covers the whole upper half plane and the real points outside `[-2, 2]`.
* `resolventTransform_semicircleReal`: the same for Tau Ceti's semicircle law `semicircleReal a v`
  of centre `a` and variance `v`.
* `integral_semicircle_div_add_two`: the edge value `∫ ρ (t) / (t + 2) dt = 1`.
-/

@[expose] public section

open MeasureTheory Set Complex
open scoped NNReal Real
open TauCeti.Probability

namespace ProbabilityTheory

/-- The half disc of radius two has area `2π`: the case `r = 2` of `integral_sqrt_sq_sub_sq`. -/
theorem integral_sqrt_four_sub_sq : ∫ x : ℝ, √(4 - x ^ 2) = 2 * Real.pi := by
  have h := integral_sqrt_sq_sub_sq 2
  norm_num at h
  linarith

/-- The semicircle density `(2π)⁻¹ √(4 - x²)` integrates to one. -/
theorem integral_sqrt_four_sub_sq_div_two_pi : ∫ x : ℝ, √(4 - x ^ 2) / (2 * Real.pi) = 1 := by
  rw [integral_div, integral_sqrt_four_sub_sq]
  field_simp

/-- The semicircle law `(2π)⁻¹ √(4 - x²) dx` is a probability measure. -/
theorem isProbabilityMeasure_withDensity_sqrt_four_sub_sq_div_two_pi :
    IsProbabilityMeasure
      (volume.withDensity fun x : ℝ => ENNReal.ofReal (√(4 - x ^ 2) / (2 * Real.pi))) := by
  have hint : Integrable fun x : ℝ => √(4 - x ^ 2) := by
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using
      integrable_sqrt_sq_sub_sq (r := 2) (by norm_num)
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hint.div_const _)
      (Filter.Eventually.of_forall fun x => by positivity), integral_sqrt_four_sub_sq_div_two_pi]
  simp

/-- **The edge value** `∫ ρ (t) / (t + 2) dt = 1` of the semicircle density `ρ`. -/
theorem integral_semicircle_div_add_two :
    ∫ t : ℝ, √(4 - t ^ 2) / (2 * π) / (t + 2) = 1 := by
  have h : ∫ t : ℝ, √(4 - t ^ 2) • (t + 2)⁻¹ =
      ∫ θ in (0 : ℝ)..π, 2 * (1 - Real.cos θ) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, integral_sqrt_sq_sub_sq_smul]
    refine intervalIntegral.integral_congr_ae ?_
    have hπ : ∀ᵐ θ : ℝ, θ ≠ π := by simp [ae_iff, measure_singleton]
    filter_upwards [hπ] with θ hθπ hθ
    rw [uIoc_of_le Real.pi_pos.le] at hθ
    have hcos : Real.cos θ ≠ -1 := fun h =>
      hθπ (Real.injOn_cos ⟨hθ.1.le, hθ.2⟩ ⟨Real.pi_pos.le, le_rfl⟩ (by rw [h, Real.cos_pi]))
    have h1 : 2 * Real.cos θ + 2 ≠ 0 := fun h => hcos (by linarith)
    rw [smul_eq_mul, mul_pow, Real.sin_sq, mul_inv_eq_iff_eq_mul₀ h1]
    ring
  have h2 : ∫ t : ℝ, √(4 - t ^ 2) / (2 * π) / (t + 2) =
      (2 * π)⁻¹ * ∫ t : ℝ, √(4 - t ^ 2) • (t + 2)⁻¹ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => by
      simp only [smul_eq_mul]
      ring)
  rw [h2, h, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    intervalIntegrable_const (Real.continuous_cos.intervalIntegrable _ _), integral_cos]
  simp
  field_simp

section Resolvent

variable {p z : ℂ}

/-- For `‖p‖ < 1` and `z = -(p + p⁻¹)`, the point `2 cos θ - z` factors on the unit circle. -/
private theorem two_cos_sub_eq (hp : p ^ 2 + z * p + 1 = 0) (θ : ℝ) :
    ((2 * Real.cos θ : ℝ) : ℂ) - z =
      (circleMap 0 1 θ + p) * (circleMap 0 1 θ + p⁻¹) / circleMap 0 1 θ := by
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp
  have he : circleMap 0 1 θ = Complex.exp (θ * I) := by simp [circleMap]
  have he0 : Complex.exp (θ * I) ≠ 0 := Complex.exp_ne_zero _
  have hz : z = -(p + p⁻¹) := by
    field_simp
    linear_combination hp
  have hc : ((2 * Real.cos θ : ℝ) : ℂ) = Complex.exp (θ * I) + (Complex.exp (θ * I))⁻¹ := by
    rw [← Complex.exp_neg, ofReal_mul, ofReal_ofNat, ofReal_cos, Complex.two_cos, neg_mul]
  rw [he, hc, hz]
  field_simp
  ring

private theorem circleMap_add_ne_zero (hp1 : ‖p‖ ≠ 1) (θ : ℝ) : circleMap 0 1 θ + p ≠ 0 :=
  fun h => hp1 (by
    rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_circleMap_zero, abs_one])

private theorem two_cos_sub_ne_zero (hp : p ^ 2 + z * p + 1 = 0) (hp1 : ‖p‖ < 1) (θ : ℝ) :
    ((2 * Real.cos θ : ℝ) : ℂ) - z ≠ 0 := by
  rw [two_cos_sub_eq hp]
  refine div_ne_zero (mul_ne_zero (circleMap_add_ne_zero hp1.ne θ)
    (circleMap_add_ne_zero (fun h => ?_) θ)) (circleMap_ne_center one_ne_zero)
  rw [norm_inv, inv_eq_one] at h
  exact hp1.ne h

/-- A point of `[-2, 2]` is not `-(p + p⁻¹)` with `‖p‖ < 1`. -/
theorem ofReal_sub_ne_zero_of_norm_lt_one (hp : p ^ 2 + z * p + 1 = 0) (hp1 : ‖p‖ < 1) {t : ℝ}
    (ht : |t| ≤ 2) : (t : ℂ) - z ≠ 0 := by
  have h := two_cos_sub_ne_zero hp hp1 (Real.arccos (t / 2))
  have ht' := abs_le.1 ht
  rwa [Real.cos_arccos (by linarith) (by linarith), mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h

/-- `∫₀^{2π} dθ / (2 cos θ - z) = 2 π p / (1 - p²)`, by Cauchy's formula on the unit circle. -/
private theorem integral_inv_two_cos_sub (hp : p ^ 2 + z * p + 1 = 0) (hp1 : ‖p‖ < 1) :
    ∫ θ in (0 : ℝ)..2 * π, (((2 * Real.cos θ : ℝ) : ℂ) - z)⁻¹ = 2 * π * p / (1 - p ^ 2) := by
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp
  have hinv : 1 < ‖p⁻¹‖ := by
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.2 hp0)).2 hp1
  have h1p : 1 - p ^ 2 ≠ 0 := fun h => by
    have : ‖p‖ ^ 2 = 1 := by rw [← norm_pow, ← sub_eq_zero.1 h, norm_one]
    nlinarith [norm_nonneg p]
  have hsub : p⁻¹ - p ≠ 0 := by
    rw [show p⁻¹ - p = (1 - p ^ 2) / p by field_simp]
    exact div_ne_zero h1p hp0
  -- the two Cauchy integrals: one pole inside the circle, one outside
  have hin : ∮ ζ in C(0, 1), (ζ - -p)⁻¹ = 2 * π * I :=
    circleIntegral.integral_sub_inv_of_mem_ball (by simpa using hp1)
  have hne : ∀ ζ ∈ Metric.closedBall (0 : ℂ) 1, ζ - -p⁻¹ ≠ 0 := fun ζ hζ h => by
    rw [sub_neg_eq_add] at h
    rw [eq_neg_of_add_eq_zero_left h, Metric.mem_closedBall, dist_zero_right, norm_neg] at hζ
    exact absurd hζ (not_le.2 hinv)
  have hout : ∮ ζ in C(0, 1), (ζ - -p⁻¹)⁻¹ = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable zero_le_one
      countable_empty ((continuousOn_id.sub continuousOn_const).inv₀ hne)
      (fun ζ hζ => (differentiableAt_id.sub_const _).inv
        (hne ζ (Metric.ball_subset_closedBall hζ.1)))
  have hci : ∀ a : ℂ, ‖a‖ ≠ 1 → CircleIntegrable (fun ζ => (ζ - -a)⁻¹) 0 1 := fun a ha => by
    refine ContinuousOn.circleIntegrable zero_le_one
      ((continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ h => ha ?_)
    simp only [Pi.sub_apply, id_eq, sub_neg_eq_add] at h
    rw [show a = -ζ from eq_neg_of_add_eq_zero_right h, norm_neg]
    simpa using hζ
  have h := circleIntegral.integral_sub (hci p hp1.ne) (hci p⁻¹ hinv.ne')
  rw [hin, hout, sub_zero] at h
  have hpt : ∀ θ : ℝ, deriv (circleMap 0 1) θ •
      ((circleMap 0 1 θ - -p)⁻¹ - (circleMap 0 1 θ - -p⁻¹)⁻¹) =
      I * (p⁻¹ - p) * (((2 * Real.cos θ : ℝ) : ℂ) - z)⁻¹ := fun θ => by
    have h1 := circleMap_add_ne_zero hp1.ne θ
    have h2 := circleMap_add_ne_zero hinv.ne' θ
    rw [two_cos_sub_eq hp, deriv_circleMap, smul_eq_mul, sub_neg_eq_add, sub_neg_eq_add,
      inv_sub_inv h1 h2, inv_div]
    ring
  simp only [circleIntegral, hpt] at h
  rw [intervalIntegral.integral_const_mul] at h
  refine mul_left_cancel₀ (mul_ne_zero I_ne_zero hsub) (h.trans ?_)
  rw [show p⁻¹ - p = (1 - p ^ 2) / p by field_simp]
  field_simp

/-- **The Stieltjes transform of the semicircle law**, as an integral of its density. -/
theorem integral_semicircle_div_sub (hp : p ^ 2 + z * p + 1 = 0) (hp1 : ‖p‖ < 1) :
    ∫ t : ℝ, ((√(4 - t ^ 2) / (2 * π) : ℝ) : ℂ) * ((t : ℂ) - z)⁻¹ = p := by
  set g : ℝ → ℂ := fun θ => ((4 * Real.sin θ ^ 2 : ℝ) : ℂ) * (((2 * Real.cos θ : ℝ) : ℂ) - z)⁻¹
    with hg
  have hcont : Continuous fun θ : ℝ => (((2 * Real.cos θ : ℝ) : ℂ) - z)⁻¹ :=
    ((continuous_ofReal.comp (continuous_const.mul Real.continuous_cos)).sub
      continuous_const).inv₀ (two_cos_sub_ne_zero hp hp1)
  have hgc : Continuous g := (continuous_ofReal.comp
    (continuous_const.mul (Real.continuous_sin.pow 2))).mul hcont
  -- reduce to the full circle
  have hhalf : ∫ θ in π..2 * π, g θ = ∫ θ in (0 : ℝ)..π, g θ := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := π) g (2 * π)
    rw [sub_zero, show 2 * π - π = π by ring] at h
    rw [← h]
    exact intervalIntegral.integral_congr fun θ _ => by
      simp only [hg, Real.sin_two_pi_sub, Real.cos_two_pi_sub, neg_sq]
  have hfull : ∫ θ in (0 : ℝ)..2 * π, g θ = 2 * ∫ θ in (0 : ℝ)..π, g θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hgc.intervalIntegrable 0 π)
      (hgc.intervalIntegrable π (2 * π)), hhalf, two_mul]
  -- polynomial division by `2 cos θ - z`
  have hdiv : ∀ θ : ℝ, g θ = -2 * (Real.cos θ : ℂ) - z +
      (4 - z ^ 2) * (((2 * Real.cos θ : ℝ) : ℂ) - z)⁻¹ := fun θ => by
    have h := two_cos_sub_ne_zero hp hp1 θ
    simp only [hg]
    rw [mul_inv_eq_iff_eq_mul₀ h, add_mul, mul_assoc (4 - z ^ 2), inv_mul_cancel₀ h, mul_one]
    simp only [ofReal_mul, ofReal_pow, ofReal_ofNat, ofReal_sin, ofReal_cos]
    linear_combination 4 * Complex.sin_sq_add_cos_sq (θ : ℂ)
  have hcos : ∫ θ in (0 : ℝ)..2 * π, (Real.cos θ : ℂ) = 0 := by
    rw [intervalIntegral.integral_ofReal, integral_cos, Real.sin_two_pi, Real.sin_zero,
      sub_zero, ofReal_zero]
  have hci : IntervalIntegrable (fun θ : ℝ => -2 * (Real.cos θ : ℂ)) volume 0 (2 * π) :=
    (continuous_const.mul (continuous_ofReal.comp Real.continuous_cos)).intervalIntegrable _ _
  have hmain : ∫ θ in (0 : ℝ)..2 * π, g θ = 4 * π * p := by
    simp only [hdiv]
    rw [intervalIntegral.integral_add (hci.sub intervalIntegrable_const)
        ((hcont.intervalIntegrable _ _).const_mul _),
      intervalIntegral.integral_sub hci intervalIntegrable_const,
      intervalIntegral.integral_const_mul, hcos, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_inv_two_cos_sub hp hp1]
    have hp0 : p ≠ 0 := fun h => by simp [h] at hp
    have h1p : 1 - p ^ 2 ≠ 0 := fun h => by
      have : ‖p‖ ^ 2 = 1 := by rw [← norm_pow, ← sub_eq_zero.1 h, norm_one]
      nlinarith [norm_nonneg p]
    have hz : z = -(p + p⁻¹) := by
      field_simp
      linear_combination hp
    rw [hz, sub_zero, mul_zero, zero_sub, real_smul]
    push_cast
    field_simp
    ring
  have hsub := integral_sqrt_sq_sub_sq_smul 2 fun t : ℝ => ((t : ℂ) - z)⁻¹
  simp only [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsub
  have hg' : ∫ θ in (0 : ℝ)..π, (4 * Real.sin θ ^ 2) • (((2 * Real.cos θ : ℝ) : ℂ) - z)⁻¹ =
      ∫ θ in (0 : ℝ)..π, g θ := by
    simp only [real_smul, hg]
  rw [hg'] at hsub
  have h : ∫ t : ℝ, ((√(4 - t ^ 2) / (2 * π) : ℝ) : ℂ) * ((t : ℂ) - z)⁻¹ =
      ((2 * π : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, √(4 - t ^ 2) • ((t : ℂ) - z)⁻¹ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => by
      simp only [real_smul, ofReal_div]
      ring)
  rw [h, hsub, inv_mul_eq_iff_eq_mul₀ (ofReal_ne_zero.2 (by positivity))]
  push_cast
  linear_combination (1 / 2 : ℂ) * (hmain - hfull)

/-- **The Stieltjes transform of the semicircle law** `S (z) = p`, the root of `p² + z p + 1 = 0`
in the unit disc. -/
theorem resolventTransform_withDensity_semicircle (hp : p ^ 2 + z * p + 1 = 0)
    (hp1 : ‖p‖ < 1) :
    resolventTransform (volume.withDensity fun x : ℝ =>
      ENNReal.ofReal (√(4 - x ^ 2) / (2 * π))) z = p := by
  rw [resolventTransform_def]
  dsimp only
  rw [integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_))
    (integral_semicircle_div_sub hp hp1)
  simp only [ENNReal.toReal_ofReal (show 0 ≤ √(4 - t ^ 2) / (2 * π) by positivity), real_smul,
    resolvent_ofReal]

/-- The Stieltjes transform of the semicircle law of centre `a` and variance `v > 0` at `z` is
`p / √v`, where `p` is the root of `p² + ((z - a) / √v) p + 1 = 0` in the unit disc. -/
theorem resolventTransform_semicircleReal {a : ℝ} {v : ℝ≥0} (hv : 0 < v)
    (hp : p ^ 2 + (z - a) / (√v : ℝ) * p + 1 = 0) (hp1 : ‖p‖ < 1) :
    resolventTransform (semicircleReal a v) z = p / (√v : ℝ) := by
  have hs : √(v : ℝ) ≠ 0 := (Real.sqrt_pos.2 hv).ne'
  have h := resolventTransform_withDensity_semicircle hp hp1
  have h1 : (volume.withDensity fun x : ℝ => ENNReal.ofReal (√(4 - x ^ 2) / (2 * π))) =
      semicircleReal 0 1 := by
    simp [semicircleReal_eq_withDensity 0 one_pos, div_eq_inv_mul]
  rw [h1, semicircleReal_def, resolventTransform_map_affine _ _ (by simp)] at h
  rw [semicircleReal_def, resolventTransform_map_affine _ _ (by positivity), ← h]
  have hsC : ((√(v : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs
  have h2 : (z - a) / (2 * √(v : ℝ) : ℝ) =
      ((z - a) / (√(v : ℝ) : ℝ) - (0 : ℝ)) / (2 * √((1 : ℝ≥0) : ℝ) : ℝ) := by
    simp only [NNReal.coe_one, Real.sqrt_one]
    push_cast
    field_simp
    ring
  rw [h2]
  simp only [NNReal.coe_one, Real.sqrt_one]
  push_cast
  field_simp

end Resolvent

end ProbabilityTheory
