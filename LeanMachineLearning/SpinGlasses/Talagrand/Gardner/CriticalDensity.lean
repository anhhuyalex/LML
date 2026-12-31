/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.MillsRatioAsymptotics
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.PositivePartSquare
import TauCeti.Probability.Distributions.Gaussian.Cdf

import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintStability
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintUniqueness
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintBoundary
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# The critical density of the Gardner problem

The critical density for the threshold `τ` is `α(τ) = 1 / 𝔼 (z + τ)₊ ^ 2`, with `z` a standard
Gaussian variable. This file shows that `α(0) = 2`, that `α` is positive and strictly decreasing,
and that it is exactly the threshold for the critical points of the replica-symmetric functional
`F` of the hard constraint. At a fixed radius `ρ`, and without external field, `q ↦ F(q, ρ)` has a
critical point in `[0, ρ)` if and only if the load is less than `α(τ / √ρ)`. In that case one
confinement `κ` makes `(q, ρ)` a critical point of `F`, and `κ` stays in a compact interval of
`(0, ∞)` when the load stays in a compact interval of `[0, α(τ / √ρ))`.

## Main declarations

* `SpinGlasses.gardnerCriticalDensity`: the critical density.
* `SpinGlasses.gardnerCriticalDensity_zero`, `SpinGlasses.gardnerCriticalDensity_strictAnti`.
* `SpinGlasses.lt_gardnerCriticalDensity_of_critical`: a critical point forces the load to be
  less than the critical density.
* `SpinGlasses.exists_confinement_critical_of_lt_gardnerCriticalDensity`: existence of the
  confinement and of the critical point with a prescribed radius.

## References

* M. Shcherbina, B. Tirozzi, *Rigorous solution of the Gardner problem*, Comm. Math. Phys. 234
  (2003), 383-422, (1.6).
* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Springer, 2011, (8.75),
  (8.83) and Lemma 8.4.7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped Topology

namespace SpinGlasses

/-- **The critical density** (Shcherbina and Tirozzi, (1.6); Talagrand, (8.75)):
`α(τ) = 1 / 𝔼 (z + τ)₊ ^ 2`. -/
noncomputable def gardnerCriticalDensity (τ : ℝ) : ℝ :=
  (∫ z, max (z + τ) 0 ^ 2 ∂(gaussianReal 0 1))⁻¹

/-- The defining formula of the critical density, for rewriting. -/
theorem gardnerCriticalDensity_def (τ : ℝ) :
    gardnerCriticalDensity τ = (∫ z, max (z + τ) 0 ^ 2 ∂(gaussianReal 0 1))⁻¹ := rfl

theorem integral_max_add_zero_sq_strictMono :
    StrictMono fun τ : ℝ => ∫ z, max (z + τ) 0 ^ 2 ∂(gaussianReal 0 1) := by
  intro a b hab
  have hle (z : ℝ) : max (z + a) 0 ^ 2 ≤ max (z + b) 0 ^ 2 :=
    pow_le_pow_left₀ (le_max_right _ _) (max_le_max (by linarith only [hab]) le_rfl) 2
  have hi (τ : ℝ) : Integrable (fun z => max (z + τ) 0 ^ 2) (gaussianReal 0 1) := by
    simpa [add_comm] using integrable_max_add_mul_sq_gaussianReal τ 1
  have ha := hi a
  have hb := hi b
  have hsub : Ici (-a) ⊆ Function.support fun z => max (z + b) 0 ^ 2 - max (z + a) 0 ^ 2 :=
    fun z hz => by
    have h0 : 0 ≤ z + a := by linarith only [mem_Ici.1 hz]
    have h1 : 0 ≤ z + b := by linarith only [h0, hab]
    rw [Function.mem_support, max_eq_left h0, max_eq_left h1]
    exact (sub_pos.2 (pow_lt_pow_left₀ (by linarith only [hab]) h0 two_ne_zero)).ne'
  have h := (integral_pos_iff_support_of_nonneg (fun z => sub_nonneg.2 (hle z)) (hb.sub ha)).2
    ((gaussianReal_Ici_pos 0 one_ne_zero (-a)).trans_le (measure_mono hsub))
  rw [integral_sub hb ha] at h
  exact sub_pos.1 h

theorem integral_max_add_zero_sq_pos (τ : ℝ) :
    0 < ∫ z, max (z + τ) 0 ^ 2 ∂(gaussianReal 0 1) :=
  (integral_nonneg fun _ => sq_nonneg _ : (0 : ℝ) ≤ ∫ z, max (z + (τ - 1)) 0 ^ 2
    ∂(gaussianReal 0 1)).trans_lt (integral_max_add_zero_sq_strictMono (sub_one_lt τ))

theorem gardnerCriticalDensity_pos (τ : ℝ) : 0 < gardnerCriticalDensity τ :=
  inv_pos.2 (integral_max_add_zero_sq_pos τ)

/-- The critical density is strictly decreasing in the threshold. -/
theorem gardnerCriticalDensity_strictAnti : StrictAnti gardnerCriticalDensity := fun a _ hab =>
  inv_strictAnti₀ (integral_max_add_zero_sq_pos a) (integral_max_add_zero_sq_strictMono hab)

/-- The critical density for the threshold zero is `2` (Cover; Gardner). -/
@[simp]
theorem gardnerCriticalDensity_zero : gardnerCriticalDensity 0 = 2 := by
  have h : ∫ z : ℝ, max (z + 0) 0 ^ 2 ∂(gaussianReal 0 1) = 1 / 2 := by
    rw [← integral_max_sub_zero_sq_eq, ← integral_min_zero_sq_gaussianReal]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [zero_sub]
    rw [← neg_zero, max_neg_neg, neg_sq, neg_zero]
  rw [gardnerCriticalDensity_def, h]
  norm_num

/-- For a nonnegative threshold the critical density is at most `2`. -/
theorem gardnerCriticalDensity_le_two {τ : ℝ} (hτ : 0 ≤ τ) : gardnerCriticalDensity τ ≤ 2 :=
  gardnerCriticalDensity_zero ▸ gardnerCriticalDensity_strictAnti.antitone hτ

section Ratio

/-- The function `x ↦ 1 - α 𝔼 A² / x` of Talagrand, Proposition 3.3.11, without external field, is
strictly increasing on `(0, ∞)`. -/
private theorem strictMonoOn_ratio {α τ ρ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ) (hρ : 0 < ρ) :
    StrictMonoOn (fun x => 1 - α * (∫ z, mills (τ * Real.sqrt (1 + x) / Real.sqrt ρ +
      -Real.sqrt x * z) ^ 2 ∂(gaussianReal 0 1)) / x) (Ioi 0) := by
  simpa using strictMonoOn_shcherbinaTirozziHardFunctional_ratio_deriv (h := 0) hα.le hτ hρ
    (Or.inl hα.ne')

/-- The limit of the function `x ↦ 1 - α 𝔼 A² / x` compares the load with the critical density. -/
private theorem tendsto_ratio (α τ ρ : ℝ) :
    Tendsto (fun x => 1 - α * (∫ z, mills (τ * Real.sqrt (1 + x) / Real.sqrt ρ +
      -Real.sqrt x * z) ^ 2 ∂(gaussianReal 0 1)) / x) atTop
      (𝓝 (1 - α / gardnerCriticalDensity (τ / Real.sqrt ρ))) := by
  have h := ((tendsto_integral_sq_inverse_mills_div_atTop
    (τ / Real.sqrt ρ)).const_mul α).const_sub 1
  rw [gardnerCriticalDensity_def, div_inv_eq_mul]
  simpa only [mul_div_assoc, div_mul_eq_mul_div] using h

/-- The function `x ↦ 1 - α 𝔼 A² / x` is continuous on `(0, ∞)`. -/
private theorem continuousOn_ratio {α τ ρ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ) (hρ : 0 < ρ) :
    ContinuousOn (fun x => 1 - α * (∫ z, mills (τ * Real.sqrt (1 + x) / Real.sqrt ρ +
      -Real.sqrt x * z) ^ 2 ∂(gaussianReal 0 1)) / x) (Ioi 0) := by
  intro x hx
  have hd := differentiableAt_of_deriv_ne_zero
    (deriv_mul_deriv_shcherbinaTirozziHardFunctional_ratio_pos (κ := 0) (h := 0) hα.le hτ hρ
      (Or.inl hα.ne') hx).ne'
  refine ((hd.continuousAt.const_mul 2).congr ?_).continuousWithinAt
  filter_upwards [Ioi_mem_nhds (mem_Ioi.1 hx)] with y hy
  have hy0 : (0 : ℝ) < y := hy
  have hy1 : 1 + y ≠ 0 := by linarith only [hy0]
  rw [(hasDerivAt_shcherbinaTirozziHardFunctional_ratio α 0 0 τ hy0 hρ).deriv]
  field_simp
  ring

/-- The function `x ↦ 1 - α 𝔼 A² / x` is negative at some positive point. -/
private theorem exists_ratio_neg {α τ ρ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ) :
    ∃ x > 0, 1 - α * (∫ z, mills (τ * Real.sqrt (1 + x) / Real.sqrt ρ +
      -Real.sqrt x * z) ^ 2 ∂(gaussianReal 0 1)) / x < 0 := by
  set c : ℝ := mills 0 ^ 2 * (gaussianReal 0 1).real (Iic 0) with hc
  have hc0 : 0 < c := mul_pos (pow_pos (div_pos (gaussianPDFReal_pos _ _ _ one_ne_zero)
    (measureReal_gaussianReal_Ici_pos 0)) 2)
    (ENNReal.toReal_pos (gaussianReal_Iic_pos 0 one_ne_zero 0).ne' (measure_ne_top _ _))
  refine ⟨α * c / 2, by positivity, ?_⟩
  set x : ℝ := α * c / 2 with hx
  have hx0 : 0 < x := by positivity
  have hJ : c ≤ ∫ z, mills (τ * Real.sqrt (1 + x) / Real.sqrt ρ + -Real.sqrt x * z) ^ 2
      ∂(gaussianReal 0 1) := by
    have hi := (integrable_gaussianPDFReal_div_measureReal_Ici_comp
      (τ * Real.sqrt (1 + x) / Real.sqrt ρ) (-Real.sqrt x)).2.2
    rw [hc, mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine (setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn measurableSet_Iic
      fun z hz => ?_).trans (setIntegral_le_integral hi (ae_of_all _ fun _ => sq_nonneg _))
    refine pow_le_pow_left₀ (gaussianPDFReal_div_measureReal_Ici_nonneg 0)
      (monotone_gaussianPDFReal_div_measureReal_Ici ?_) 2
    have h1 : 0 ≤ Real.sqrt x * -z := mul_nonneg (Real.sqrt_nonneg _) (neg_nonneg.2 hz)
    have h2 : 0 ≤ τ * Real.sqrt (1 + x) / Real.sqrt ρ := by positivity
    linarith only [h1, h2]
  have h2 : 2 ≤ α * (∫ z, mills (τ * Real.sqrt (1 + x) / Real.sqrt ρ + -Real.sqrt x * z) ^ 2
      ∂(gaussianReal 0 1)) / x := by
    rw [le_div_iff₀ hx0]
    linarith only [mul_le_mul_of_nonneg_left hJ hα.le, hx]
  linarith only [h2]

/-- For a positive load, the equation `α 𝔼 A² = x` has a positive solution if the load is less
than the critical density. -/
private theorem exists_mul_integral_sq_eq {α τ ρ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ) (hρ : 0 < ρ)
    (hαc : α < gardnerCriticalDensity (τ / Real.sqrt ρ)) :
    ∃ x > 0, α * (∫ z, mills (τ * Real.sqrt (1 + x) / Real.sqrt ρ +
      -Real.sqrt x * z) ^ 2 ∂(gaussianReal 0 1)) = x := by
  obtain ⟨a, ha, hneg⟩ := exists_ratio_neg (ρ := ρ) hα hτ
  have hlim : 0 < 1 - α / gardnerCriticalDensity (τ / Real.sqrt ρ) :=
    sub_pos.2 ((div_lt_one (gardnerCriticalDensity_pos _)).2 hαc)
  obtain ⟨b, hb, hab⟩ := (((tendsto_ratio α τ ρ).eventually (lt_mem_nhds hlim)).and
    (eventually_ge_atTop a)).exists
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hab
    ((continuousOn_ratio hα hτ hρ).mono fun y hy => ha.trans_le hy.1) ⟨hneg.le, hb.le⟩
  have hxpos : 0 < x := ha.trans_le hx.1
  refine ⟨x, hxpos, ?_⟩
  have h1 := (sub_eq_zero.1 hx0).symm
  rwa [div_eq_one_iff_eq hxpos.ne'] at h1

/-- For a positive load, a positive solution of `α 𝔼 A² = x` forces the load to be less than the
critical density. -/
private theorem lt_of_mul_integral_sq_eq {α τ ρ x : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ) (hρ : 0 < ρ)
    (hx : 0 < x) (h : α * (∫ z, mills (τ * Real.sqrt (1 + x) / Real.sqrt ρ +
      -Real.sqrt x * z) ^ 2 ∂(gaussianReal 0 1)) = x) :
    α < gardnerCriticalDensity (τ / Real.sqrt ρ) := by
  have hmono := strictMonoOn_ratio hα hτ hρ
  have hx1 : (0 : ℝ) < x + 1 := by linarith only [hx]
  have h1 := hmono (mem_Ioi.2 hx) (mem_Ioi.2 hx1) (lt_add_one x)
  simp only at h1
  rw [h, div_self hx.ne', sub_self] at h1
  have h2 := h1.trans_le (ge_of_tendsto (tendsto_ratio α τ ρ) (by
    filter_upwards [eventually_ge_atTop (x + 1)] with y hy
    exact hmono.monotoneOn (mem_Ioi.2 hx1) (mem_Ioi.2 (hx1.trans_le hy)) hy))
  exact (div_lt_one (gardnerCriticalDensity_pos _)).1 (sub_pos.1 h2)

/-- A solution of `α 𝔼 A² = x` gives a critical point of the functional without external field,
for the right confinement. -/
private theorem hasDerivAt_zero_of_mul_integral_sq_eq {α κ τ ρ x : ℝ} (hx : 0 < x) (hρ : 0 < ρ)
    (h : α * (∫ z, mills (τ * Real.sqrt (1 + x) / Real.sqrt ρ +
      -Real.sqrt x * z) ^ 2 ∂(gaussianReal 0 1)) = x)
    (hκ : κ = (1 + α * (τ * Real.sqrt (1 + x) / Real.sqrt ρ * ∫ z, mills (τ * Real.sqrt (1 + x) /
      Real.sqrt ρ + -Real.sqrt x * z) ∂(gaussianReal 0 1))) / (2 * ρ)) :
    HasDerivAt (fun q => shcherbinaTirozziHardFunctional α κ 0 τ q ρ) 0 (x * ρ / (1 + x)) ∧
      HasDerivAt (fun r => shcherbinaTirozziHardFunctional α κ 0 τ (x * ρ / (1 + x)) r) 0 ρ := by
  have h1x : 0 < 1 + x := by linarith only [hx]
  constructor
  · have hq : 0 < x * ρ / (1 + x) := by positivity
    have hs : ρ - x * ρ / (1 + x) = ρ / (1 + x) := by field_simp; ring
    have hqρ : x * ρ / (1 + x) < ρ := by
      have : 0 < ρ / (1 + x) := by positivity
      linarith only [hs, this]
    refine (hasDerivAt_shcherbinaTirozziHardFunctional_overlap α κ 0 τ hq hqρ).congr_deriv ?_
    have hsρ := (Real.sqrt_pos.2 hρ).ne'
    have hsx := (Real.sqrt_pos.2 h1x).ne'
    have e1 : τ / Real.sqrt (ρ / (1 + x)) = τ * Real.sqrt (1 + x) / Real.sqrt ρ := by
      rw [Real.sqrt_div hρ.le, div_div_eq_mul_div]
    have e2 : -Real.sqrt (x * ρ / (1 + x)) / Real.sqrt (ρ / (1 + x)) = -Real.sqrt x := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_div hρ.le, Real.sqrt_mul hx.le]
      field_simp
    rw [hs, e1, e2, h]
    field_simp
    ring
  · refine (hasDerivAt_shcherbinaTirozziHardFunctional_radius α κ 0 τ hx.le hρ).congr_deriv ?_
    rw [mul_add α, mul_left_comm α x, h, hκ]
    ring

end Ratio

/-- **A critical point forces the load below the critical density** (Talagrand, (8.83)). If the
functional of the hard constraint without external field has a critical overlap at the radius
`ρ`, then `α < α(τ / √ρ)`. -/
theorem lt_gardnerCriticalDensity_of_critical {α κ τ q ρ : ℝ} (hα : 0 ≤ α) (hτ : 0 ≤ τ)
    (hq : 0 ≤ q) (hqρ : q < ρ)
    (hc : HasDerivWithinAt (fun q => shcherbinaTirozziHardFunctional α κ 0 τ q ρ) 0 (Ici 0) q) :
    α < gardnerCriticalDensity (τ / Real.sqrt ρ) := by
  rcases hα.eq_or_lt with rfl | hα0
  · exact gardnerCriticalDensity_pos _
  have hq0 := pos_of_hasDerivWithinAt_shcherbinaTirozziHardFunctional_overlap hα0 hq hqρ hc
  have hρ : 0 < ρ := hq0.trans hqρ
  have hs : 0 < ρ - q := sub_pos.2 hqρ
  have hd := (hasDerivAt_shcherbinaTirozziHardFunctional_overlap α κ 0 τ hq0 hqρ).unique
    (hc.hasDerivAt (Ici_mem_nhds hq0))
  have hx : 0 < q / (ρ - q) := by positivity
  refine lt_of_mul_integral_sq_eq hα0 hτ hρ hx ?_
  have e0 : 1 + q / (ρ - q) = ρ / (ρ - q) := by field_simp; ring
  have hsρ := (Real.sqrt_pos.2 hρ).ne'
  have e1 : τ * Real.sqrt (1 + q / (ρ - q)) / Real.sqrt ρ = τ / Real.sqrt (ρ - q) := by
    rw [e0, Real.sqrt_div hρ.le]
    field_simp
  have e2 : -Real.sqrt (q / (ρ - q)) = -Real.sqrt q / Real.sqrt (ρ - q) := by
    rw [Real.sqrt_div hq, neg_div]
  rw [e1, e2]
  field_simp at hd ⊢
  linarith only [hd]

/-- A bound for the mean of the inverse Mills ratio with an affine argument. -/
private theorem integral_mills_affine_le {C a : ℝ} (hC : ∀ v, mills v ≤ C + |v|) (ha : 0 ≤ a)
    (x : ℝ) : ∫ z, mills (a + -Real.sqrt x * z) ∂(gaussianReal 0 1) ≤
      C + a + Real.sqrt x * ∫ z, |z| ∂(gaussianReal 0 1) := by
  have hzi : Integrable (fun z : ℝ => |z|) (gaussianReal 0 1) :=
    (IsGaussian.integrable_id (μ := gaussianReal 0 1)).abs
  have hint : Integrable (fun z : ℝ => C + a + Real.sqrt x * |z|) (gaussianReal 0 1) :=
    (integrable_const _).add (hzi.const_mul _)
  refine (integral_mono (integrable_gaussianPDFReal_div_measureReal_Ici_comp a
    (-Real.sqrt x)).1 hint fun z => ?_).trans_eq ?_
  · refine (hC _).trans ?_
    have h1 := abs_add_le a (-Real.sqrt x * z)
    rw [abs_mul, abs_neg, abs_of_nonneg ha, abs_of_nonneg (Real.sqrt_nonneg x)] at h1
    linarith only [h1]
  · simp only [integral_add (integrable_const _) (hzi.const_mul _), integral_const_mul,
      integral_const, probReal_univ, one_smul]

/-- The positive solution of `α 𝔼 A² = x` increases with the load. -/
private theorem le_of_mul_integral_sq_eq {α β τ ρ x y : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ) (hρ : 0 < ρ)
    (hx : 0 < x) (hy : 0 < y) (hαβ : α ≤ β)
    (hxeq : α * (∫ z, mills (τ * Real.sqrt (1 + x) / Real.sqrt ρ +
      -Real.sqrt x * z) ^ 2 ∂(gaussianReal 0 1)) = x)
    (hyeq : β * (∫ z, mills (τ * Real.sqrt (1 + y) / Real.sqrt ρ +
      -Real.sqrt y * z) ^ 2 ∂(gaussianReal 0 1)) = y) : x ≤ y := by
  by_contra! hlt
  have h1 := strictMonoOn_ratio hα hτ hρ (mem_Ioi.2 hy) (mem_Ioi.2 hx) hlt
  simp only at h1
  rw [hxeq, div_self hx.ne'] at h1
  have h2 : α * (∫ z, mills (τ * Real.sqrt (1 + y) / Real.sqrt ρ + -Real.sqrt y * z) ^ 2
      ∂(gaussianReal 0 1)) ≤ y := (mul_le_mul_of_nonneg_right hαβ
    (integral_nonneg fun _ => sq_nonneg _)).trans_eq hyeq
  linarith only [h1, (div_le_one hy).2 h2]

/-- **Critical points with a prescribed radius** (Talagrand, Lemma 8.4.7). Let `τ ≥ 0`, `ρ > 0`
and `α₀ < α(τ / √ρ)`. For every load `0 ≤ α ≤ α₀` there is a confinement
`κ ≥ 1 / (2 ρ)` for which the functional of the hard constraint without external field has a
critical point of radius `ρ`. The confinements stay bounded when `α` runs through `[0, α₀]`. -/
theorem exists_confinement_critical_of_lt_gardnerCriticalDensity {α₀ τ ρ : ℝ} (hτ : 0 ≤ τ)
    (hρ : 0 < ρ) (hα₀ : α₀ < gardnerCriticalDensity (τ / Real.sqrt ρ)) :
    ∃ κ₁ : ℝ, ∀ α : ℝ, 0 ≤ α → α ≤ α₀ → ∃ κ q : ℝ, 1 / (2 * ρ) ≤ κ ∧ κ ≤ κ₁ ∧ 0 ≤ q ∧ q < ρ ∧
      HasDerivWithinAt (fun q => shcherbinaTirozziHardFunctional α κ 0 τ q ρ) 0 (Ici 0) q ∧
      HasDerivAt (fun ρ => shcherbinaTirozziHardFunctional α κ 0 τ q ρ) 0 ρ := by
  obtain ⟨C, hC0, hC⟩ := exists_gaussianPDFReal_div_measureReal_Ici_le
  set β : ℝ := max α₀ (gardnerCriticalDensity (τ / Real.sqrt ρ) / 2) with hβ
  have hc0 := gardnerCriticalDensity_pos (τ / Real.sqrt ρ)
  have hβ0 : 0 < β := lt_max_of_lt_right (by linarith only [hc0])
  obtain ⟨y, hy, hyeq⟩ := exists_mul_integral_sq_eq hβ0 hτ hρ
    (max_lt hα₀ (by linarith only [hc0]))
  set a : ℝ → ℝ := fun x => τ * Real.sqrt (1 + x) / Real.sqrt ρ with ha
  set I : ℝ → ℝ := fun x => ∫ z, mills (a x + -Real.sqrt x * z) ∂(gaussianReal 0 1) with hI
  set A : ℝ := ∫ z, |z| ∂(gaussianReal 0 1) with hA
  have ha0 (x : ℝ) : 0 ≤ a x := by positivity
  have hA0 : 0 ≤ A := integral_nonneg fun _ => abs_nonneg _
  have hI0 (x : ℝ) : 0 ≤ I x :=
    integral_nonneg fun _ => gaussianPDFReal_div_measureReal_Ici_nonneg _
  have hIle (x : ℝ) : I x ≤ C + a x + Real.sqrt x * A := integral_mills_affine_le hC (ha0 x) x
  refine ⟨(1 + β * (a y * (C + a y + Real.sqrt y * A))) / (2 * ρ), fun α hα hαα₀ => ?_⟩
  have hay := ha0 y
  rcases hα.eq_or_lt with rfl | hα0
  · -- without constraints the overlap is zero
    refine ⟨1 / (2 * ρ), 0, le_rfl, ?_, le_rfl, hρ, ?_⟩
    · gcongr
      exact le_add_of_nonneg_right (by positivity)
    · have h := shcherbinaTirozziHardFunctional_critical_zero_load (κ := 1 / (2 * ρ))
        (by positivity) 0 τ rfl rfl
      have e : (2 * (1 / (2 * ρ)))⁻¹ = ρ := by field_simp
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero,
        e] at h
      exact h
  have hαβ : α ≤ β := hαα₀.trans (le_max_left _ _)
  obtain ⟨x, hx, hxeq⟩ := exists_mul_integral_sq_eq hα0 hτ hρ (hαα₀.trans_lt hα₀)
  have hxy : x ≤ y := le_of_mul_integral_sq_eq hα0 hτ hρ hx hy hαβ hxeq hyeq
  obtain ⟨hdq, hdρ⟩ := hasDerivAt_zero_of_mul_integral_sq_eq hx hρ hxeq rfl
  have hax : a x ≤ a y := by
    simp only [ha]
    gcongr
  refine ⟨_, _, ?_, ?_, ?_, ?_, hdq.hasDerivWithinAt, hdρ⟩
  · gcongr
    exact le_add_of_nonneg_right (mul_nonneg hα (mul_nonneg (ha0 x) (hI0 x)))
  · refine div_le_div_of_nonneg_right (add_le_add le_rfl ?_) (by positivity)
    refine mul_le_mul hαβ (mul_le_mul hax ((hIle x).trans ?_) (hI0 x) hay)
      (mul_nonneg (ha0 x) (hI0 x)) hβ0.le
    gcongr
  · positivity
  · rw [div_lt_iff₀ (by linarith only [hx])]
    linarith only [hρ]

end SpinGlasses
