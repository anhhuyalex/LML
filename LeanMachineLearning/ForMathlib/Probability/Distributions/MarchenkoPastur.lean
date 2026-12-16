/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Normed.ReciprocalIteration
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Semicircle

/-!
# The Marchenko–Pastur law

For an aspect ratio `α > 0` the Marchenko–Pastur law is

`max (0, 1 - 1/α) δ₀ + √((λ₊ - x) (x - λ₋)) / (2 π α x) dx`, `λ_± = (1 ± √α)²`,

the limit spectrum of `X Xᵀ / N` for an `M × N` matrix `X` with `M / N → α`
(Krzakala–Zdeborová, Exercise 3.1). Since `Real.sqrt` of a negative number is `0`, the formula of
the density needs no case distinction.

The substitution `x = 1 + α + √α t` turns the continuous part into the semicircle density divided
by `x`. All properties follow from the Stieltjes transform of the semicircle law, for every
`α > 0` at once.

* `resolventTransform_marchenkoPastur`: the **Stieltjes transform** at `z ≠ 0` is
  `(p / √α - 1) / z`, where `p² + w p + 1 = 0`, `‖p‖ < 1` and `w = (z - 1 - α) / √α`.
* `sq_add_mul_add_one_eq_zero_marchenkoPastur`: this value `S` solves
  `α z S² + (z + α - 1) S + 1 = 0`.
* `isProbabilityMeasure_marchenkoPastur`.
* `resolventTransform_marchenkoPastur_of_neg`: at real `λ < 0`,
  `S (λ) = (1 - α - λ - √((λ - α - 1)² - 4 α)) / (2 α λ)`.
* `tendsto_inv_pi_mul_im_resolventTransform_marchenkoPastur`: **from Stieltjes to the spectrum**,
  `π⁻¹ Im S (x + i ε)` tends to the density at every `x ≠ 0`.
* `norm_sub_le_mul_norm_add_inv_marchenkoPastur`: **stability** of the equation
  `S = -1 / (α z S + z + α - 1)`, reduced to that of the semicircle law by `P = √α (z S + 1)`.
-/

@[expose] public section

open MeasureTheory Set Complex Filter Topology
open scoped Real ENNReal NNReal

namespace ProbabilityTheory

/-- The Marchenko–Pastur law of aspect ratio `α`. -/
noncomputable def marchenkoPastur (α : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - α⁻¹) • Measure.dirac 0 +
    volume.withDensity fun x =>
      ENNReal.ofReal (√(((1 + √α) ^ 2 - x) * (x - (1 - √α) ^ 2)) / (2 * π * α * x))

variable {α : ℝ}

/-- The density of the continuous part is nonnegative: it vanishes off `[λ₋, λ₊] ⊆ [0, ∞)`. -/
private theorem density_nonneg (hα : 0 ≤ α) (x : ℝ) :
    0 ≤ √(((1 + √α) ^ 2 - x) * (x - (1 - √α) ^ 2)) / (2 * π * α * x) := by
  rcases le_or_gt 0 x with hx | hx
  · positivity
  have h : ((1 + √α) ^ 2 - x) * (x - (1 - √α) ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by nlinarith [sq_nonneg (1 + √α)])
      (by nlinarith [sq_nonneg (1 - √α)])
  rw [Real.sqrt_eq_zero_of_nonpos h, zero_div]

/-- The density at `x = 1 + α + √α t` is the semicircle density divided by `x √α`. -/
private theorem density_affine (hα : 0 < α) (t : ℝ) :
    √(((1 + √α) ^ 2 - (1 + α + √α * t)) * (1 + α + √α * t - (1 - √α) ^ 2)) /
        (2 * π * α * (1 + α + √α * t)) =
      (√α)⁻¹ * (√(4 - t ^ 2) / (2 * π) / (1 + α + √α * t)) := by
  have ha : 0 < √α := Real.sqrt_pos.2 hα
  have hsq : √α ^ 2 = α := Real.sq_sqrt hα.le
  have hprod : ((1 + √α) ^ 2 - (1 + α + √α * t)) * (1 + α + √α * t - (1 - √α) ^ 2) =
      α * (4 - t ^ 2) := by
    linear_combination (4 - t ^ 2 + 2 * √α * t - √α ^ 2 + α) * hsq
  rw [hprod, Real.sqrt_mul hα.le]
  rcases eq_or_ne (1 + α + √α * t) 0 with h0 | h0
  · simp [h0]
  field_simp
  linear_combination √(4 - t ^ 2) * hsq

/-- **The substitution `x = 1 + α + √α t`**: integrals against the continuous part are integrals
against the semicircle density divided by `x`. -/
private theorem integral_density_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hα : 0 < α) (f : ℝ → E) :
    ∫ x : ℝ, (√(((1 + √α) ^ 2 - x) * (x - (1 - √α) ^ 2)) / (2 * π * α * x)) • f x =
      ∫ t : ℝ, (√(4 - t ^ 2) / (2 * π) / (1 + α + √α * t)) • f (1 + α + √α * t) := by
  set F : ℝ → E := fun x =>
    (√(((1 + √α) ^ 2 - x) * (x - (1 - √α) ^ 2)) / (2 * π * α * x)) • f x with hF
  have ha : 0 < √α := Real.sqrt_pos.2 hα
  have h : ∫ t : ℝ, F (1 + α + √α * t) = (√α)⁻¹ • ∫ x, F x := by
    rw [Measure.integral_comp_mul_left (fun y => F (1 + α + y)) (√α),
      integral_add_left_eq_self F, abs_of_pos (inv_pos.2 ha)]
  change ∫ x, F x = _
  rw [show ∫ x, F x = √α • ∫ t : ℝ, F (1 + α + √α * t) by
    rw [h, smul_inv_smul₀ ha.ne'], ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [hF, density_affine hα, smul_smul, mul_inv_cancel_left₀ ha.ne']

/-- `∫ ρ (t) / (1 + α + √α t) dt = min 1 α⁻¹` for the semicircle density `ρ`: the mass of the
continuous part of the Marchenko–Pastur law. -/
private theorem integral_semicircle_div_affine (hα : 0 < α) :
    ∫ t : ℝ, √(4 - t ^ 2) / (2 * π) / (1 + α + √α * t) = min 1 α⁻¹ := by
  have ha : 0 < √α := Real.sqrt_pos.2 hα
  have hsq : √α ^ 2 = α := Real.sq_sqrt hα.le
  rcases eq_or_ne α 1 with rfl | hα1
  · simp only [Real.sqrt_one, one_mul, inv_one, min_self]
    refine Eq.trans ?_ integral_semicircle_div_add_two
    simp only [show ∀ t : ℝ, 1 + 1 + t = t + 2 from fun t => by ring]
  -- the root inside the unit disc of the quadratic at `x = 0`
  obtain ⟨r, hr, hr1, hrmin⟩ : ∃ r : ℝ,
      r ^ 2 + -(1 + α) / √α * r + 1 = 0 ∧ |r| < 1 ∧ r / √α = min 1 α⁻¹ := by
    rcases lt_or_gt_of_ne hα1 with h | h
    · refine ⟨√α, ?_, ?_, ?_⟩
      · rw [div_mul_cancel₀ _ ha.ne']
        linear_combination hsq
      · rw [abs_of_pos ha, Real.sqrt_lt' one_pos]
        simpa using h
      · rw [div_self ha.ne', min_eq_left ((one_le_inv₀ hα).2 h.le)]
    · refine ⟨(√α)⁻¹, ?_, ?_, ?_⟩
      · field_simp
        linear_combination hsq
      · rw [abs_of_pos (inv_pos.2 ha)]
        refine inv_lt_one_of_one_lt₀ ?_
        rw [Real.lt_sqrt zero_le_one]
        simpa using h
      · rw [min_eq_right (inv_le_one_of_one_le₀ h.le), div_eq_mul_inv, ← mul_inv,
          Real.mul_self_sqrt hα.le]
  have h := integral_semicircle_div_sub (p := (r : ℂ)) (z := ((-(1 + α) / √α : ℝ) : ℂ))
    (by exact_mod_cast hr) (by simpa using hr1)
  have h' : ∫ t : ℝ, √(4 - t ^ 2) / (2 * π) * (t - -(1 + α) / √α)⁻¹ = r := by
    have := congrArg Complex.re h
    rw [ofReal_re] at this
    rw [← this, ← RCLike.re_to_complex, ← integral_re]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      simp only [RCLike.re_to_complex, ← ofReal_sub, ← ofReal_inv, ← ofReal_mul, ofReal_re]
    · refine Integrable.of_integral_ne_zero ?_
      rw [h]
      refine ofReal_ne_zero.2 fun h0 => ?_
      rw [h0] at hr
      simp at hr
  rw [← hrmin, ← h', ← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have : 1 + α + √α * t = √α * (t - -(1 + α) / √α) := by
    field_simp
    ring
  dsimp only
  rw [this]
  generalize t - -(1 + α) / √α = u
  ring

/-- The Marchenko–Pastur law is a probability measure. -/
theorem isProbabilityMeasure_marchenkoPastur (hα : 0 < α) :
    IsProbabilityMeasure (marchenkoPastur α) := by
  have hmass : ∫ x : ℝ, √(((1 + √α) ^ 2 - x) * (x - (1 - √α) ^ 2)) / (2 * π * α * x) =
      min 1 α⁻¹ := by
    have h := integral_density_smul (E := ℝ) hα fun _ => 1
    simp only [smul_eq_mul, mul_one] at h
    rw [h, integral_semicircle_div_affine hα]
  have hmin : 0 < min 1 α⁻¹ := lt_min one_pos (inv_pos.2 hα)
  refine ⟨?_⟩
  rw [marchenkoPastur, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (Integrable.of_integral_ne_zero (hmass ▸ hmin.ne'))
      (Filter.Eventually.of_forall (density_nonneg hα.le)), hmass]
  rcases le_total α 1 with h | h
  · have h1 : 1 ≤ α⁻¹ := (one_le_inv₀ hα).2 h
    rw [min_eq_left h1, ENNReal.ofReal_of_nonpos (by linarith), zero_add, ENNReal.ofReal_one]
  · have h1 : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h
    rw [min_eq_right h1, ← ENNReal.ofReal_add (by linarith) (inv_nonneg.2 hα.le),
      sub_add_cancel, ENNReal.ofReal_one]

/-- **The Stieltjes transform of the Marchenko–Pastur law** (Krzakala–Zdeborová, Exercise 3.1):
`S (z) = (p / √α - 1) / z`, where `p` is the root of `p² + w p + 1 = 0` in the unit disc and
`w = (z - 1 - α) / √α`. -/
theorem resolventTransform_marchenkoPastur (hα : 0 < α) {z p : ℂ} (hz : z ≠ 0)
    (hp : p ^ 2 + (z - 1 - α) / (√α : ℝ) * p + 1 = 0) (hp1 : ‖p‖ < 1) :
    resolventTransform (marchenkoPastur α) z = (p / (√α : ℝ) - 1) / z := by
  have ha : 0 < √α := Real.sqrt_pos.2 hα
  have haC : ((√α : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  set w : ℂ := (z - 1 - α) / (√α : ℝ) with hw
  set x : ℝ → ℝ := fun t => 1 + α + √α * t with hx
  set ρ : ℝ → ℝ := fun t => √(4 - t ^ 2) / (2 * π) with hρ
  have hxz : ∀ t : ℝ, (x t : ℂ) - z = (√α : ℝ) * ((t : ℂ) - w) := fun t => by
    rw [hw, mul_sub, mul_div_cancel₀ _ haC]
    simp only [hx]
    push_cast
    ring
  -- the two semicircle integrals
  have hρz : ∫ t : ℝ, (ρ t : ℂ) * ((x t : ℂ) - z)⁻¹ = p / (√α : ℝ) := by
    rw [← integral_semicircle_div_sub hp hp1, ← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [hxz, hρ, mul_inv]
    ring
  have hρ0 : ∫ t : ℝ, ((ρ t / x t : ℝ) : ℂ) = ((min 1 α⁻¹ : ℝ) : ℂ) := by
    rw [integral_complex_ofReal, integral_semicircle_div_affine hα]
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp
  have hiz : Integrable fun t : ℝ => (ρ t : ℂ) * ((x t : ℂ) - z)⁻¹ :=
    Integrable.of_integral_ne_zero (by rw [hρz]; exact div_ne_zero hp0 haC)
  have hi0 : Integrable fun t : ℝ => ((ρ t / x t : ℝ) : ℂ) :=
    Integrable.of_integral_ne_zero (by
      rw [hρ0]
      exact ofReal_ne_zero.2 (lt_min one_pos (inv_pos.2 hα)).ne')
  -- partial fractions: trivial where the semicircle density vanishes
  have hxne : ∀ᵐ t : ℝ, x t ≠ 0 := by
    have : ∀ᵐ t : ℝ, t ≠ -(1 + α) / √α := by simp [ae_iff, measure_singleton]
    filter_upwards [this] with t ht h
    refine ht ?_
    rw [eq_div_iff ha.ne']
    simp only [hx] at h
    linarith
  have hpf : ∀ᵐ t : ℝ, ((ρ t / x t : ℝ) : ℂ) * ((x t : ℂ) - z)⁻¹ =
      z⁻¹ * ((ρ t : ℂ) * ((x t : ℂ) - z)⁻¹ - ((ρ t / x t : ℝ) : ℂ)) := by
    filter_upwards [hxne] with t ht
    rcases le_or_gt |t| 2 with h | h
    swap
    · have : ρ t = 0 := by
        simp only [hρ]
        rw [Real.sqrt_eq_zero_of_nonpos (by nlinarith [sq_abs t]), zero_div]
      simp [this]
    have h1 : (x t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht
    have h2 : (x t : ℂ) - z ≠ 0 := by
      rw [hxz]
      exact mul_ne_zero haC (ofReal_sub_ne_zero_of_norm_lt_one hp hp1 h)
    rw [ofReal_div]
    field_simp
    ring
  have hcont : ∫ t : ℝ, ((ρ t / x t : ℝ) : ℂ) * ((x t : ℂ) - z)⁻¹ =
      z⁻¹ * (p / (√α : ℝ) - ((min 1 α⁻¹ : ℝ) : ℂ)) := by
    rw [integral_congr_ae hpf, integral_const_mul, integral_sub hiz hi0, hρz, hρ0]
  have hcont_int : Integrable fun t : ℝ => ((ρ t / x t : ℝ) : ℂ) * ((x t : ℂ) - z)⁻¹ :=
    ((hiz.sub hi0).const_mul z⁻¹).congr (hpf.mono fun t ht => ht.symm)
  -- assemble the atom and the continuous part
  set d : ℝ → ℝ := fun y =>
    √(((1 + √α) ^ 2 - y) * (y - (1 - √α) ^ 2)) / (2 * π * α * y) with hd
  have hdm : Measurable fun y => ENNReal.ofReal (d y) := by
    simp only [hd]
    fun_prop
  have hd0 : ∀ y, (ENNReal.ofReal (d y)).toReal = d y := fun y =>
    ENNReal.toReal_ofReal (density_nonneg hα.le y)
  have hdint : Integrable fun y : ℝ => d y • resolvent z y := by
    have h : Integrable fun t : ℝ => d (x t) • resolvent z (x t) := by
      refine (hcont_int.const_mul ((√α : ℝ) : ℂ)⁻¹).congr (Filter.Eventually.of_forall fun t => ?_)
      change _ = d (x t) • resolvent z (x t)
      rw [show d (x t) = (√α)⁻¹ * (ρ t / x t) from density_affine hα t, resolvent_ofReal,
        real_smul, ofReal_mul, ofReal_inv, mul_assoc]
    have h' := (integrable_comp_mul_left_iff (fun y => d (1 + α + y) • resolvent z (1 + α + y))
      ha.ne').1 h
    simpa only [add_sub_cancel] using h'.comp_sub_right (1 + α)
  have hcint : ∫ y : ℝ, d y • resolvent z y =
      z⁻¹ * (p / (√α : ℝ) - ((min 1 α⁻¹ : ℝ) : ℂ)) := by
    rw [integral_density_smul hα, ← hcont]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [hρ, hx, resolvent_ofReal, real_smul]
  have hatom : (ENNReal.ofReal (1 - α⁻¹)).toReal = 1 - min 1 α⁻¹ := by
    rcases le_total α⁻¹ 1 with h | h
    · rw [min_eq_right h, ENNReal.toReal_ofReal (by linarith)]
    · rw [min_eq_left h, ENNReal.ofReal_of_nonpos (by linarith), ENNReal.toReal_zero, sub_self]
  have hwd : Integrable (resolvent z : ℝ → ℂ)
      (volume.withDensity fun y => ENNReal.ofReal (d y)) := by
    rw [integrable_withDensity_iff_integrable_smul' hdm
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simpa only [hd0] using hdint
  have hdirac : Integrable (resolvent z : ℝ → ℂ)
      (ENNReal.ofReal (1 - α⁻¹) • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [resolventTransform_def]
  dsimp only
  rw [marchenkoPastur, integral_add_measure hdirac hwd, integral_smul_measure, integral_dirac,
    integral_withDensity_eq_integral_toReal_smul hdm
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), hatom]
  simp only [hd0]
  rw [hcint, resolvent_ofReal, ofReal_zero, zero_sub, inv_neg, real_smul, ofReal_sub, ofReal_one]
  ring

/-- The value `S = (p / √α - 1) / z` solves `α z S² + (z + α - 1) S + 1 = 0`, the fixed point
equation of Krzakala–Zdeborová, Exercise 3.1. -/
theorem sq_add_mul_add_one_eq_zero_marchenkoPastur (hα : 0 < α) {z p : ℂ} (hz : z ≠ 0)
    (hp : p ^ 2 + (z - 1 - α) / (√α : ℝ) * p + 1 = 0) :
    α * z * ((p / (√α : ℝ) - 1) / z) ^ 2 + (z + α - 1) * ((p / (√α : ℝ) - 1) / z) + 1 = 0 := by
  have haC : ((√α : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hα).ne'
  have hsq : ((√α : ℝ) : ℂ) ^ 2 = α := by
    rw [← ofReal_pow, Real.sq_sqrt hα.le]
  rw [← hsq] at hp ⊢
  field_simp at hp ⊢
  linear_combination hp

/-- **The Stieltjes transform of the Marchenko–Pastur law to the left of the spectrum**, in the
form of Krzakala–Zdeborová, Exercise 3.1. -/
theorem resolventTransform_marchenkoPastur_of_neg (hα : 0 < α) {lam : ℝ} (hlam : lam < 0) :
    resolventTransform (marchenkoPastur α) (lam : ℂ) =
      (((1 - α - lam - √((lam - α - 1) ^ 2 - 4 * α)) / (2 * α * lam) : ℝ) : ℂ) := by
  have ha : 0 < √α := Real.sqrt_pos.2 hα
  have hsq : √α ^ 2 = α := Real.sq_sqrt hα.le
  set w : ℝ := (lam - 1 - α) / √α with hw
  have hD : 0 < (lam - α - 1) ^ 2 - 4 * α := by nlinarith [sq_nonneg (1 - α)]
  have hw4 : w ^ 2 - 4 = ((lam - α - 1) ^ 2 - 4 * α) / α := by
    rw [hw, div_pow, hsq]
    field_simp
    ring
  have hw0 : w < 0 := div_neg_of_neg_of_pos (by linarith) ha
  have h4 : 0 < w ^ 2 - 4 := hw4 ▸ div_pos hD hα
  set p : ℝ := (-w - √(w ^ 2 - 4)) / 2 with hp
  have hs : √(w ^ 2 - 4) ^ 2 = w ^ 2 - 4 := Real.sq_sqrt h4.le
  have hroot : p ^ 2 + w * p + 1 = 0 := by
    rw [hp]
    linear_combination (1 / 4 : ℝ) * hs
  have hlt : √(w ^ 2 - 4) < -w := (Real.sqrt_lt' (by linarith)).2 (by nlinarith)
  have hp0 : 0 < p := by
    rw [hp]
    linarith
  have hp1 : p < 1 := by
    have hwle : w < -2 := by nlinarith
    have h : -w - 2 < √(w ^ 2 - 4) :=
      Real.lt_sqrt_of_sq_lt (by nlinarith)
    rw [hp]
    linarith
  have hrootC : (p : ℂ) ^ 2 + ((lam : ℂ) - 1 - α) / (√α : ℝ) * p + 1 = 0 := by
    have h := congrArg ((↑) : ℝ → ℂ) hroot
    rw [hw] at h
    exact_mod_cast h
  rw [resolventTransform_marchenkoPastur hα (by exact_mod_cast hlam.ne) hrootC
    (by rwa [norm_real, Real.norm_of_nonneg hp0.le]), ← ofReal_div, ← ofReal_one, ← ofReal_sub,
    ← ofReal_div]
  congr 1
  have hsqrt : √(w ^ 2 - 4) = √((lam - α - 1) ^ 2 - 4 * α) / √α := by
    rw [hw4, Real.sqrt_div hD.le]
  have hlam0 := hlam.ne
  rw [hp, hsqrt, hw]
  field_simp
  rw [hsq]
  ring

/-- **From the Stieltjes transform to the spectrum** (Krzakala–Zdeborová, Exercise 3.1): away
from the atom at `0`, `π⁻¹ Im S (x + i ε)` tends to the Marchenko–Pastur density. -/
theorem tendsto_inv_pi_mul_im_resolventTransform_marchenkoPastur (hα : 0 < α) {x : ℝ}
    (hx : x ≠ 0) :
    Tendsto (fun ε : ℝ≥0 => π⁻¹ *
        (resolventTransform (A := ℂ) (marchenkoPastur α) ((x : ℂ) + ε * I)).im) (𝓝[≠] 0)
      (𝓝 (√(((1 + √α) ^ 2 - x) * (x - (1 - √α) ^ 2)) / (2 * π * α * x))) := by
  set d : ℝ → ℝ := fun y =>
    √(((1 + √α) ^ 2 - y) * (y - (1 - √α) ^ 2)) / (2 * π * α * y) with hd
  have hdi : Integrable d := by
    have h := integral_density_smul (E := ℝ) hα fun _ => 1
    simp only [smul_eq_mul, mul_one] at h
    refine Integrable.of_integral_ne_zero ?_
    rw [hd, h, integral_semicircle_div_affine hα]
    exact (lt_min one_pos (inv_pos.2 hα)).ne'
  have hcont : ContinuousAt d x := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    exact mul_ne_zero (by positivity) hx
  have h := tendsto_im_resolventTransform_withDensity hdi (density_nonneg hα.le) hcont
  -- the atom does not contribute
  set c : ℝ := (ENNReal.ofReal (1 - α⁻¹)).toReal with hc
  have hatom : Tendsto (fun ε : ℝ≥0 => π⁻¹ * (c * (resolvent ((x : ℂ) + ε * I) (0 : ℝ)).im))
      (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Tendsto (fun ε : ℝ≥0 => (ε : ℝ) * ((0 - x) ^ 2 + (ε : ℝ) ^ 2)⁻¹) (𝓝[≠] 0)
        (𝓝 (0 * ((0 - x) ^ 2 + 0 ^ 2)⁻¹)) := by
      have hε : Tendsto (fun ε : ℝ≥0 => (ε : ℝ)) (𝓝[≠] 0) (𝓝 0) := by
        simpa using (NNReal.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds
      refine hε.mul ((tendsto_const_nhds.add (hε.pow 2)).inv₀ ?_)
      simpa using hx
    rw [zero_mul] at h0
    have h1 := (h0.const_mul c).const_mul π⁻¹
    rw [mul_zero, mul_zero] at h1
    exact h1.congr fun ε => by rw [im_resolvent_eq]
  have hsum := hatom.add h
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hz : ((x : ℂ) + ε * I).im ≠ 0 := by
    simpa using NNReal.coe_ne_zero.2 hε
  have hfin : IsFiniteMeasure (volume.withDensity fun y => ENNReal.ofReal (d y)) :=
    isFiniteMeasure_withDensity_ofReal hdi.hasFiniteIntegral
  have hres : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ],
      Integrable (resolvent ((x : ℂ) + ε * I) : ℝ → ℂ) μ := fun μ _ => by
    refine integrable_resolvent ?_
    rintro ⟨y, -, hy⟩
    exact hz (by rw [← hy]; exact ofReal_im y)
  have hsplit : resolventTransform (A := ℂ) (marchenkoPastur α) ((x : ℂ) + ε * I) =
      (c : ℂ) * resolvent ((x : ℂ) + ε * I) (0 : ℝ) +
        resolventTransform (A := ℂ) (volume.withDensity fun y => ENNReal.ofReal (d y))
          ((x : ℂ) + ε * I) := by
    rw [resolventTransform_def, resolventTransform_def]
    dsimp only
    rw [marchenkoPastur, integral_add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top) (hres _),
      integral_smul_measure, integral_dirac, real_smul]
  rw [hsplit, add_im, im_ofReal_mul]
  ring

/-- **Stability of the Marchenko–Pastur equation**: an approximate solution `S` of
`S = -1 / (α z S + z + α - 1)` with `Im (z S) ≥ 0` is close to the Stieltjes transform of the
law. The substitution `P = √α (z S + 1)` turns it into the semicircle equation. -/
theorem norm_sub_le_mul_norm_add_inv_marchenkoPastur (hα : 0 < α) {z p S : ℂ} (hz : 0 < z.im)
    (hp : p ^ 2 + (z - 1 - α) / (√α : ℝ) * p + 1 = 0) (hpim : 0 < p.im)
    (hS : 0 ≤ (z * S).im) :
    ‖S - (p / (√α : ℝ) - 1) / z‖ ≤
      (1 + ‖p‖ / (-(p⁻¹).im)) * (1 + α / z.im) * ‖S + (α * z * S + z + α - 1)⁻¹‖ := by
  have ha : 0 < √α := Real.sqrt_pos.2 hα
  set a : ℂ := ((√α : ℝ) : ℂ) with haa
  have haC : a ≠ 0 := ofReal_ne_zero.2 ha.ne'
  have hsq : a ^ 2 = α := by rw [haa, ← ofReal_pow, Real.sq_sqrt hα.le]
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  set w : ℂ := (z - 1 - α) / a with hw
  set P : ℂ := a * (z * S + 1) with hP
  set D : ℂ := α * z * S + z + α - 1 with hD
  set e : ℂ := S + D⁻¹ with he
  have hPim : 0 ≤ P.im := by
    rw [hP, haa, im_ofReal_mul, add_im, one_im, add_zero]
    exact mul_nonneg ha.le hS
  have hwim : w.im = z.im / √α := by
    rw [hw, haa, div_ofReal_im, sub_im, sub_im, one_im, ofReal_im, sub_zero, sub_zero]
  have hwim0 : 0 < w.im := hwim ▸ div_pos hz ha
  have hD0 : D ≠ 0 := fun h => by
    have h1 : D.im = z.im + α * (z * S).im := by
      rw [hD, mul_assoc]
      simp only [sub_im, add_im, one_im, ofReal_im, sub_zero, add_zero, im_ofReal_mul]
      ring
    rw [h, zero_im] at h1
    linarith [mul_nonneg hα.le hS]
  have hwP : w.im ≤ ‖w + P‖ := by
    refine le_trans ?_ (abs_im_le_norm _)
    rw [add_im]
    exact (le_add_of_nonneg_right hPim).trans (le_abs_self _)
  have hwP0 : w + P ≠ 0 := norm_pos_iff.1 (hwim0.trans_le hwP)
  have hDwP : D = a * (w + P + a) := by
    rw [hD, hw, hP, ← hsq]
    field_simp
    ring
  have hPeq : P + (w + P)⁻¹ = z * a * e * (1 + a / (w + P)) := by
    have h1 : P ^ 2 + w * P + 1 = z * D * e := by
      rw [he, mul_add, mul_assoc z D, mul_assoc z D, mul_inv_cancel₀ hD0, hD, hw, hP, ← hsq]
      field_simp
      ring
    rw [show P + (w + P)⁻¹ = (P ^ 2 + w * P + 1) / (w + P) by field_simp; ring, h1, hDwP]
    field_simp
  have hstab := Complex.norm_sub_le_mul_norm_add_neg_inv_add (z := w) (p := p) (s := P) hp hwim0
    hpim hPim
  have hC : 0 ≤ 1 + ‖p‖ / (-(p⁻¹).im) := by
    have hp0 : p ≠ 0 := fun h => by simp [h] at hp
    have : 0 < -(p⁻¹).im := by
      rw [inv_im, neg_div, neg_neg]
      exact div_pos hpim (normSq_pos.2 hp0)
    positivity
  have hnorm : ‖P + (w + P)⁻¹‖ ≤ ‖z‖ * √α * ‖e‖ * (1 + α / z.im) := by
    have hna : ‖a‖ = √α := by rw [haa, norm_real, Real.norm_of_nonneg ha.le]
    rw [hPeq, norm_mul, norm_mul, norm_mul, hna]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
    rw [norm_one, norm_div, hna]
    refine add_le_add le_rfl ((div_le_div_of_nonneg_left ha.le hwim0 hwP).trans_eq ?_)
    rw [hwim, div_div_eq_mul_div, Real.mul_self_sqrt hα.le]
  have hdiff : S - (p / a - 1) / z = (P - p) / (a * z) := by
    rw [hP]
    field_simp
    ring
  rw [hdiff, norm_div, norm_mul, haa, norm_real, Real.norm_of_nonneg ha.le,
    div_le_iff₀ (mul_pos ha (norm_pos_iff.2 hz0))]
  refine hstab.trans ((mul_le_mul_of_nonneg_left hnorm hC).trans_eq ?_)
  ring

end ProbabilityTheory
