/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.StdGaussianRadial

/-!
# The density of a rescaled standard Gaussian

For `a > 0` the law of `g / √a`, with `g` a standard Gaussian of a finite-dimensional real inner
product space `E` of dimension `d`, has the Lebesgue density
`(a / (2 π)) ^ (d / 2) exp (-a ‖z‖² / 2)` (the Gaussian of variance `1 / a`).

* `ProbabilityTheory.map_inv_sqrt_smul_stdGaussian_eq_withDensity`.
-/

@[expose] public section

open MeasureTheory Module ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **A rescaled standard Gaussian has an explicit density:** for `a > 0`, the law of
`g / √a`, `g ∼ stdGaussian E`, has Lebesgue density `(a / (2 π)) ^ (d / 2) exp (-a ‖z‖² / 2)`. -/
theorem map_inv_sqrt_smul_stdGaussian_eq_withDensity {a : ℝ} (ha : 0 < a) :
    (stdGaussian E).map (fun g => (Real.sqrt a)⁻¹ • g) =
      (volume : Measure E).withDensity fun z => ENNReal.ofReal
        ((a / (2 * Real.pi)) ^ ((finrank ℝ E : ℝ) / 2) * Real.exp (-(a * ‖z‖ ^ 2 / 2))) := by
  set c : ℝ := (Real.sqrt a)⁻¹ with hc
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hc0 : 0 < c := inv_pos.2 hsa
  have hca : a * c ^ 2 = 1 := by
    rw [hc, inv_pow, Real.sq_sqrt ha.le]; field_simp
  set d : ℝ := (finrank ℝ E : ℝ) with hd
  have hcd : |(c ^ finrank ℝ E)⁻¹| = a ^ (d / 2) := by
    rw [abs_of_nonneg (by positivity), hc, inv_pow, inv_inv, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul ha.le, ← hd]
    ring_nf
  have hmeas : Measurable fun g : E => c • g := measurable_const_smul c
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  set ρ₁ : E → ℝ≥0∞ := fun x => ENNReal.ofReal
    ((2 * Real.pi) ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)) with hρ₁
  set ρ₂ : E → ℝ≥0∞ := fun z => ENNReal.ofReal
    ((a / (2 * Real.pi)) ^ (d / 2) * Real.exp (-(a * ‖z‖ ^ 2 / 2))) with hρ₂
  have hφc : Measurable fun z => φ (c • z) := hφ.comp hmeas
  rw [lintegral_map hφ hmeas, stdGaussian_eq_withDensity,
    lintegral_withDensity_eq_lintegral_mul (f := ρ₁) (g := fun z => φ (c • z)) _ (by fun_prop) hφc,
    lintegral_withDensity_eq_lintegral_mul (f := ρ₂) (g := φ) _ (by fun_prop) hφ]
  have hF : Measurable (ρ₂ * φ) := by fun_prop
  have h1 : ∫⁻ z, (ρ₂ * φ) (c • z) = ENNReal.ofReal (a ^ (d / 2)) * ∫⁻ w, (ρ₂ * φ) w := by
    have := Measure.map_addHaar_smul (volume : Measure E) hc0.ne'
    rw [← lintegral_map hF hmeas, this, lintegral_smul_measure, hcd]
    rfl
  have h2 : ∀ z, (ρ₂ * φ) (c • z) =
      ENNReal.ofReal (a ^ (d / 2)) * ((ρ₁ * fun z => φ (c • z)) z) := by
    intro z
    have hn : ‖c • z‖ ^ 2 = c ^ 2 * ‖z‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hc0.le, mul_pow]
    simp only [Pi.mul_apply, hρ₁, hρ₂, hn]
    have e1 : (a / (2 * Real.pi)) ^ (d / 2) = a ^ (d / 2) * (2 * Real.pi) ^ (-d / 2) := by
      rw [Real.div_rpow ha.le (by positivity), div_eq_mul_inv, neg_div,
        Real.rpow_neg (by positivity)]
    have e2 : -(a * (c ^ 2 * ‖z‖ ^ 2) / 2) = -‖z‖ ^ 2 / 2 := by
      linear_combination (-‖z‖ ^ 2 / 2) * hca
    rw [e1, e2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_assoc]
  simp_rw [h2] at h1
  rw [lintegral_const_mul _ (by fun_prop)] at h1
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 (by positivity)).ne'
    ENNReal.ofReal_ne_top).1 h1

end ProbabilityTheory
