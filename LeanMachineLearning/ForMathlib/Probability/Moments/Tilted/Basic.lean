/-
Copyright (c) 2026 The Tau Ceti contributors and LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, LML Contributors
-/
module

public import Mathlib.Probability.Moments.Tilted
public import TauCeti.Probability.Moments.Tilted.Basic

/-! # Generating functions under exponential tilting -/

@[expose] public section

open MeasureTheory Real

namespace ProbabilityTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {X : α → ℝ} {s t : ℝ}

/-- The MGF of a tilted law is the ratio of two partition integrals. The form with
an arbitrary base energy extends TauCeti's `mgf_tilted_mul` from
`TauCeti/Probability/Moments/Tilted.lean`. -/
theorem mgf_tilted (μ : Measure α) (ψ X : α → ℝ) (t : ℝ) :
    mgf X (μ.tilted ψ) t =
      (∫ a, exp (ψ a + t * X a) ∂μ) / ∫ a, exp (ψ a) ∂μ :=
  integral_exp_tilted ψ (fun a => t * X a)

/-- **The exponential moments of a measure with the density `exp ψ`** are those of `ψ + t X`. In
contrast to `cgf_tilted` the measure is not normalized, and no integrability is needed. -/
theorem integrable_exp_mul_withDensity_exp_iff {ψ : α → ℝ} (hψ : Measurable ψ) (X : α → ℝ) (t : ℝ) :
    Integrable (fun a => exp (t * X a)) (μ.withDensity fun a => ENNReal.ofReal (exp (ψ a))) ↔
      Integrable (fun a => exp (ψ a + t * X a)) μ := by
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop) (.of_forall fun _ => by simp)]
  simp only [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul, exp_add]

/-- The cumulant generating function of a measure with the density `exp ψ`. -/
theorem cgf_withDensity_exp {ψ : α → ℝ} (hψ : Measurable ψ) (X : α → ℝ) (t : ℝ) :
    cgf X (μ.withDensity fun a => ENNReal.ofReal (exp (ψ a))) t =
      log (∫ a, exp (ψ a + t * X a) ∂μ) := by
  rw [cgf, mgf, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ => by simp)]
  simp only [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul, exp_add]

/-- A measure with the density `exp ψ` with respect to a nonzero measure is not zero. -/
theorem neZero_withDensity_exp [NeZero μ] {ψ : α → ℝ} (hψ : Measurable ψ) :
    NeZero (μ.withDensity fun a => ENNReal.ofReal (exp (ψ a))) := by
  refine ⟨fun h => NeZero.ne μ ?_⟩
  rw [withDensity_eq_zero_iff (by fun_prop)] at h
  refine ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 (h.mono fun a ha => ?_))
  simp [(exp_pos (ψ a)).not_ge] at ha

/-- The CGF of a tilted law is the difference of the perturbed and base log partition integrals.
This is the arbitrary base-energy identity used in LML's proof of Talagrand (4.130), written
using the MGF ratio adapted from TauCeti in `mgf_tilted`. -/
theorem cgf_tilted [NeZero μ] {ψ : α → ℝ}
    (hψ : Integrable (fun a => exp (ψ a)) μ) (X : α → ℝ) (t : ℝ)
    (hψX : Integrable (fun a => exp (ψ a + t * X a)) μ) :
    cgf X (μ.tilted ψ) t =
      log (∫ a, exp (ψ a + t * X a) ∂μ) - log (∫ a, exp (ψ a) ∂μ) := by
  rw [cgf, mgf_tilted]
  exact log_div (integral_exp_pos hψX).ne' (integral_exp_pos hψ).ne'




end ProbabilityTheory
