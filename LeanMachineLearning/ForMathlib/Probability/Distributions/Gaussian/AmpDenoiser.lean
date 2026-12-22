/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IMMSE
public import LeanMachineLearning.ForMathlib.Probability.Moments.FluctuationDissipation

/-!
# The denoiser of approximate message passing

This file formalizes the denoising function of Krzakala--Zdeborová, Section 9.3, Eqs. (9.31) and
(9.33). For a prior `μ` on `ℝ` carried by `[-R, R]`,
`η(A, B) = ∫ x e^{-A x² / 2 + B x} dμ / ∫ e^{-A x² / 2 + B x} dμ`, the mean of `μ` tilted by
`x ↦ B x - A x² / 2`. It is the posterior mean of the scalar Gaussian channel of Chapter 7 at
`A = lam` and `B = √lam * y` (`denoiser_sqrt_mul_eq_postMean`), but is defined for all real
`A` and `B`.

## Main definitions

* `η[μ, A, B]` (scoped notation in `ProbabilityTheory`): the denoiser

## Main results

* `ProbabilityTheory.abs_denoiser_le`: `|η(A, B)| ≤ R`.
* `ProbabilityTheory.hasDerivAt_denoiser_right`: `∂_B η(A, B) = ⟨x²⟩ - ⟨x⟩²` (9.33).
* `ProbabilityTheory.monotone_denoiser_right`,
  `ProbabilityTheory.lipschitzWith_denoiser_right`: `η(A, ·)` is nondecreasing and
  `R²`-Lipschitz.

## References

* F. Krzakala and L. Zdeborová, *Statistical physics of inference*, Chapter 9, Section 9.3.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Topology Set

namespace ProbabilityTheory

/-- `η[μ, A, B]` is **the denoiser of AMP** (Eq. (9.31)): the mean of the prior `μ` tilted by
`x ↦ B x - A x² / 2`. -/
scoped notation "η[" μ ", " A ", " B "]" =>
  ∫ x, x ∂MeasureTheory.Measure.tilted μ (fun x => B * x - A * x ^ 2 / 2)

/-- The denoiser at `(lam, √lam * y)` is the posterior mean of the scalar Gaussian channel. -/
theorem denoiser_sqrt_mul_eq_postMean (μ : Measure ℝ) (lam y : ℝ) :
    η[μ, lam, (√lam * y)] = postMean[μ, lam, y] := by
  congr 2
  funext x
  ring

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {R : ℝ}

theorem isProbabilityMeasure_tilted_denoiser (hμ : ∀ᵐ x ∂μ, |x| ≤ R) (A B : ℝ) :
    IsProbabilityMeasure (μ.tilted fun x => B * x - A * x ^ 2 / 2) :=
  isProbabilityMeasure_tilted_of_ae_le (C := |B| * R + |A| * R ^ 2 / 2) (by fun_prop)
    (hμ.mono fun x hx => by
      refine (le_abs_self _).trans ?_
      calc |B * x - A * x ^ 2 / 2| ≤ |B * x| + |A * x ^ 2 / 2| := abs_sub _ _
        _ ≤ |B| * R + |A| * R ^ 2 / 2 := by
          rw [abs_mul, abs_div, abs_mul, abs_pow, abs_two]
          gcongr)

theorem abs_denoiser_le (hμ : ∀ᵐ x ∂μ, |x| ≤ R) (A B : ℝ) : |η[μ, A, B]| ≤ R := by
  have := isProbabilityMeasure_tilted_denoiser hμ A B
  have h := norm_integral_le_of_norm_le_const (μ := μ.tilted fun x => B * x - A * x ^ 2 / 2)
    (f := fun x => x) (C := R)
    (hμ.filter_mono (tilted_absolutelyContinuous μ _).ae_le |>.mono fun x hx => by simpa using hx)
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h

/-- **The derivative of the denoiser in its field argument is the posterior variance** (Eq. (9.33)):
`∂_B η(A, B) = ⟨x²⟩ - ⟨x⟩²`. -/
theorem hasDerivAt_denoiser_right (hμ : ∀ᵐ x ∂μ, |x| ≤ R) (A B : ℝ) :
    HasDerivAt (fun B => η[μ, A, B]) (variance id (μ.tilted fun x => B * x - A * x ^ 2 / 2)) B := by
  set ν : Measure ℝ := μ.tilted fun x => 0 * x - A * x ^ 2 / 2 with hν
  have hint : Integrable (fun x => exp (0 * x - A * x ^ 2 / 2)) μ :=
    integrable_exp_of_ae_le (by fun_prop) (C := |A| * R ^ 2 / 2) (hμ.mono fun x hx => by
      calc 0 * x - A * x ^ 2 / 2 ≤ |A * x ^ 2 / 2| := by simpa using neg_le_abs (A * x ^ 2 / 2)
        _ ≤ |A| * R ^ 2 / 2 := by
          rw [abs_div, abs_mul, abs_pow, abs_two]
          gcongr)
  have hνp := isProbabilityMeasure_tilted_denoiser hμ A 0
  have hνb : ∀ᵐ x ∂ν, |x| ≤ R := hμ.filter_mono (tilted_absolutelyContinuous μ _).ae_le
  have hshift : ∀ s : ℝ, μ.tilted (fun x => s * x - A * x ^ 2 / 2) = ν.tilted fun x => s * x := by
    intro s
    rw [hν, tilted_tilted hint]
    congr 1
    funext x
    simp only [Pi.add_apply]
    ring
  have hd := hasDerivAt_integral_tilted_mul_self (μ := ν) (X := id) (t := B)
    (by simp [integrableExpSet_eq_univ_of_ae_abs_le aestronglyMeasurable_id.aemeasurable hνb])
  have hfun : (fun s : ℝ => ∫ x, x ∂μ.tilted fun x => s * x - A * x ^ 2 / 2) =
      fun s => ∫ a, a ∂ν.tilted fun a => s * a := funext fun s => by rw [hshift s]
  rw [hfun, hshift B]
  exact hd

theorem variance_denoiser_mem_Icc (hμ : ∀ᵐ x ∂μ, |x| ≤ R) (A B : ℝ) :
    variance id (μ.tilted fun x => B * x - A * x ^ 2 / 2) ∈ Icc 0 (R ^ 2) :=
  haveI := isProbabilityMeasure_tilted_denoiser hμ A B
  variance_id_mem_Icc_of_ae_abs_le (hμ.filter_mono (tilted_absolutelyContinuous μ _).ae_le)

/-- The denoiser is nondecreasing in its field argument. -/
theorem monotone_denoiser_right (hμ : ∀ᵐ x ∂μ, |x| ≤ R) (A : ℝ) :
    Monotone fun B => η[μ, A, B] :=
  monotone_of_deriv_nonneg (fun B => (hasDerivAt_denoiser_right hμ A B).differentiableAt)
    fun B => by
      rw [(hasDerivAt_denoiser_right hμ A B).deriv]
      exact (variance_denoiser_mem_Icc hμ A B).1

/-- The denoiser is `R²`-Lipschitz in its field argument. -/
theorem lipschitzWith_denoiser_right (hμ : ∀ᵐ x ∂μ, |x| ≤ R) (A : ℝ) :
    LipschitzWith ⟨R ^ 2, sq_nonneg R⟩ fun B => η[μ, A, B] :=
  lipschitzWith_of_nnNorm_deriv_le (fun B => (hasDerivAt_denoiser_right hμ A B).differentiableAt)
    fun B => by
      rw [(hasDerivAt_denoiser_right hμ A B).deriv]
      have := variance_denoiser_mem_Icc hμ A B
      refine NNReal.coe_le_coe.1 ?_
      rw [coe_nnNorm, Real.norm_of_nonneg this.1]
      exact this.2

end ProbabilityTheory
