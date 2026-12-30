/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Affine
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExpGrowth
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.GaussianStepAssociation
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.GaussianStepConvexity
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MomentHolder
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp
import TauCeti.Probability.Distributions.Gaussian.Basic
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth

/-!
# Association of two convex functions of the slope in a tilted Gaussian step

Let `𝔼` be the mean for a standard Gaussian `y` tilted by `exp (t U(x + s y))`, with `0 ≤ t` and
`0 < U''`. This file writes the law of `x + s y` with a density and applies
`MeasureTheory.integral_add_covariance_mul_le` to it.

## Main results

* `ProbabilityTheory.exists_density_tilted_comp_add_mul_gaussianReal`: the density of the law after
  the step, and its derivative.
* `ProbabilityTheory.integral_tilted_add_covariance_mul_le`: the association inequality.

## References

* D. Panchenko, *On the Parisi formula for the free energy in the Sherrington-Kirkpatrick model*,
  for the tilted Gaussian steps of the recursion. The inequality was found for this library.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {U F H a b : ℝ → ℝ} {t s x C D D₂ L : ℝ}

/-- **The density after a tilted Gaussian step.** For a differentiable Lipschitz function `U` and
`s ≠ 0`, the law of `x + s y`, for a standard Gaussian `y` tilted by `exp (t U(x + s y))`, has a
positive density `ρ` with `ρ' = (t U'(z) - z / s ^ 2 + x / s ^ 2) ρ` and a finite second moment. -/
theorem exists_density_tilted_comp_add_mul_gaussianReal (hU : Differentiable ℝ U)
    (hD : ∀ x, |deriv U x| ≤ D) (t x : ℝ) (hs : s ≠ 0) :
    ∃ ρ : ℝ → ℝ, Integrable ρ ∧ ∫ z, ρ z = 1 ∧ (∀ z, 0 < ρ z) ∧
      (∀ z, HasDerivAt ρ ((t * deriv U z - (s ^ 2)⁻¹ * z + x / s ^ 2) * ρ z) z) ∧
      (Integrable fun z => z ^ 2 * ρ z) ∧
      ∀ G : ℝ → ℝ, ∫ y, G (x + s * y) ∂(gaussianReal 0 1).tilted (fun y => t * U (x + s * y)) =
        ∫ z, G z * ρ z := by
  have hL := hU.lipschitzWith_of_abs_deriv_le hD
  have hUm := hL.continuous.measurable
  have hi (r : ℝ) : Integrable (fun y => Real.exp (r * U (x + s * y))) (gaussianReal 0 1) :=
    integrable_exp_mul_comp_gaussianReal_of_isBigO hUm hL.isBigO_one_add_abs r x s
  set Z := ∫ y, Real.exp (t * U (x + s * y)) ∂gaussianReal 0 1
  have hZ : 0 < Z := integral_exp_pos (hi t)
  let v : NNReal := .mk (s ^ 2) (sq_nonneg s)
  have hv : v ≠ 0 := fun h => pow_ne_zero 2 hs (congrArg NNReal.toReal h)
  have hvs : (v : ℝ) = s ^ 2 := rfl
  have hemb := measurableEmbedding_const_add_const_mul hs x
  have hmap : (gaussianReal 0 1).map (fun y => x + s * y) = gaussianReal x v := by
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul, mul_zero, add_zero, mul_one]
  let ρ : ℝ → ℝ := fun z => gaussianPDFReal x v z * (Real.exp (t * U z) / Z)
  have hG (G : ℝ → ℝ) : ∫ y, G (x + s * y) ∂(gaussianReal 0 1).tilted
      (fun y => t * U (x + s * y)) = ∫ z, G z * ρ z := by
    rw [integral_tilted, ← hemb.integral_map fun z => (Real.exp (t * U z) / Z) • G z, hmap,
      integral_gaussianReal_eq_integral_smul hv]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [smul_eq_mul, ρ]
    ring
  have hGi (G : ℝ → ℝ) (h : Integrable (fun y => G (x + s * y) * Real.exp (t * U (x + s * y)))
      (gaussianReal 0 1)) : Integrable fun z => G z * ρ z := by
    have h1 : Integrable (fun z => G z * Real.exp (t * U z)) (gaussianReal x v) := by
      rw [← hmap, hemb.integrable_map_iff]
      exact h
    rw [gaussianReal_of_var_ne_zero _ hv, gaussianPDF_def,
      integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)] at h1
    refine (h1.div_const Z).congr (ae_of_all _ fun z => ?_)
    simp only [smul_eq_mul, ρ, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg x v z)]
    ring
  have := isProbabilityMeasure_tilted (hi t)
  refine ⟨ρ, ?_, ?_, fun z => ?_, fun z => ?_, ?_, hG⟩
  · simpa using hGi (fun _ => 1) (by simpa using hi t)
  · simpa using (hG fun _ => 1).symm
  · have := gaussianPDFReal_pos x v z hv
    positivity
  · have h := (TauCeti.Probability.hasDerivAt_gaussianPDFReal x v z).mul
      ((((hU z).hasDerivAt.const_mul t).exp).div_const Z)
    refine h.congr_deriv ?_
    simp only [ρ, hvs]
    ring
  · have h1 : MemLp (fun y : ℝ => x + s * y) (2 * 2 : ℕ) (gaussianReal 0 1) :=
      (memLp_const x).add ((memLp_id_gaussianReal _).const_mul s)
    have h2 : MemLp (fun y => Real.exp (t * U (x + s * y))) 2 (gaussianReal 0 1) := by
      refine (memLp_two_iff_integrable_sq
        (by fun_prop : Measurable _).aestronglyMeasurable).2 ((hi (2 * t)).congr ?_)
      refine ae_of_all _ fun y => ?_
      simp only [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_assoc]
    refine hGi (· ^ 2) ((h2.integrable_mul_pow 2 h1).congr (ae_of_all _ fun y => mul_comm _ _))

/-- **Two convex functions of the slope are positively associated in a tilted Gaussian step.** Let
`F' = a U''` and `H' = b U''` with nondecreasing `a` and `b`. Then
`Q(F, U') Q(U', H) ≤ Q(U', U') Q(F, H)`, where `Q(F, H) = 𝔼 (a b U'') + t Cov(F, H)`. -/
theorem integral_tilted_add_covariance_mul_le (hU : Differentiable ℝ U)
    (hD : ∀ x, |deriv U x| ≤ D) (hU' : Differentiable ℝ (deriv U))
    (h2 : ∀ x, 0 < deriv (deriv U) x) (hD₂ : ∀ x, deriv (deriv U) x ≤ D₂) (ht : 0 ≤ t)
    (hF : ∀ z, HasDerivAt F (a z * deriv (deriv U) z) z)
    (hH : ∀ z, HasDerivAt H (b z * deriv (deriv U) z) z) (ha : Monotone a) (hb : Monotone b)
    (hbc : Continuous b) (haL : ∀ z, |a z| ≤ L) (hbL : ∀ z, |b z| ≤ L) (hFC : ∀ z, |F z| ≤ C)
    (hHC : ∀ z, |H z| ≤ C) {ν : Measure ℝ}
    (hν : ν = (gaussianReal 0 1).tilted fun y => t * U (x + s * y)) :
    ((∫ y, a (x + s * y) * deriv (deriv U) (x + s * y) ∂ν) +
        t * ((∫ y, F (x + s * y) * deriv U (x + s * y) ∂ν) -
          (∫ y, F (x + s * y) ∂ν) * ∫ y, deriv U (x + s * y) ∂ν)) *
      ((∫ y, b (x + s * y) * deriv (deriv U) (x + s * y) ∂ν) +
        t * ((∫ y, deriv U (x + s * y) * H (x + s * y) ∂ν) -
          (∫ y, deriv U (x + s * y) ∂ν) * ∫ y, H (x + s * y) ∂ν)) ≤
    ((∫ y, deriv (deriv U) (x + s * y) ∂ν) +
        t * ((∫ y, deriv U (x + s * y) * deriv U (x + s * y) ∂ν) -
          (∫ y, deriv U (x + s * y) ∂ν) * ∫ y, deriv U (x + s * y) ∂ν)) *
      ((∫ y, a (x + s * y) * deriv (deriv U) (x + s * y) * b (x + s * y) ∂ν) +
        t * ((∫ y, F (x + s * y) * H (x + s * y) ∂ν) -
          (∫ y, F (x + s * y) ∂ν) * ∫ y, H (x + s * y) ∂ν)) := by
  rcases eq_or_ne s 0 with rfl | hs
  · have : IsProbabilityMeasure ν := by
      rw [hν]
      exact isProbabilityMeasure_tilted (by simp)
    simp only [zero_mul, add_zero, integral_const, probReal_univ, one_smul]
    exact (by ring : _ = _).le
  obtain ⟨ρ, h1, h3, h4, h5, h6, h7⟩ :=
    exists_density_tilted_comp_add_mul_gaussianReal hU hD t x hs
  have e (G : ℝ → ℝ) : ∫ y, G (x + s * y) ∂ν = ∫ z, G z * ρ z := by rw [hν, h7]
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (haL 0)
  have hw (z : ℝ) : |deriv (deriv U) z| ≤ D₂ := (abs_of_pos (h2 z)).trans_le (hD₂ z)
  have hD0 : 0 ≤ D₂ := (abs_nonneg _).trans (hw 0)
  have hb1 {G : ℝ → ℝ} (hG : ∀ z, |G z| ≤ L) (z : ℝ) : |G z * deriv (deriv U) z| ≤ L * D₂ :=
    abs_mul_le_mul_of_abs_le (hG z) (hw z)
  have hi : Integrable fun z => a z * deriv (deriv U) z * b z * ρ z := by
    have := ha.measurable
    have := hb.measurable
    refine h1.bdd_mul (c := L * D₂ * L) (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hb1 haL z) (hbL z) (abs_nonneg _) (by positivity)
  have h := integral_add_covariance_mul_le (C := max C D) (L := max D₂ (L * D₂)) h1 h3 h4 h5 ht
    (by positivity) h6 (fun z => (hU' z).hasDerivAt) h2 hF hH ha hb hbc
    (fun z => (hD z).trans (le_max_right _ _)) (fun z => (hFC z).trans (le_max_left _ _))
    (fun z => (hHC z).trans (le_max_left _ _)) (fun z => (hw z).trans (le_max_left _ _))
    (fun z => (hb1 haL z).trans (le_max_right _ _))
    (fun z => (hb1 hbL z).trans (le_max_right _ _)) hi
  simp only [e fun z => a z * deriv (deriv U) z, e fun z => F z * deriv U z, e F, e (deriv U),
    e fun z => b z * deriv (deriv U) z, e fun z => deriv U z * H z, e H, e (deriv (deriv U)),
    e fun z => deriv U z * deriv U z, e fun z => a z * deriv (deriv U) z * b z,
    e fun z => F z * H z]
  exact h

end ProbabilityTheory
