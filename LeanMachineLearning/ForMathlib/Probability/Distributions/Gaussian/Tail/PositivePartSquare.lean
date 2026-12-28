/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.MillsRatio
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian

public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# The mean squared positive part of a Gaussian variable

For a standard Gaussian variable `Z` let `ψ(t, ρ) = 𝔼 (t + √ρ Z)₊²`. This file proves that `ψ` is
nondecreasing in the variance `ρ` and grows at most like `ρ`, and that it is continuous in `t` with
quadratic growth. The first lemmas treat `𝔼 (a + R Z)₊²` for a real number `R` of any sign. The file
also gives the upper bound `-x₊² / 2` for the logarithm of the Gaussian tail at
every point `x`.

## Main results

* `ProbabilityTheory.integral_max_add_sqrt_mul_sq_le_of_le`,
  `ProbabilityTheory.integral_max_add_sqrt_mul_sq_le_add`: `ψ(t, q) ≤ ψ(t, ρ) ≤ ψ(t, q) + (ρ - q)`
  for `q ≤ ρ`.
* `ProbabilityTheory.continuous_integral_max_add_mul_sq`: continuity in the mean and the standard
  deviation.
* `ProbabilityTheory.log_measureReal_gaussianReal_Ici_le`: `log ℙ (Z ≥ x) ≤ -x₊² / 2`.
-/

public section

open MeasureTheory Set

namespace ProbabilityTheory

local notation "γ" => gaussianReal 0 1

/-- The logarithm of the standard Gaussian tail at `x` is at most `-x₊² / 2`, for every `x`. -/
theorem log_measureReal_gaussianReal_Ici_le (x : ℝ) :
    Real.log (Measure.real γ (Ici x)) ≤ -(max x 0 ^ 2 / 2) := by
  rcases le_total x 0 with hx | hx
  · simpa [max_eq_right hx] using Real.log_nonpos measureReal_nonneg measureReal_le_one
  · rw [max_eq_left hx, Real.log_le_iff_le_exp (measureReal_gaussianReal_Ici_pos x)]
    simpa [neg_div] using measureReal_Ici_gaussianReal_le 1 hx

/-- The second moment of the positive part of `a + R z` does not depend on the sign of `R`. -/
theorem integral_max_add_neg_mul_sq_gaussianReal (a R : ℝ) :
    ∫ z, max (a + -R * z) 0 ^ 2 ∂gaussianReal 0 1 =
      ∫ z, max (a + R * z) 0 ^ 2 ∂gaussianReal 0 1 := by
  have h : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by simp
  conv_rhs => rw [← h, integral_map (by fun_prop) (by fun_prop)]
  simp

/-- The square of the positive part of an affine function of a standard Gaussian variable is
integrable. -/
theorem integrable_max_add_mul_sq_gaussianReal (a R : ℝ) :
    Integrable (fun z : ℝ => max (a + R * z) 0 ^ 2) (gaussianReal 0 1) := by
  have : MemLp (fun z : ℝ => a + R * z) 2 (gaussianReal 0 1) :=
    (memLp_const _).add ((memLp_id_gaussianReal 2).const_mul R)
  exact this.pos_part.integrable_sq

/-- The second moment of the positive part of a standard Gaussian variable is `1 / 2`. -/
theorem integral_max_sq_gaussianReal : ∫ z, max z 0 ^ 2 ∂gaussianReal 0 1 = 1 / 2 := by
  have h1 := integral_max_add_neg_mul_sq_gaussianReal 0 1
  have hint (a : ℝ) := integrable_max_add_mul_sq_gaussianReal 0 a
  have h2 : ∫ z, (max (0 + -1 * z) 0 ^ 2 + max (0 + 1 * z) 0 ^ 2) ∂gaussianReal 0 1 = 1 := by
    refine (integral_congr_ae (.of_forall fun z => ?_)).trans integral_sq_gaussianReal_zero_one
    rcases le_total z 0 with hz | hz <;> simp [hz]
  rw [integral_add (hint _) (hint _), h1] at h2
  simp only [zero_add, one_mul] at h2
  linarith

/-- For `R ≥ 0` and `d > 0`, `E (a + R z)₊² ≤ (1 + 1/d) a₊² + (1 + d) R² / 2`. Only the positive
part of `a` occurs, so very negative values of `a` cost nothing. -/
theorem integral_max_add_mul_sq_gaussianReal_le (a : ℝ) {R d : ℝ} (hR : 0 ≤ R) (hd : 0 < d) :
    ∫ z, max (a + R * z) 0 ^ 2 ∂gaussianReal 0 1 ≤
      (1 + d⁻¹) * max a 0 ^ 2 + (1 + d) * R ^ 2 / 2 := by
  have hi : Integrable (fun z : ℝ => max z 0 ^ 2) (gaussianReal 0 1) := by
    simpa using integrable_max_add_mul_sq_gaussianReal 0 1
  have hle (z : ℝ) : max (a + R * z) 0 ^ 2 ≤
      (1 + d⁻¹) * max a 0 ^ 2 + (1 + d) * R ^ 2 * max z 0 ^ 2 := by
    set p := max z 0
    set b := max a 0
    have h1 : max (a + R * z) 0 ≤ b + R * p :=
      max_le (add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_left (le_max_left _ _) hR))
        (add_nonneg (le_max_right _ _) (mul_nonneg hR (le_max_right _ _)))
    refine (pow_le_pow_left₀ (le_max_right _ _) h1 2).trans ?_
    have h2 : (1 + d⁻¹) * b ^ 2 + (1 + d) * R ^ 2 * p ^ 2 - (b + R * p) ^ 2 =
        d⁻¹ * (b - d * (R * p)) ^ 2 := by
      field_simp
      ring
    linarith [mul_nonneg (inv_pos.2 hd).le (sq_nonneg (b - d * (R * p)))]
  refine (integral_mono (integrable_max_add_mul_sq_gaussianReal a R)
    ((integrable_const _).add (hi.const_mul _)) hle).trans_eq ?_
  rw [integral_add' (integrable_const _) (hi.const_mul _)]
  simp only [integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_max_sq_gaussianReal]
  ring

/-- The mean of `(a + R Z)₊²` is continuous in `a` and `R`. -/
theorem continuous_integral_max_add_mul_sq :
    Continuous fun p : ℝ × ℝ => ∫ z, max (p.1 + p.2 * z) 0 ^ 2 ∂γ := by
  refine continuous_integral_comp_add_smul_of_norm_le_pow (𝕜 := ℝ) (k := 2) (C := 1)
    (X := id) (f := fun x : ℝ => max x 0 ^ 2) (memLp_id_gaussianReal 2) (by fun_prop) fun x => ?_
  rw [one_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
  have h1 : max x 0 ≤ 1 + |x| := max_le (by linarith only [le_abs_self x]) (by positivity)
  exact pow_le_pow_left₀ (le_max_right _ _) h1 2

/-- A Gaussian perturbation of variance `b²` increases the mean of `x₊²`, by at most `b²`. -/
theorem max_sq_le_integral_max_add_mul_sq (x b : ℝ) :
    max x 0 ^ 2 ≤ ∫ z, max (x + b * z) 0 ^ 2 ∂γ ∧
      ∫ z, max (x + b * z) 0 ^ 2 ∂γ ≤ max x 0 ^ 2 + b ^ 2 := by
  have hz : Integrable (fun z : ℝ => z) γ := memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)
  have hz2 : Integrable (fun z : ℝ => z ^ 2) γ := (memLp_id_gaussianReal 2).integrable_sq
  have hl : Integrable (fun z => max x 0 ^ 2 + 2 * max x 0 * b * z) γ :=
    (integrable_const _).add (hz.const_mul _)
  have e1 : ∫ z, max x 0 ^ 2 + 2 * max x 0 * b * z ∂γ = max x 0 ^ 2 := by
    rw [integral_add (integrable_const _) (hz.const_mul _), integral_const_mul,
      integral_id_gaussianReal]
    simp
  have hle (z : ℝ) : max x 0 ^ 2 + 2 * max x 0 * b * z ≤ max (x + b * z) 0 ^ 2 ∧
      max (x + b * z) 0 ^ 2 ≤ max x 0 ^ 2 + 2 * max x 0 * b * z + b ^ 2 * z ^ 2 := by
    rcases le_total x 0 with hx | hx <;> rcases le_total (x + b * z) 0 with hy | hy <;>
      simp only [max_eq_left, max_eq_right, hx, hy] <;> constructor <;>
      nlinarith only [hx, hy, sq_nonneg (b * z), sq_nonneg (x + b * z), sq_nonneg x]
  constructor
  · rw [← e1]
    exact integral_mono hl (integrable_max_add_mul_sq_gaussianReal x b) fun z => (hle z).1
  · refine (integral_mono (integrable_max_add_mul_sq_gaussianReal x b)
      (hl.add (hz2.const_mul (b ^ 2))) fun z => (hle z).2).trans_eq ?_
    rw [integral_add' hl (hz2.const_mul _), e1, integral_const_mul,
      integral_sq_gaussianReal_zero_one, mul_one]

private theorem sq_sqrt_eq_max (x : ℝ) : √x ^ 2 = max x 0 := by
  rcases le_total x 0 with hx | hx
  · rw [Real.sqrt_eq_zero_of_nonpos hx, max_eq_right hx, zero_pow two_ne_zero]
  · rw [Real.sq_sqrt hx, max_eq_left hx]

/-- The mean of `(t + √ρ Z)₊²` splits along `ρ = q + (ρ - q)`. -/
private theorem exists_integral_integral_max_eq (t : ℝ) {q ρ : ℝ} (h : q ≤ ρ) :
    ∃ b : ℝ, b ^ 2 ≤ ρ - q ∧
      Integrable (fun y => ∫ z, max (t + √q * y + b * z) 0 ^ 2 ∂γ) γ ∧
      ∫ y, ∫ z, max (t + √q * y + b * z) 0 ^ 2 ∂γ ∂γ = ∫ y, max (t + √ρ * y) 0 ^ 2 ∂γ := by
  have hm : max q 0 ≤ max ρ 0 := max_le_max_right 0 h
  have hb : √(max ρ 0 - max q 0) ^ 2 = max ρ 0 - max q 0 := Real.sq_sqrt (sub_nonneg.2 hm)
  obtain ⟨h1, h2⟩ := integrable_and_integral_comp_add_mul_prod_gaussianReal
    (F := fun x => max x 0 ^ 2) (by fun_prop) (x := t) (a := √q) (b := √(max ρ 0 - max q 0))
    (c := √ρ) (by rw [sq_sqrt_eq_max, sq_sqrt_eq_max, hb]; ring)
    (integrable_max_add_mul_sq_gaussianReal t √ρ)
  refine ⟨_, ?_, h1.integral_prod_left, h2⟩
  rw [hb]
  rcases le_total q 0 with hq | hq <;> rcases le_total ρ 0 with hρ | hρ <;>
    simp only [max_eq_left, max_eq_right, hq, hρ] <;> linarith only [hq, hρ, h]

/-- **The mean of `(t + √ρ Z)₊²` is nondecreasing in the variance `ρ`.** -/
theorem integral_max_add_sqrt_mul_sq_le_of_le (t : ℝ) {q ρ : ℝ} (h : q ≤ ρ) :
    ∫ z, max (t + √q * z) 0 ^ 2 ∂γ ≤ ∫ z, max (t + √ρ * z) 0 ^ 2 ∂γ := by
  obtain ⟨b, -, hi, he⟩ := exists_integral_integral_max_eq t h
  rw [← he]
  exact integral_mono (integrable_max_add_mul_sq_gaussianReal t √q) hi fun y =>
    (max_sq_le_integral_max_add_mul_sq _ b).1

/-- **The mean of `(t + √ρ Z)₊²` grows at most like the variance `ρ`.** -/
theorem integral_max_add_sqrt_mul_sq_le_add (t : ℝ) {q ρ : ℝ} (h : q ≤ ρ) :
    ∫ z, max (t + √ρ * z) 0 ^ 2 ∂γ ≤ ∫ z, max (t + √q * z) 0 ^ 2 ∂γ + (ρ - q) := by
  obtain ⟨b, hb, hi, he⟩ := exists_integral_integral_max_eq t h
  have h1 := integrable_max_add_mul_sq_gaussianReal t √q
  rw [← he]
  refine (integral_mono hi (h1.add (integrable_const (b ^ 2))) fun y =>
    (max_sq_le_integral_max_add_mul_sq _ b).2).trans ?_
  rw [integral_add' h1 (integrable_const _), integral_const, probReal_univ, one_smul]
  exact add_le_add_right hb _

/-- A quadratic bound for the mean of `(t + √ρ Z)₊²`. -/
theorem integral_max_add_sqrt_mul_sq_le (t ρ : ℝ) :
    ∫ z, max (t + √ρ * z) 0 ^ 2 ∂γ ≤ max t 0 ^ 2 + max ρ 0 :=
  sq_sqrt_eq_max ρ ▸ (max_sq_le_integral_max_add_mul_sq t √ρ).2

end ProbabilityTheory
