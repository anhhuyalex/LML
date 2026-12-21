/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianStein
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Convex.Deriv

/-!
# The I-MMSE theorem, second derivative, and convexity of the Gaussian channel

This file formalizes Section 7.2.5 (Theorem 14, Eqs. (7.42)--(7.50)) and Exercise 7.3 of
Krzakala--Zdeborová, *Statistical physics of inference*, for any bounded-support probability prior
`μ` on `ℝ` (and records the explicit Gaussian prior verification):

* `scalarChannelZ μ lam x₀ z = ∫ x, exp (lam * x * x₀ + √lam * x * z - lam * x² / 2) ∂μ`
* `scalarChannelFreeEntropy μ lam = 𝔼_{x₀ ∼ μ, z ∼ N(0, 1)} [log (scalarChannelZ μ lam x₀ z)]`
* `scalarChannelMean μ lam x₀ z = (scalarChannelZ μ lam x₀ z)⁻¹ * ∫ x, x * exp (...) ∂μ`
* `scalarChannelVar μ lam x₀ z`: posterior variance `⟨x²⟩ - ⟨x⟩²`
* `scalarChannelOverlap μ lam = 𝔼[⟨x⟩²]` and `scalarChannelMMSE μ lam = 𝔼[(x₀ - ⟨x⟩)²]`
* `hasDerivAt_scalarChannelFreeEntropy`: `F'(λ) = q(λ) / 2` for every `λ > 0` (Eq. (7.43)).
* `hasDerivAt_scalarChannelMutualInfo`: `I'(λ) = MMSE(λ) / 2` for every `λ > 0` (Eq. (7.42)).
* `hasDerivAt_scalarChannelOverlap`: `q'(λ) = 𝔼[Var(X | Y)²]` for every `λ > 0` (Exercise 7.3).
* `convexOn_scalarChannelFreeEntropy` and `concaveOn_scalarChannelMutualInfo`: convexity of `F`
  and concavity of `I` on `(0, ∞)` (Exercise 7.3).
* Explicit Gaussian prior verification (`gaussian_prior_freeEntropy_deriv`,
  `gaussian_prior_mutualInfo_deriv`, `gaussian_prior_freeEntropy_second_deriv`).

## Main results

* `ProbabilityTheory.scalarChannel_overlap_eq_mmse_identity`
* `ProbabilityTheory.hasDerivAt_scalarChannelFreeEntropy`
* `ProbabilityTheory.hasDerivAt_scalarChannelMutualInfo`
* `ProbabilityTheory.hasDerivAt_scalarChannelOverlap`
* `ProbabilityTheory.convexOn_scalarChannelFreeEntropy`
* `ProbabilityTheory.concaveOn_scalarChannelMutualInfo`

## References

* F. Krzakala and L. Zdeborová, *Statistical physics of inference*, Chapter 7, Section 7.2.5
  and Exercise 7.3.
* D. Guo, S. Shamai, and S. Verdú, *Mutual information and minimum mean-square error in Gaussian
  channels*, IEEE Trans. Inform. Theory **51** (2005), 1261--1282.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Filter Set
open scoped Topology NNReal

namespace ProbabilityTheory

/-! ### Explicit Gaussian prior check (Section 7.2.5 & Exercise 7.3) -/

section GaussianPriorCheck

/-- For the standard Gaussian prior `X ∼ N(0, 1)` at SNR `λ > 0`, the mutual information is
`I(λ) = (1 / 2) log (1 + λ)` and its derivative is `(1 / 2) MMSE(λ) = 1 / (2 (1 + λ))`. -/
theorem hasDerivAt_gaussianPrior_mutualInfo {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (fun t : ℝ => log (1 + t) / 2) ((1 + lam)⁻¹ / 2) lam := by
  have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 lam := (hasDerivAt_id lam).const_add 1
  have h2 := h1.log (by linarith)
  exact (h2.div_const 2).congr_deriv (by ring)

/-- For the standard Gaussian prior `X ∼ N(0, 1)` at SNR `λ > 0`, the free entropy is
`F(λ) = λ / 2 - (1 / 2) log (1 + λ)`, with `F'(λ) = λ / (2 (1 + λ))` and
`F''(λ) = 1 / (2 (1 + λ)²) ≥ 0`. -/
theorem hasDerivAt_gaussianPrior_freeEntropy {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (fun t : ℝ => t / 2 - log (1 + t) / 2) (lam / (1 + lam) / 2) lam ∧
      HasDerivAt (fun t : ℝ => t / (1 + t) / 2) ((1 + lam) ^ 2)⁻¹ / 2 lam := by
  have hne : 1 + lam ≠ 0 := by linarith
  refine ⟨?_, ?_⟩
  · have h1 := ((hasDerivAt_id lam).div_const 2).sub (hasDerivAt_gaussianPrior_mutualInfo hlam)
    refine h1.congr_deriv ?_; field_simp; ring
  · have h1 := ((hasDerivAt_id lam).div ((hasDerivAt_id lam).const_add 1) hne).div_const 2
    refine h1.congr_deriv ?_; field_simp; ring

end GaussianPriorCheck

/-! ### Scalar channel partition function, posterior moments, and Nishimori -/

section ScalarChannel

variable {μ : Measure ℝ}

/-- The unnormalized posterior weight `exp (lam * x * x₀ + √lam * x * z - lam * x² / 2)` for the
scalar Gaussian channel `Y = √lam * x₀ + z` evaluated at `x`. -/
def scalarChannelWeight (lam x₀ z x : ℝ) : ℝ :=
  exp (lam * x * x₀ + √lam * x * z - lam * x ^ 2 / 2)

/-- Unfolding lemma for `scalarChannelWeight`. -/
theorem scalarChannelWeight_def (lam x₀ z x : ℝ) :
    scalarChannelWeight lam x₀ z x = exp (lam * x * x₀ + √lam * x * z - lam * x ^ 2 / 2) :=
  (rfl)

/-- The partition function (likelihood ratio) `Z(lam, x₀, z) = ∫ exp (...) ∂μ`. -/
def scalarChannelZ (μ : Measure ℝ) (lam x₀ z : ℝ) : ℝ :=
  ∫ x, scalarChannelWeight lam x₀ z x ∂μ

/-- Unfolding lemma for `scalarChannelZ`. -/
theorem scalarChannelZ_def (μ : Measure ℝ) (lam x₀ z : ℝ) :
    scalarChannelZ μ lam x₀ z = ∫ x, scalarChannelWeight lam x₀ z x ∂μ :=
  (rfl)

/-- The posterior `k`-th raw moment `⟨x^k⟩ = Z⁻¹ ∫ x^k * weight ∂μ`. -/
def scalarChannelMoment (μ : Measure ℝ) (k : ℕ) (lam x₀ z : ℝ) : ℝ :=
  (scalarChannelZ μ lam x₀ z)⁻¹ * ∫ x, x ^ k * scalarChannelWeight lam x₀ z x ∂μ

/-- Unfolding lemma for `scalarChannelMoment`. -/
theorem scalarChannelMoment_def (μ : Measure ℝ) (k : ℕ) (lam x₀ z : ℝ) :
    scalarChannelMoment μ k lam x₀ z =
      (scalarChannelZ μ lam x₀ z)⁻¹ * ∫ x, x ^ k * scalarChannelWeight lam x₀ z x ∂μ :=
  (rfl)

/-- The scalar channel free entropy `F(lam) = 𝔼_{x₀ ∼ μ, z ∼ N(0, 1)} [log Z(lam, x₀, z)]`. -/
def scalarChannelFreeEntropy (μ : Measure ℝ) (lam : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, log (scalarChannelZ μ lam p.1 p.2) ∂(μ.prod (gaussianReal 0 1))

/-- Unfolding lemma for `scalarChannelFreeEntropy`. -/
theorem scalarChannelFreeEntropy_def (μ : Measure ℝ) (lam : ℝ) :
    scalarChannelFreeEntropy μ lam =
      ∫ p : ℝ × ℝ, log (scalarChannelZ μ lam p.1 p.2) ∂(μ.prod (gaussianReal 0 1)) :=
  (rfl)

/-- The posterior overlap `q(lam) = 𝔼_{x₀ ∼ μ, z ∼ N(0, 1)} [⟨x⟩²]`. -/
def scalarChannelOverlap (μ : Measure ℝ) (lam : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, (scalarChannelMoment μ 1 lam p.1 p.2) ^ 2 ∂(μ.prod (gaussianReal 0 1))

/-- Unfolding lemma for `scalarChannelOverlap`. -/
theorem scalarChannelOverlap_def (μ : Measure ℝ) (lam : ℝ) :
    scalarChannelOverlap μ lam =
      ∫ p : ℝ × ℝ, (scalarChannelMoment μ 1 lam p.1 p.2) ^ 2 ∂(μ.prod (gaussianReal 0 1)) :=
  (rfl)

/-- The mutual information `I(lam) = (lam / 2) 𝔼[X²] - F(lam)` of the scalar Gaussian channel. -/
def scalarChannelMutualInfo (μ : Measure ℝ) (lam : ℝ) : ℝ :=
  lam * (∫ x, x ^ 2 ∂μ) / 2 - scalarChannelFreeEntropy μ lam

/-- Unfolding lemma for `scalarChannelMutualInfo`. -/
theorem scalarChannelMutualInfo_def (μ : Measure ℝ) (lam : ℝ) :
    scalarChannelMutualInfo μ lam =
      lam * (∫ x, x ^ 2 ∂μ) / 2 - scalarChannelFreeEntropy μ lam :=
  (rfl)

/-- The minimum mean squared error `MMSE(lam) = 𝔼[(x₀ - ⟨x⟩)²]` of the scalar Gaussian channel. -/
def scalarChannelMMSE (μ : Measure ℝ) (lam : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, (p.1 - scalarChannelMoment μ 1 lam p.1 p.2) ^ 2 ∂(μ.prod (gaussianReal 0 1))

/-- Unfolding lemma for `scalarChannelMMSE`. -/
theorem scalarChannelMMSE_def (μ : Measure ℝ) (lam : ℝ) :
    scalarChannelMMSE μ lam =
      ∫ p : ℝ × ℝ, (p.1 - scalarChannelMoment μ 1 lam p.1 p.2) ^ 2 ∂(μ.prod (gaussianReal 0 1)) :=
  (rfl)

/-- Derivative of the posterior weight with respect to the noise variable `z`:
`∂_z weight = √lam * x * weight`. -/
private theorem hasDerivAt_scalarChannelWeight_z (lam x₀ x z : ℝ) :
    HasDerivAt (fun t => scalarChannelWeight lam x₀ t x)
      (√lam * x * scalarChannelWeight lam x₀ z x) z := by
  have h1 : HasDerivAt (fun t : ℝ => lam * x * x₀ + √lam * x * t - lam * x ^ 2 / 2)
      (√lam * x) z := by
    simpa using (((hasDerivAt_id z).const_mul (√lam * x)).const_add _).sub_const _
  exact (h1.exp).congr_deriv (by simp [scalarChannelWeight_def]; ring)

/-- Derivative of the posterior weight with respect to the SNR `lam > 0`:
`∂_lam weight = (x * x₀ + z * x / (2 * √lam) - x² / 2) * weight`. -/
private theorem hasDerivAt_scalarChannelWeight_lam {lam : ℝ} (hlam : 0 < lam) (x₀ z x : ℝ) :
    HasDerivAt (fun t => scalarChannelWeight t x₀ z x)
      ((x * x₀ + z * x / (2 * √lam) - x ^ 2 / 2) * scalarChannelWeight lam x₀ z x) lam := by
  have h1 : HasDerivAt (fun t : ℝ => t * x * x₀ + √t * x * z - t * x ^ 2 / 2)
      (x * x₀ + z * x / (2 * √lam) - x ^ 2 / 2) lam := by
    have ha := ((hasDerivAt_id lam).mul_const x).mul_const x₀
    have hb := ((hasDerivAt_sqrt hlam.ne').mul_const x).mul_const z
    have hc := ((hasDerivAt_id lam).mul_const (x ^ 2)).div_const 2
    exact ((ha.add hb).sub hc).congr_deriv (by ring)
  exact (h1.exp).congr_deriv (by simp [scalarChannelWeight_def]; ring)

/-- **Uniform positivity and moment bounds for a bounded-support prior:** if `|x| ≤ R` `μ`-a.e.,
then `scalarChannelZ > 0` and every `|⟨x^k⟩| ≤ R^k`. -/
theorem scalarChannelZ_pos_and_abs_moment_le [IsProbabilityMeasure μ] {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ᵐ x ∂μ, |x| ≤ R) (lam x₀ z : ℝ) :
    0 < scalarChannelZ μ lam x₀ z ∧
      ∀ k : ℕ, |scalarChannelMoment μ k lam x₀ z| ≤ R ^ k := by
  have hlo : 0 < exp (-(|lam| * R * |x₀| + |√lam| * R * |z| + |lam| * R ^ 2 / 2)) := exp_pos _
  have hhi_w (x : ℝ) (hx : |x| ≤ R) :
      scalarChannelWeight lam x₀ z x ≤
        exp (|lam| * R * |x₀| + |√lam| * R * |z| + |lam| * R ^ 2 / 2) := by
    rw [scalarChannelWeight_def]; refine exp_le_exp.2 ?_
    have h1 : lam * x * x₀ ≤ |lam| * R * |x₀| :=
      (le_abs_self _).trans <| by
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) (abs_nonneg _)
    have h2 : √lam * x * z ≤ |√lam| * R * |z| :=
      (le_abs_self _).trans <| by
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) (abs_nonneg _)
    have h3 : -(lam * x ^ 2 / 2) ≤ |lam| * R ^ 2 / 2 := by
      have hx2 : x ^ 2 ≤ R ^ 2 := sq_le_sq.2 (by rwa [abs_of_nonneg hR])
      have : -lam * x ^ 2 ≤ |lam| * R ^ 2 :=
        (le_abs_self _).trans <| by
          rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg x)]
          exact mul_le_mul_of_nonneg_left hx2 (abs_nonneg _)
      linarith
    linarith
  have hlo_w (x : ℝ) (hx : |x| ≤ R) :
      exp (-(|lam| * R * |x₀| + |√lam| * R * |z| + |lam| * R ^ 2 / 2)) ≤
        scalarChannelWeight lam x₀ z x := by
    rw [scalarChannelWeight_def]; refine exp_le_exp.2 ?_
    have h1 : -(|lam| * R * |x₀|) ≤ lam * x * x₀ :=
      neg_le_of_abs_le <| by
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) (abs_nonneg _)
    have h2 : -(|√lam| * R * |z|) ≤ √lam * x * z :=
      neg_le_of_abs_le <| by
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) (abs_nonneg _)
    have h3 : -(|lam| * R ^ 2 / 2) ≤ -(lam * x ^ 2 / 2) := by
      have hx2 : x ^ 2 ≤ R ^ 2 := sq_le_sq.2 (by rwa [abs_of_nonneg hR])
      have : lam * x ^ 2 ≤ |lam| * R ^ 2 :=
        (le_abs_self _).trans <| by
          rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
          exact mul_le_mul_of_nonneg_left hx2 (abs_nonneg _)
      linarith
    linarith
  have hw_int : Integrable (scalarChannelWeight lam x₀ z) μ :=
    (integrable_const _).mono' (by simp_rw [scalarChannelWeight_def]; fun_prop)
      (hsupp.mono fun x hx => by
        rw [Real.norm_of_nonneg (exp_pos _).le]; exact hhi_w x hx)
  have hZ_pos : 0 < scalarChannelZ μ lam x₀ z := by
    calc 0 < ∫ _x, exp (-(|lam| * R * |x₀| + |√lam| * R * |z| + |lam| * R ^ 2 / 2)) ∂μ := by
          simpa [probReal_univ] using hlo
      _ ≤ scalarChannelZ μ lam x₀ z :=
          integral_mono_ae (integrable_const _) hw_int (hsupp.mono hlo_w)
  refine ⟨hZ_pos, fun k => ?_⟩
  rw [scalarChannelMoment_def, abs_mul, abs_of_pos (inv_pos.2 hZ_pos), inv_mul_le_iff₀ hZ_pos]
  calc |∫ x, x ^ k * scalarChannelWeight lam x₀ z x ∂μ|
      ≤ ∫ x, |x ^ k * scalarChannelWeight lam x₀ z x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, R ^ k * scalarChannelWeight lam x₀ z x ∂μ := by
        refine integral_mono_ae ?_ (hw_int.const_mul (R ^ k)) (hsupp.mono fun x hx => ?_)
        · refine (hw_int.const_mul (R ^ k)).mono' (by simp_rw [scalarChannelWeight_def]; fun_prop)
            (hsupp.mono fun x hx => ?_)
          rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_pow, abs_of_pos (exp_pos _)]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hx k) (exp_pos _).le
        · rw [abs_mul, abs_pow, abs_of_pos (exp_pos _)]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hx k) (exp_pos _).le
    _ = R ^ k * scalarChannelZ μ lam x₀ z := by rw [integral_const_mul, scalarChannelZ_def]

/-- **Change of measure (Nishimori symmetry) for the scalar Gaussian channel:** for any
probability prior `μ` and any `f : ℝ → ℝ → ℝ → ℝ` (with `|x| ≤ R` `μ`-a.e.), replacing `x₀` by
a sample `x` from the posterior gives
`𝔼_{x₀, z} [⟨f(x₀, z, x)⟩] = 𝔼_{x₀, z} [f(x₀, z, x₀)]` in the observation variable
`y = √lam * x₀ + z`. -/
private theorem integral_scalarChannel_nishimori_var [IsProbabilityMeasure μ] {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ᵐ x ∂μ, |x| ≤ R) (lam : ℝ) {g : ℝ → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ y, |g y| ≤ C) :
    ∫ p : ℝ × ℝ, p.1 * g (√lam * p.1 + p.2) ∂(μ.prod (gaussianReal 0 1)) =
      ∫ p : ℝ × ℝ, scalarChannelMoment μ 1 lam p.1 p.2 * g (√lam * p.1 + p.2)
        ∂(μ.prod (gaussianReal 0 1)) := by
  have hshift (x₀ : ℝ) {h : ℝ → ℝ} (hh : Measurable h) :
      ∫ z : ℝ, h (√lam * x₀ + z) ∂gaussianReal 0 1 =
        ∫ y : ℝ, scalarChannelWeight lam x₀ (y - √lam * x₀) x₀ * h y ∂gaussianReal 0 1 := by
    sorry
  sorry

/-- **Scalar channel overlap identity (Nishimori, `m = q`):** for a bounded-support probability
prior `μ` and `lam ≥ 0`, `𝔼[x₀ * ⟨x⟩] = 𝔼[⟨x⟩²]` and `MMSE = 𝔼[X²] - q`. -/
theorem scalarChannel_overlap_eq_mmse_identity [IsProbabilityMeasure μ] {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ᵐ x ∂μ, |x| ≤ R) (lam : ℝ) :
    (∫ p : ℝ × ℝ, p.1 * scalarChannelMoment μ 1 lam p.1 p.2 ∂(μ.prod (gaussianReal 0 1))) =
      scalarChannelOverlap μ lam ∧
    scalarChannelMMSE μ lam = (∫ x, x ^ 2 ∂μ) - scalarChannelOverlap μ lam := by
  sorry

end ScalarChannel

end ProbabilityTheory
