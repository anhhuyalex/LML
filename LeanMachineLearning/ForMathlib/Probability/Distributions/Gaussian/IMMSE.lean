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
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# The I-MMSE theorem, second derivative, and convexity of the Gaussian channel

This file formalizes Section 7.2.5 (Theorem 14, Eqs. (7.42)--(7.50)) and Exercise 7.3 of
Krzakala--Zdeborová, *Statistical physics of inference*, for any bounded-support probability prior
`μ` on `ℝ` (and records the explicit Gaussian prior verification):

* `scalarChannelZ μ lam x₀ z = ∫ x, exp (lam * x * x₀ + √lam * x * z - lam * x² / 2) ∂μ`
* `scalarChannelFreeEntropy μ lam = 𝔼_{x₀ ∼ μ, z ∼ N(0, 1)} [log (scalarChannelZ μ lam x₀ z)]`
* `scalarChannelMoment μ k lam x₀ z`: posterior `k`-th raw moment `⟨x^k⟩`
* `scalarChannelOverlap μ lam = 𝔼[⟨x⟩²]` and `scalarChannelMMSE μ lam = 𝔼[(x₀ - ⟨x⟩)²]`
* `hasDerivAt_scalarChannelFreeEntropy`: `F'(λ) = q(λ) / 2` for every `λ > 0` (Eq. (7.43)).
* `hasDerivAt_scalarChannelMutualInfo`: `I'(λ) = MMSE(λ) / 2` for every `λ > 0` (Eq. (7.42)).
* `hasDerivAt_scalarChannelOverlap`: `q'(λ) = 𝔼[Var(X | Y)²]` for every `λ > 0` (Exercise 7.3).
* `convexOn_scalarChannelFreeEntropy` and `concaveOn_scalarChannelMutualInfo`: convexity of `F`
  and concavity of `I` on `(0, ∞)` (Exercise 7.3).

## Main results

* `ProbabilityTheory.hasDerivAt_gaussianPrior_mutualInfo`
* `ProbabilityTheory.hasDerivAt_gaussianPrior_freeEntropy`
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

/-- The weight written as a function of the observation `y = √lam * x₀ + z` alone. -/
private def obsWeight (lam y x : ℝ) : ℝ :=
  exp (√lam * x * y - lam * x ^ 2 / 2)

private theorem scalarChannelWeight_eq_obsWeight {lam : ℝ} (hlam : 0 ≤ lam) (x₀ z x : ℝ) :
    scalarChannelWeight lam x₀ z x = obsWeight lam (√lam * x₀ + z) x := by
  simp only [scalarChannelWeight_def, obsWeight]
  congr 1
  have hsq : √lam * √lam = lam := mul_self_sqrt hlam
  calc lam * x * x₀ + √lam * x * z - lam * x ^ 2 / 2
      = (√lam * √lam) * x * x₀ + √lam * x * z - lam * x ^ 2 / 2 := by rw [hsq]
    _ = √lam * x * (√lam * x₀ + z) - lam * x ^ 2 / 2 := by ring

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

/-- Posterior partition function in the observation variable `y`. -/
private def obsZ (μ : Measure ℝ) (lam y : ℝ) : ℝ :=
  ∫ x, obsWeight lam y x ∂μ

/-- Posterior `k`-th raw moment in the observation variable `y`. -/
private def obsMoment (μ : Measure ℝ) (k : ℕ) (lam y : ℝ) : ℝ :=
  (obsZ μ lam y)⁻¹ * ∫ x, x ^ k * obsWeight lam y x ∂μ

private theorem scalarChannelZ_eq_obsZ {lam : ℝ} (hlam : 0 ≤ lam) (x₀ z : ℝ) :
    scalarChannelZ μ lam x₀ z = obsZ μ lam (√lam * x₀ + z) := by
  simp only [scalarChannelZ_def, obsZ, scalarChannelWeight_eq_obsWeight hlam]

private theorem scalarChannelMoment_eq_obsMoment {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) (x₀ z : ℝ) :
    scalarChannelMoment μ k lam x₀ z = obsMoment μ k lam (√lam * x₀ + z) := by
  simp only [scalarChannelMoment_def, obsMoment, scalarChannelZ_eq_obsZ hlam,
    scalarChannelWeight_eq_obsWeight hlam]

/-- Uniform weight bound on `|x| ≤ R`. -/
private theorem obsWeight_bounds {R lam y x : ℝ} (hR : 0 ≤ R) (hx : |x| ≤ R) :
    exp (-(|√lam| * R * |y| + |lam| * R ^ 2 / 2)) ≤ obsWeight lam y x ∧
      obsWeight lam y x ≤ exp (|√lam| * R * |y| + |lam| * R ^ 2 / 2) := by
  have h1 : |√lam * x * y| ≤ |√lam| * R * |y| := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) (abs_nonneg _)
  have h2 : |lam * x ^ 2 / 2| ≤ |lam| * R ^ 2 / 2 := by
    have hx2 : x ^ 2 ≤ R ^ 2 := sq_le_sq.2 (by rwa [abs_of_nonneg hR])
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg x), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [mul_le_mul_of_nonneg_left hx2 (abs_nonneg lam)]
  rw [obsWeight]
  exact ⟨exp_le_exp.2 (by linarith [(abs_le.1 h1).1, (abs_le.1 h2).2]),
    exp_le_exp.2 (by linarith [(abs_le.1 h1).2, (abs_le.1 h2).1])⟩

private theorem integrable_pow_mul_obsWeight [IsProbabilityMeasure μ] {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ᵐ x ∂μ, |x| ≤ R) (k : ℕ) (lam y : ℝ) :
    Integrable (fun x => x ^ k * obsWeight lam y x) μ := by
  refine (integrable_const (R ^ k * exp (|√lam| * R * |y| + |lam| * R ^ 2 / 2))).mono'
    (by simp_rw [obsWeight]; fun_prop) (hsupp.mono fun x hx => ?_)
  rw [norm_mul, Real.norm_eq_abs, abs_pow, Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg x) hx k) (obsWeight_bounds hR hx).2
    (exp_pos _).le (pow_nonneg hR k)

private theorem obsZ_pos_and_abs_moment_le [IsProbabilityMeasure μ] {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ᵐ x ∂μ, |x| ≤ R) (lam y : ℝ) :
    0 < obsZ μ lam y ∧ ∀ k : ℕ, |obsMoment μ k lam y| ≤ R ^ k := by
  have hw_int : Integrable (obsWeight lam y) μ := by
    simpa using integrable_pow_mul_obsWeight hR hsupp 0 lam y
  have hZ_pos : 0 < obsZ μ lam y := by
    calc 0 < ∫ _x, exp (-(|√lam| * R * |y| + |lam| * R ^ 2 / 2)) ∂μ := by
          simp [probReal_univ, exp_pos]
      _ ≤ obsZ μ lam y :=
          integral_mono_ae (integrable_const _) hw_int
            (hsupp.mono fun x hx => (obsWeight_bounds hR hx).1)
  refine ⟨hZ_pos, fun k => ?_⟩
  rw [obsMoment, abs_mul, abs_of_pos (inv_pos.2 hZ_pos), inv_mul_le_iff₀ hZ_pos]
  calc |∫ x, x ^ k * obsWeight lam y x ∂μ|
      ≤ ∫ x, |x ^ k * obsWeight lam y x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, R ^ k * obsWeight lam y x ∂μ := by
        refine integral_mono_ae (integrable_pow_mul_obsWeight hR hsupp k lam y).abs
          (hw_int.const_mul (R ^ k)) (hsupp.mono fun x hx => ?_)
        rw [abs_mul, abs_pow, abs_of_pos (exp_pos _)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hx k) (exp_pos _).le
    _ = R ^ k * obsZ μ lam y := by rw [integral_const_mul, obsZ]

/-- **Uniform positivity and moment bounds for a bounded-support prior:** if `|x| ≤ R` `μ`-a.e.
and `lam ≥ 0`, then `scalarChannelZ > 0` and every `|⟨x^k⟩| ≤ R^k`. -/
theorem scalarChannelZ_pos_and_abs_moment_le [IsProbabilityMeasure μ] {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ᵐ x ∂μ, |x| ≤ R) {lam : ℝ} (hlam : 0 ≤ lam) (x₀ z : ℝ) :
    0 < scalarChannelZ μ lam x₀ z ∧
      ∀ k : ℕ, |scalarChannelMoment μ k lam x₀ z| ≤ R ^ k := by
  simpa [scalarChannelZ_eq_obsZ hlam, scalarChannelMoment_eq_obsMoment hlam] using
    obsZ_pos_and_abs_moment_le hR hsupp lam (√lam * x₀ + z)

/-! ### Derivatives of `obsWeight`, `obsZ`, and `obsMoment` -/

private theorem hasDerivAt_obsWeight_y (lam x y : ℝ) :
    HasDerivAt (fun t => obsWeight lam t x) (√lam * x * obsWeight lam y x) y := by
  have h1 : HasDerivAt (fun t : ℝ => √lam * x * t - lam * x ^ 2 / 2) (√lam * x) y := by
    simpa using ((hasDerivAt_id y).const_mul (√lam * x)).sub_const _
  exact h1.exp.congr_deriv (by simp [obsWeight]; ring)

private theorem hasDerivAt_obsZ_y [IsProbabilityMeasure μ] {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ᵐ x ∂μ, |x| ≤ R) (lam y : ℝ) :
    HasDerivAt (fun t => obsZ μ lam t)
      (√lam * ∫ x, x * obsWeight lam y x ∂μ) y := by
  set B := |√lam| * R * exp (|√lam| * R * (|y| + 1) + |lam| * R ^ 2 / 2)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun t x => obsWeight lam t x)
    (F' := fun t x => √lam * x * obsWeight lam t x)
    (bound := fun _ => B) (Metric.ball_mem_nhds y one_pos)
    (.of_forall fun t => (by simp_rw [obsWeight]; fun_prop :
      Continuous fun x => obsWeight lam t x).aestronglyMeasurable)
    (by simpa using integrable_pow_mul_obsWeight hR hsupp 0 lam y)
    (by simp_rw [obsWeight]; fun_prop : Continuous fun x => √lam * x * obsWeight lam y x)
      |>.aestronglyMeasurable
    (hsupp.mono fun x hx t ht => by
      have ht' : |t| ≤ |y| + 1 := by
        have hd : |t - y| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
        linarith [abs_sub_abs_le_abs_sub t y]
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
        ((obsWeight_bounds hR hx).2.trans (exp_le_exp.2 (by
          have := mul_le_mul_of_nonneg_left ht' (mul_nonneg (abs_nonneg √lam) hR)
          linarith))) (exp_pos _).le (mul_nonneg (abs_nonneg _) hR))
    (integrable_const B)
    (.of_forall fun x t _ => hasDerivAt_obsWeight_y lam x t)
  exact h.2.congr_deriv (by simp_rw [mul_assoc, integral_const_mul])

private theorem hasDerivAt_integral_pow_obsWeight_y [IsProbabilityMeasure μ] {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ᵐ x ∂μ, |x| ≤ R) (k : ℕ) (lam y : ℝ) :
    HasDerivAt (fun t => ∫ x, x ^ k * obsWeight lam t x ∂μ)
      (√lam * ∫ x, x ^ (k + 1) * obsWeight lam y x ∂μ) y := by
  set B := |√lam| * R ^ (k + 1) * exp (|√lam| * R * (|y| + 1) + |lam| * R ^ 2 / 2)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun t x => x ^ k * obsWeight lam t x)
    (F' := fun t x => √lam * x ^ (k + 1) * obsWeight lam t x)
    (bound := fun _ => B) (Metric.ball_mem_nhds y one_pos)
    (.of_forall fun t => (by simp_rw [obsWeight]; fun_prop :
      Continuous fun x => x ^ k * obsWeight lam t x).aestronglyMeasurable)
    (integrable_pow_mul_obsWeight hR hsupp k lam y)
    (by simp_rw [obsWeight]; fun_prop :
      Continuous fun x => √lam * x ^ (k + 1) * obsWeight lam y x).aestronglyMeasurable
    (hsupp.mono fun x hx t ht => by
      have ht' : |t| ≤ |y| + 1 := by
        have hd : |t - y| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
        linarith [abs_sub_abs_le_abs_sub t y]
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow,
        Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx (k + 1))
        (abs_nonneg _))
        ((obsWeight_bounds hR hx).2.trans (exp_le_exp.2 (by
          have := mul_le_mul_of_nonneg_left ht' (mul_nonneg (abs_nonneg √lam) hR)
          linarith))) (exp_pos _).le (mul_nonneg (abs_nonneg _) (pow_nonneg hR (k + 1))))
    (integrable_const B)
    (.of_forall fun x t _ => ((hasDerivAt_obsWeight_y lam x t).const_mul (x ^ k)).congr_deriv
      (by ring))
  exact h.2.congr_deriv (by simp_rw [mul_assoc, integral_const_mul])

/-- Derivative of the posterior `k`-th moment in `y`:
`∂_y ⟨x^k⟩ = √lam * (⟨x^{k+1}⟩ - ⟨x^k⟩ * ⟨x⟩)`. -/
private theorem hasDerivAt_obsMoment_y [IsProbabilityMeasure μ] {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ᵐ x ∂μ, |x| ≤ R) (k : ℕ) (lam y : ℝ) :
    HasDerivAt (fun t => obsMoment μ k lam t)
      (√lam * (obsMoment μ (k + 1) lam y - obsMoment μ k lam y * obsMoment μ 1 lam y)) y := by
  have hZ := hasDerivAt_obsZ_y hR hsupp lam y
  have hZ_pos := (obsZ_pos_and_abs_moment_le hR hsupp lam y).1
  have hN := hasDerivAt_integral_pow_obsWeight_y hR hsupp k lam y
  have hdiv := hN.div hZ hZ_pos.ne'
  have hfn : (fun t => obsMoment μ k lam t) =
      fun t => (∫ x, x ^ k * obsWeight lam t x ∂μ) / obsZ μ lam t :=
    funext fun t => by simp [obsMoment, div_eq_inv_mul]
  rw [hfn]
  refine hdiv.congr_deriv ?_
  simp only [obsMoment, pow_one]
  field_simp [hZ_pos.ne']
  ring

private theorem hasDerivAt_scalarChannelWeight_lam {lam : ℝ} (hlam : 0 < lam) (x₀ z x : ℝ) :
    HasDerivAt (fun t => scalarChannelWeight t x₀ z x)
      ((x * x₀ + z * x / (2 * √lam) - x ^ 2 / 2) * scalarChannelWeight lam x₀ z x) lam := by
  have h1 : HasDerivAt (fun t : ℝ => t * x * x₀ + √t * x * z - t * x ^ 2 / 2)
      (x * x₀ + z * x / (2 * √lam) - x ^ 2 / 2) lam := by
    have ha := ((hasDerivAt_id lam).mul_const x).mul_const x₀
    have hb := ((hasDerivAt_sqrt hlam.ne').mul_const x).mul_const z
    have hc := ((hasDerivAt_id lam).mul_const (x ^ 2)).div_const 2
    exact ((ha.add hb).sub hc).congr_deriv (by ring)
  exact h1.exp.congr_deriv (by simp [scalarChannelWeight_def]; ring)

private theorem hasDerivAt_scalarChannelWeight_z (lam x₀ x z : ℝ) :
    HasDerivAt (fun t => scalarChannelWeight lam x₀ t x)
      (√lam * x * scalarChannelWeight lam x₀ z x) z := by
  have h1 : HasDerivAt (fun t : ℝ => lam * x * x₀ + √lam * x * t - lam * x ^ 2 / 2)
      (√lam * x) z := by
    simpa using (((hasDerivAt_id z).const_mul (√lam * x)).const_add _).sub_const _
  exact h1.exp.congr_deriv (by simp [scalarChannelWeight_def]; ring)

private theorem scalarChannelWeight_local_bound {R lam x₀ z t x : ℝ} (hR : 0 ≤ R) (hlam : 0 < lam)
    (hx : |x| ≤ R) (ht : |t - lam| ≤ lam / 2) :
    scalarChannelWeight t x₀ z x ≤
      exp (2 * lam * R * |x₀| + √(2 * lam) * R * |z| + lam * R ^ 2) := by
  have ht0 : 0 ≤ t := by linarith [(abs_le.1 ht).1]
  have ht2 : t ≤ 2 * lam := by linarith [(abs_le.1 ht).2]
  rw [scalarChannelWeight_eq_obsWeight ht0]
  have h1 := (obsWeight_bounds (lam := t) (y := √t * x₀ + z) hR hx).2
  refine h1.trans (exp_le_exp.2 ?_)
  have hs : |√t| ≤ √(2 * lam) := by
    rw [abs_of_nonneg (sqrt_nonneg t)]; exact sqrt_le_sqrt ht2
  have hy : |√t * x₀ + z| ≤ √(2 * lam) * |x₀| + |z| := by
    calc |√t * x₀ + z| ≤ |√t * x₀| + |z| := abs_add_le _ _
      _ = |√t| * |x₀| + |z| := by rw [abs_mul]
      _ ≤ √(2 * lam) * |x₀| + |z| := by gcongr
  have hmul : |√t| * R * |√t * x₀ + z| ≤
      √(2 * lam) * R * (√(2 * lam) * |x₀| + |z|) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hs hR) hy (abs_nonneg _) (by positivity)
  have hsq : √(2 * lam) * √(2 * lam) = 2 * lam := mul_self_sqrt (by linarith)
  have hterm1 : √(2 * lam) * R * (√(2 * lam) * |x₀| + |z|) =
      2 * lam * R * |x₀| + √(2 * lam) * R * |z| := by
    calc √(2 * lam) * R * (√(2 * lam) * |x₀| + |z|)
        = (√(2 * lam) * √(2 * lam)) * R * |x₀| + √(2 * lam) * R * |z| := by ring
      _ = _ := by rw [hsq]
  have hterm2 : |t| * R ^ 2 / 2 ≤ lam * R ^ 2 := by
    rw [abs_of_nonneg ht0]; nlinarith [sq_nonneg R]
  linarith

/-! ### Nishimori identity for observation-dependent functions -/

/-- The exact Gaussian density identity:
`φ(y - √lam * x₀) = φ(y) * obsWeight lam y x₀`. -/
private theorem gaussianPDFReal_sub_eq_mul_obsWeight {lam : ℝ} (hlam : 0 ≤ lam) (x₀ y : ℝ) :
    gaussianPDFReal 0 1 (y - √lam * x₀) =
      gaussianPDFReal 0 1 y * obsWeight lam y x₀ := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, obsWeight]
  rw [mul_assoc, ← exp_add]
  congr 2
  have hsq : √lam ^ 2 = lam := sq_sqrt hlam
  nlinarith [hsq]

/-- Helper: `𝔼_{z ∼ N(0, 1)} [f(√lam * x₀ + z)] = ∫ y, f y * obsWeight lam y x₀ ∂N(0, 1)`. -/
private theorem integral_comp_add_gaussianReal_eq_obsWeight {lam : ℝ} (hlam : 0 ≤ lam)
    (x₀ : ℝ) (f : ℝ → ℝ) :
    ∫ z : ℝ, f (√lam * x₀ + z) ∂gaussianReal 0 1 =
      ∫ y : ℝ, f y * obsWeight lam y x₀ ∂gaussianReal 0 1 := by
  have hshift := integral_gaussianReal_add_const_eq f (√lam * x₀)
  have hfn : (fun z : ℝ => f (√lam * x₀ + z)) = fun z => f (z + √lam * x₀) :=
    funext fun z => by rw [add_comm]
  rw [hfn, hshift]
  refine integral_congr_ae (.of_forall fun y => ?_)
  congr 1; simp only [obsWeight]; congr 1
  rw [mul_pow, sq_sqrt hlam]; ring

/-- **Nishimori identity in observation coordinates:** for any bounded-support probability prior
`μ`, `lam ≥ 0`, and bounded continuous `g : ℝ → ℝ`,
`𝔼[x₀ * g(√lam * x₀ + z)] = 𝔼[⟨x⟩(√lam * x₀ + z) * g(√lam * x₀ + z)]`. -/
private theorem integral_scalarChannel_nishimori [IsProbabilityMeasure μ] {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ᵐ x ∂μ, |x| ≤ R) {lam : ℝ} (hlam : 0 ≤ lam) {g : ℝ → ℝ}
    (hg : Continuous g) {C : ℝ} (hC : ∀ y, |g y| ≤ C) :
    ∫ p : ℝ × ℝ, p.1 * g (√lam * p.1 + p.2) ∂(μ.prod (gaussianReal 0 1)) =
      ∫ p : ℝ × ℝ, obsMoment μ 1 lam (√lam * p.1 + p.2) * g (√lam * p.1 + p.2)
        ∂(μ.prod (gaussianReal 0 1)) := by
  set γ₁ := gaussianReal (0 : ℝ) 1
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hdom_w : Integrable (fun p : ℝ × ℝ =>
      R * C * exp (|√lam| * R * |p.2| + |lam| * R ^ 2 / 2)) (μ.prod γ₁) := by
    have h1 : Integrable (fun y : ℝ => exp (|√lam| * R * |y|)) γ₁ := by
      refine ((integrable_exp_mul_gaussianReal (|√lam| * R)).add
        (integrable_exp_mul_gaussianReal (-(|√lam| * R)))).mono' (by fun_prop)
        (.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (exp_pos _).le]
      rcases le_total 0 y with hy | hy
      · rw [abs_of_nonneg hy]; exact le_add_of_nonneg_right (exp_pos _).le
      · rw [abs_of_nonpos hy, mul_neg, ← neg_mul]; exact le_add_of_nonneg_left (exp_pos _).le
    have h2 : Integrable (fun p : ℝ × ℝ =>
        R * C * exp (|lam| * R ^ 2 / 2) * exp (|√lam| * R * |p.2|)) (μ.prod γ₁) :=
      ((h1.const_mul (R * C * exp (|lam| * R ^ 2 / 2))).comp_snd μ)
    exact h2.congr (.of_forall fun p => by rw [exp_add]; ring)
  have hjoint_lhs : Integrable (fun p : ℝ × ℝ => p.1 * g (√lam * p.1 + p.2)) (μ.prod γ₁) :=
    (integrable_const (R * C)).mono' (by fun_prop)
      (Measure.ae_prod_of_ae_fst hsupp |>.mono fun p hp => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul hp (hC _) (abs_nonneg _) hR)
  have hjoint_rhs : Integrable (fun p : ℝ × ℝ =>
      obsMoment μ 1 lam (√lam * p.1 + p.2) * g (√lam * p.1 + p.2)) (μ.prod γ₁) := by
    have hm_c : Continuous fun y : ℝ => obsMoment μ 1 lam y :=
      continuous_iff_continuousAt.2 fun y =>
        (hasDerivAt_obsMoment_y hR hsupp 1 lam y).continuousAt
    refine (integrable_const (R * C)).mono' (by fun_prop) (.of_forall fun p => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hm := (obsZ_pos_and_abs_moment_le hR hsupp lam (√lam * p.1 + p.2)).2 1
    rw [pow_one] at hm
    exact mul_le_mul hm (hC _) (abs_nonneg _) hR
  have hprod_lhs : Integrable (fun p : ℝ × ℝ =>
      p.1 * g p.2 * obsWeight lam p.2 p.1) (μ.prod γ₁) :=
    hdom_w.mono' (by simp_rw [obsWeight]; fun_prop)
      (Measure.ae_prod_of_ae_fst hsupp |>.mono fun p hp => by
        rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          Real.norm_of_nonneg (exp_pos _).le]
        exact mul_le_mul (mul_le_mul hp (hC _) (abs_nonneg _) hR)
          (obsWeight_bounds hR hp).2 (exp_pos _).le (mul_nonneg hR hC0))
  have hprod_rhs : Integrable (fun p : ℝ × ℝ =>
      obsMoment μ 1 lam p.2 * g p.2 * obsWeight lam p.2 p.1) (μ.prod γ₁) := by
    have hm_c : Continuous fun y : ℝ => obsMoment μ 1 lam y :=
      continuous_iff_continuousAt.2 fun y =>
        (hasDerivAt_obsMoment_y hR hsupp 1 lam y).continuousAt
    refine hdom_w.mono' (by simp_rw [obsWeight]; fun_prop)
      (Measure.ae_prod_of_ae_fst hsupp |>.mono fun p hp => ?_)
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_of_nonneg (exp_pos _).le]
    have hm := (obsZ_pos_and_abs_moment_le hR hsupp lam p.2).2 1
    rw [pow_one] at hm
    exact mul_le_mul (mul_le_mul hm (hC _) (abs_nonneg _) hR)
      (obsWeight_bounds hR hp).2 (exp_pos _).le (mul_nonneg hR hC0)
  calc ∫ p : ℝ × ℝ, p.1 * g (√lam * p.1 + p.2) ∂(μ.prod γ₁)
      = ∫ x₀, ∫ z, x₀ * g (√lam * x₀ + z) ∂γ₁ ∂μ := integral_prod _ hjoint_lhs
    _ = ∫ x₀, ∫ y, x₀ * g y * obsWeight lam y x₀ ∂γ₁ ∂μ := by
        refine integral_congr_ae (.of_forall fun x₀ => ?_)
        exact integral_comp_add_gaussianReal_eq_obsWeight hlam x₀ (fun y => x₀ * g y)
    _ = ∫ y, ∫ x₀, x₀ * g y * obsWeight lam y x₀ ∂μ ∂γ₁ :=
        (integral_prod_symm _ hprod_lhs).symm.trans (integral_prod _ hprod_lhs) |>.symm
    _ = ∫ y, obsMoment μ 1 lam y * g y * obsZ μ lam y ∂γ₁ := by
        refine integral_congr_ae (.of_forall fun y => ?_)
        have hZ_ne := (obsZ_pos_and_abs_moment_le hR hsupp lam y).1.ne'
        have heq : (fun x₀ => x₀ * g y * obsWeight lam y x₀) =
            fun x₀ => g y * (x₀ ^ 1 * obsWeight lam y x₀) := funext fun x₀ => by ring
        rw [heq, integral_const_mul, obsMoment]
        field_simp [hZ_ne]
    _ = ∫ y, ∫ x₀, obsMoment μ 1 lam y * g y * obsWeight lam y x₀ ∂μ ∂γ₁ := by
        refine integral_congr_ae (.of_forall fun y => ?_)
        rw [integral_const_mul, obsZ]
    _ = ∫ x₀, ∫ y, obsMoment μ 1 lam y * g y * obsWeight lam y x₀ ∂γ₁ ∂μ :=
        (integral_prod_symm _ hprod_rhs).symm.trans (integral_prod _ hprod_rhs)
    _ = ∫ x₀, ∫ z, obsMoment μ 1 lam (√lam * x₀ + z) * g (√lam * x₀ + z) ∂γ₁ ∂μ := by
        refine integral_congr_ae (.of_forall fun x₀ => ?_)
        exact (integral_comp_add_gaussianReal_eq_obsWeight hlam x₀
          (fun y => obsMoment μ 1 lam y * g y)).symm
    _ = ∫ p : ℝ × ℝ, obsMoment μ 1 lam (√lam * p.1 + p.2) * g (√lam * p.1 + p.2) ∂(μ.prod γ₁) :=
        (integral_prod _ hjoint_rhs).symm

/-- **Scalar channel overlap identity (Nishimori, `m = q`):** for a bounded-support probability
prior `μ` and `lam ≥ 0`, `𝔼[x₀ * ⟨x⟩] = 𝔼[⟨x⟩²]` and `MMSE = 𝔼[X²] - q`. -/
theorem scalarChannel_overlap_eq_mmse_identity [IsProbabilityMeasure μ] {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ᵐ x ∂μ, |x| ≤ R) {lam : ℝ} (hlam : 0 ≤ lam) :
    (∫ p : ℝ × ℝ, p.1 * scalarChannelMoment μ 1 lam p.1 p.2 ∂(μ.prod (gaussianReal 0 1))) =
      scalarChannelOverlap μ lam ∧
    scalarChannelMMSE μ lam = (∫ x, x ^ 2 ∂μ) - scalarChannelOverlap μ lam := by
  have hm_c : Continuous fun y : ℝ => obsMoment μ 1 lam y :=
    continuous_iff_continuousAt.2 fun y => (hasDerivAt_obsMoment_y hR hsupp 1 lam y).continuousAt
  have hm_bd (y : ℝ) : |obsMoment μ 1 lam y| ≤ R := by
    simpa [pow_one] using (obsZ_pos_and_abs_moment_le hR hsupp lam y).2 1
  have hov : (∫ p : ℝ × ℝ, p.1 * scalarChannelMoment μ 1 lam p.1 p.2
      ∂(μ.prod (gaussianReal 0 1))) = scalarChannelOverlap μ lam := by
    simp_rw [scalarChannelOverlap_def, scalarChannelMoment_eq_obsMoment hlam, sq]
    exact integral_scalarChannel_nishimori hR hsupp hlam hm_c hm_bd
  refine ⟨hov, ?_⟩
  set P := μ.prod (gaussianReal (0 : ℝ) 1)
  have h1 : Integrable (fun p : ℝ × ℝ => p.1 ^ 2) P :=
    (integrable_const (R ^ 2)).mono' (by fun_prop)
      (Measure.ae_prod_of_ae_fst hsupp |>.mono fun p hp => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact sq_le_sq.2 (by rwa [abs_of_nonneg hR]))
  have h2 : Integrable (fun p : ℝ × ℝ => p.1 * scalarChannelMoment μ 1 lam p.1 p.2) P :=
    (integrable_const (R * R)).mono'
      (by simp_rw [scalarChannelMoment_eq_obsMoment hlam]; fun_prop)
      (Measure.ae_prod_of_ae_fst hsupp |>.mono fun p hp => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, scalarChannelMoment_eq_obsMoment hlam]
        exact mul_le_mul hp (hm_bd _) (abs_nonneg _) hR)
  have h3 : Integrable (fun p : ℝ × ℝ => (scalarChannelMoment μ 1 lam p.1 p.2) ^ 2) P :=
    (integrable_const (R ^ 2)).mono'
      (by simp_rw [scalarChannelMoment_eq_obsMoment hlam]; fun_prop)
      (.of_forall fun p => by
        rw [Real.norm_of_nonneg (sq_nonneg _), scalarChannelMoment_eq_obsMoment hlam]
        exact sq_le_sq.2 (by rwa [abs_of_nonneg hR]))
  have hx2 : ∫ p : ℝ × ℝ, p.1 ^ 2 ∂P = ∫ x, x ^ 2 ∂μ := by
    rw [integral_prod _ h1]; simp [probReal_univ]
  have hexp : ∀ p : ℝ × ℝ, (p.1 - scalarChannelMoment μ 1 lam p.1 p.2) ^ 2 =
      (p.1 ^ 2 - 2 * (p.1 * scalarChannelMoment μ 1 lam p.1 p.2)) +
        (scalarChannelMoment μ 1 lam p.1 p.2) ^ 2 := fun p => by ring
  rw [scalarChannelMMSE_def]
  simp_rw [hexp]
  rw [integral_add (h1.sub (h2.const_mul 2)) h3, integral_sub h1 (h2.const_mul 2),
    integral_const_mul, hx2, hov, ← scalarChannelOverlap_def]
  ring

/-! ### I-MMSE theorem, second derivative, and convexity (Section 7.2.5 & Exercise 7.3) -/

/-- Stein's lemma applied to a bounded differentiable function `h` shifted by `√lam * x₀`. -/
private theorem integral_mul_comp_add_gaussianReal_eq_deriv {h h' : ℝ → ℝ}
    (hd : ∀ y, HasDerivAt h (h' y) y) {B B' : ℝ} (hB : ∀ y, |h y| ≤ B) (hB' : ∀ y, |h' y| ≤ B')
    (c : ℝ) :
    ∫ z : ℝ, z * h (c + z) ∂gaussianReal 0 1 = ∫ z : ℝ, h' (c + z) ∂gaussianReal 0 1 := by
  have h1 : ∀ z, HasDerivAt (fun t => h (c + t)) (h' (c + z)) z := fun z => by
    simpa using (hd (c + z)).comp z ((hasDerivAt_id z).const_add c)
  have hiz : Integrable (fun z : ℝ => z * h (c + z)) (gaussianReal 0 1) :=
    ((IsGaussian.integrable_id (μ := gaussianReal 0 1)).norm.const_mul B).mono'
      (by
        have hc : Continuous h := continuous_iff_continuousAt.2 fun y => (hd y).continuousAt
        fun_prop)
      (.of_forall fun z => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg z) |>.trans_eq (mul_comm _ _))
  have hid : Integrable (fun z : ℝ => h' (c + z)) (gaussianReal 0 1) :=
    (integrable_const B').mono'
      (Measurable.aestronglyMeasurable <| by
        have hm : Measurable h' := (measurable_deriv h).congr fun y => (hd y).deriv
        exact hm.comp (measurable_const.add measurable_id))
      (.of_forall fun z => hB' _)
  have hstein := integral_id_mul_gaussianReal_eq (v := 1) (F := fun z => h (c + z))
    (F' := fun z => h' (c + z)) h1 hiz (by simpa using hid)
  simpa using hstein

/-- The `lam`-derivative of `log (scalarChannelZ μ lam x₀ z)` is
`(x₀ + z / (2 √lam)) * ⟨x⟩ - (1 / 2) * ⟨x²⟩`. -/
private theorem hasDerivAt_log_scalarChannelZ_lam [IsProbabilityMeasure μ] {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ᵐ x ∂μ, |x| ≤ R) {lam : ℝ} (hlam : 0 < lam) (x₀ z : ℝ) :
    HasDerivAt (fun t => log (scalarChannelZ μ t x₀ z))
      ((x₀ + z / (2 * √lam)) * scalarChannelMoment μ 1 lam x₀ z -
        scalarChannelMoment μ 2 lam x₀ z / 2) lam := by
  set C := (R * |x₀| + |z| * R / (2 * √(lam / 2)) + R ^ 2 / 2) *
    exp (2 * lam * R * |x₀| + √(2 * lam) * R * |z| + lam * R ^ 2)
  have hZ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun t x => scalarChannelWeight t x₀ z x)
    (F' := fun t x => (x * x₀ + z * x / (2 * √t) - x ^ 2 / 2) * scalarChannelWeight t x₀ z x)
    (bound := fun _ => C) (Metric.ball_mem_nhds lam (half_pos hlam))
    (.of_forall fun t => (by simp_rw [scalarChannelWeight_def]; fun_prop :
      Continuous fun x => scalarChannelWeight t x₀ z x).aestronglyMeasurable)
    (by
      have := integrable_pow_mul_obsWeight hR hsupp 0 lam (√lam * x₀ + z)
      simpa [scalarChannelWeight_eq_obsWeight hlam.le] using this)
    (by simp_rw [scalarChannelWeight_def]; fun_prop : Continuous fun x => _).aestronglyMeasurable
    (hsupp.mono fun x hx t ht => by
      have hd : |t - lam| < lam / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      have ht_lo : lam / 2 ≤ t := by linarith [(abs_le.1 hd.le).1]
      have hsq_lo : √(lam / 2) ≤ √t := sqrt_le_sqrt ht_lo
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (exp_pos _).le]
      refine mul_le_mul ?_ (scalarChannelWeight_local_bound hR hlam hx hd.le)
        (exp_pos _).le (by positivity)
      have h1 : |x * x₀| ≤ R * |x₀| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
      have h2 : |z * x / (2 * √t)| ≤ |z| * R / (2 * √(lam / 2)) := by
        rw [abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * √t)]
        exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
          (by positivity) (by gcongr)
      have h3 : |x ^ 2 / 2| ≤ R ^ 2 / 2 := by
        rw [abs_div, abs_of_nonneg (sq_nonneg x), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact div_le_div_of_nonneg_right (sq_le_sq.2 (by rwa [abs_of_nonneg hR])) (by norm_num)
      calc |x * x₀ + z * x / (2 * √t) - x ^ 2 / 2|
          ≤ |x * x₀ + z * x / (2 * √t)| + |x ^ 2 / 2| := abs_sub _ _
        _ ≤ |x * x₀| + |z * x / (2 * √t)| + |x ^ 2 / 2| := add_le_add_left (abs_add_le _ _) _
        _ ≤ R * |x₀| + |z| * R / (2 * √(lam / 2)) + R ^ 2 / 2 := by linarith)
    (integrable_const C)
    (.of_forall fun x t ht => by
      have hd : |t - lam| < lam / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      have ht_pos : 0 < t := by linarith [(abs_le.1 hd.le).1]
      exact hasDerivAt_scalarChannelWeight_lam ht_pos x₀ z x)
  have hZ_pos := (scalarChannelZ_pos_and_abs_moment_le hR hsupp hlam.le x₀ z).1
  have hlog := hZ.2.log hZ_pos.ne'
  refine hlog.congr_deriv ?_
  have hw_int : Integrable (scalarChannelWeight lam x₀ z) μ := by
    simpa [scalarChannelWeight_eq_obsWeight hlam.le] using
      integrable_pow_mul_obsWeight hR hsupp 0 lam (√lam * x₀ + z)
  have hx1_int : Integrable (fun x => x * scalarChannelWeight lam x₀ z x) μ := by
    simpa [scalarChannelWeight_eq_obsWeight hlam.le] using
      integrable_pow_mul_obsWeight hR hsupp 1 lam (√lam * x₀ + z)
  have hx2_int : Integrable (fun x => x ^ 2 * scalarChannelWeight lam x₀ z x) μ := by
    simpa [scalarChannelWeight_eq_obsWeight hlam.le] using
      integrable_pow_mul_obsWeight hR hsupp 2 lam (√lam * x₀ + z)
  have hsplit : (fun x => (x * x₀ + z * x / (2 * √lam) - x ^ 2 / 2) *
        scalarChannelWeight lam x₀ z x) =
      fun x => (x₀ + z / (2 * √lam)) * (x * scalarChannelWeight lam x₀ z x) -
        (1 / 2) * (x ^ 2 * scalarChannelWeight lam x₀ z x) := funext fun x => by ring
  rw [hsplit, integral_sub (hx1_int.const_mul _) (hx2_int.const_mul _),
    integral_const_mul, integral_const_mul]
  simp only [scalarChannelMoment_def, pow_one]
  field_simp [hZ_pos.ne']

/-- **I-MMSE free-entropy derivative** (Krzakala--Zdeborová, Eq. (7.43)): for any bounded-support
probability prior `μ` on `ℝ` and any `λ > 0`, `F'(λ) = q(λ) / 2`. -/
theorem hasDerivAt_scalarChannelFreeEntropy [IsProbabilityMeasure μ] {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ᵐ x ∂μ, |x| ≤ R) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (scalarChannelFreeEntropy μ) (scalarChannelOverlap μ lam / 2) lam := by
  set P := μ.prod (gaussianReal (0 : ℝ) 1)
  have hdom : Integrable (fun p : ℝ × ℝ =>
      R * (R + |p.2| / (2 * √(lam / 2))) + R ^ 2 / 2) P := by
    have hz : Integrable (fun p : ℝ × ℝ => |p.2|) P :=
      integrable_abs_id_gaussianReal.comp_snd μ
    exact ((integrable_const (R ^ 2)).add
      ((hz.div_const (2 * √(lam / 2))).const_mul R)).add (integrable_const (R ^ 2 / 2))
      |>.congr (.of_forall fun p => by ring)
  have hlog_int (t : ℝ) (ht : 0 ≤ t) :
      Integrable (fun p : ℝ × ℝ => log (scalarChannelZ μ t p.1 p.2)) P := by
    have hbd (p : ℝ × ℝ) (hp : |p.1| ≤ R) :
        |log (scalarChannelZ μ t p.1 p.2)| ≤
          |√t| * R * |√t * p.1 + p.2| + |t| * R ^ 2 / 2 := by
      have hw : Integrable (obsWeight t (√t * p.1 + p.2)) μ := by
        simpa using integrable_pow_mul_obsWeight hR hsupp 0 t (√t * p.1 + p.2)
      set B := |√t| * R * |√t * p.1 + p.2| + |t| * R ^ 2 / 2
      have hlo : exp (-B) ≤ obsZ μ t (√t * p.1 + p.2) := by
        calc exp (-B) = ∫ _x, exp (-B) ∂μ := by simp [probReal_univ]
          _ ≤ obsZ μ t (√t * p.1 + p.2) :=
            integral_mono_ae (integrable_const _) hw (hsupp.mono fun x hx =>
              (obsWeight_bounds hR hx).1)
      have hhi : obsZ μ t (√t * p.1 + p.2) ≤ exp B := by
        calc obsZ μ t (√t * p.1 + p.2) ≤ ∫ _x, exp B ∂μ :=
              integral_mono_ae hw (integrable_const _) (hsupp.mono fun x hx =>
                (obsWeight_bounds hR hx).2)
          _ = exp B := by simp [probReal_univ]
      rw [scalarChannelZ_eq_obsZ ht]
      exact abs_le.2 ⟨by simpa [log_exp] using log_le_log (exp_pos _) hlo,
        by simpa [log_exp] using log_le_log
          (obsZ_pos_and_abs_moment_le hR hsupp t (√t * p.1 + p.2)).1 hhi⟩
    have hc : Continuous fun p : ℝ × ℝ => log (scalarChannelZ μ t p.1 p.2) := by
      refine Continuous.log ?_ fun p => (scalarChannelZ_pos_and_abs_moment_le hR hsupp ht p.1 p.2).1.ne'
      have : Continuous fun y : ℝ => obsZ μ t y :=
        continuous_iff_continuousAt.2 fun y => (hasDerivAt_obsZ_y hR hsupp t y).continuousAt
      have heq : (fun p : ℝ × ℝ => scalarChannelZ μ t p.1 p.2) =
          fun p => obsZ μ t (√t * p.1 + p.2) := funext fun p => scalarChannelZ_eq_obsZ ht p.1 p.2
      rw [heq]; fun_prop
    have hz : Integrable (fun p : ℝ × ℝ => |p.2|) P := integrable_abs_id_gaussianReal.comp_snd μ
    refine ((integrable_const (|√t| * R * (|√t| * R) + |t| * R ^ 2 / 2)).add
      (hz.const_mul (|√t| * R))).mono' hc.aestronglyMeasurable
      (Measure.ae_prod_of_ae_fst hsupp |>.mono fun p hp => ?_)
    refine (hbd p hp).trans ?_
    have hy : |√t * p.1 + p.2| ≤ |√t| * R + |p.2| := by
      calc |√t * p.1 + p.2| ≤ |√t * p.1| + |p.2| := abs_add_le _ _
        _ = |√t| * |p.1| + |p.2| := by rw [abs_mul]
        _ ≤ |√t| * R + |p.2| := by gcongr
    have := mul_le_mul_of_nonneg_left hy (mul_nonneg (abs_nonneg √t) hR)
    linarith
  have hm_c (k : ℕ) : Continuous fun y : ℝ => obsMoment μ k lam y :=
    continuous_iff_continuousAt.2 fun y => (hasDerivAt_obsMoment_y hR hsupp k lam y).continuousAt
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P)
    (F := fun t p => log (scalarChannelZ μ t p.1 p.2))
    (F' := fun t p => (p.1 + p.2 / (2 * √t)) * scalarChannelMoment μ 1 t p.1 p.2 -
      scalarChannelMoment μ 2 t p.1 p.2 / 2)
    (bound := fun p => R * (R + |p.2| / (2 * √(lam / 2))) + R ^ 2 / 2)
    (Metric.ball_mem_nhds lam (half_pos hlam))
    (Filter.Eventually.of_forall fun t => by
      by_cases ht : 0 ≤ t
      · exact (hlog_int t ht).aestronglyMeasurable
      · simp_rw [scalarChannelZ_def, scalarChannelWeight_def]
        exact (by fun_prop : Measurable _).aestronglyMeasurable)
    (hlog_int lam hlam.le)
    (by
      simp_rw [scalarChannelMoment_eq_obsMoment hlam.le]
      exact (by fun_prop : Continuous fun p : ℝ × ℝ => _).aestronglyMeasurable)
    (Filter.Eventually.mono (Measure.ae_prod_of_ae_fst hsupp) fun p hp t ht => by
      have hd : |t - lam| < lam / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      have ht_lo : lam / 2 ≤ t := by linarith [(abs_le.1 hd.le).1]
      have ht0 : 0 ≤ t := by linarith
      have hm1 := (scalarChannelZ_pos_and_abs_moment_le hR hsupp ht0 p.1 p.2).2 1
      have hm2 := (scalarChannelZ_pos_and_abs_moment_le hR hsupp ht0 p.1 p.2).2 2
      rw [pow_one] at hm1
      rw [Real.norm_eq_abs]
      have h1 : |(p.1 + p.2 / (2 * √t)) * scalarChannelMoment μ 1 t p.1 p.2| ≤
          R * (R + |p.2| / (2 * √(lam / 2))) := by
        rw [abs_mul, mul_comm R]
        refine mul_le_mul ?_ hm1 (abs_nonneg _) (by positivity)
        calc |p.1 + p.2 / (2 * √t)| ≤ |p.1| + |p.2 / (2 * √t)| := abs_add_le _ _
          _ ≤ R + |p.2| / (2 * √(lam / 2)) := by
            rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ 2 * √t)]
            have hsq := sqrt_le_sqrt ht_lo
            exact add_le_add hp (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith))
      have h2 : |scalarChannelMoment μ 2 t p.1 p.2 / 2| ≤ R ^ 2 / 2 := by
        rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact div_le_div_of_nonneg_right hm2 (by norm_num)
      exact (abs_sub _ _).trans (add_le_add h1 h2))
    hdom
    (Measure.ae_prod_of_ae_fst hsupp |>.mono fun p _ t ht => by
      have hd : |t - lam| < lam / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      have ht_pos : 0 < t := by linarith [(abs_le.1 hd.le).1]
      exact hasDerivAt_log_scalarChannelZ_lam hR hsupp ht_pos p.1 p.2)
  refine hderiv.2.congr_deriv ?_
  have h1 : Integrable (fun p : ℝ × ℝ => p.1 * obsMoment μ 1 lam (√lam * p.1 + p.2)) P :=
    (integrable_const (R * R)).mono' (by fun_prop)
      (Measure.ae_prod_of_ae_fst hsupp |>.mono fun p hp => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        have hm := (obsZ_pos_and_abs_moment_le hR hsupp lam (√lam * p.1 + p.2)).2 1
        rw [pow_one] at hm
        exact mul_le_mul hp hm (abs_nonneg _) hR)
  have h2 : Integrable (fun p : ℝ × ℝ => p.2 * obsMoment μ 1 lam (√lam * p.1 + p.2)) P :=
    ((integrable_abs_id_gaussianReal.comp_snd μ).const_mul R).mono' (by fun_prop)
      (.of_forall fun p => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        have hm := (obsZ_pos_and_abs_moment_le hR hsupp lam (√lam * p.1 + p.2)).2 1
        rw [pow_one] at hm
        exact mul_le_mul_of_nonneg_left hm (abs_nonneg _) |>.trans_eq (mul_comm _ _))
  have h3 : Integrable (fun p : ℝ × ℝ => obsMoment μ 2 lam (√lam * p.1 + p.2)) P :=
    (integrable_const (R ^ 2)).mono' (by fun_prop) (.of_forall fun p => by
      rw [Real.norm_eq_abs]
      exact (obsZ_pos_and_abs_moment_le hR hsupp lam (√lam * p.1 + p.2)).2 2)
  have hstein : ∫ p : ℝ × ℝ, p.2 * obsMoment μ 1 lam (√lam * p.1 + p.2) ∂P =
      √lam * ∫ p : ℝ × ℝ, (obsMoment μ 2 lam (√lam * p.1 + p.2) -
        (obsMoment μ 1 lam (√lam * p.1 + p.2)) ^ 2) ∂P := by
    rw [integral_prod _ h2, ← integral_const_mul]
    have hint_diff : Integrable (fun p : ℝ × ℝ =>
        √lam * (obsMoment μ 2 lam (√lam * p.1 + p.2) -
          (obsMoment μ 1 lam (√lam * p.1 + p.2)) ^ 2)) P :=
      (h3.sub ((integrable_const (R ^ 2)).mono' (by fun_prop) (.of_forall fun p => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hm := (obsZ_pos_and_abs_moment_le hR hsupp lam (√lam * p.1 + p.2)).2 1
        rw [pow_one] at hm
        exact sq_le_sq.2 (by rwa [abs_of_nonneg hR])))).const_mul _
    rw [integral_prod _ hint_diff]
    refine integral_congr_ae (.of_forall fun x₀ => ?_)
    have hs := integral_mul_comp_add_gaussianReal_eq_deriv
      (fun y => (hasDerivAt_obsMoment_y hR hsupp 1 lam y).congr_deriv (by rw [sq]))
      (fun y => by simpa [pow_one] using (obsZ_pos_and_abs_moment_le hR hsupp lam y).2 1)
      (fun y => by
        have h2' := (obsZ_pos_and_abs_moment_le hR hsupp lam y).2 2
        have h1' : |obsMoment μ 1 lam y| ≤ R := by
          simpa [pow_one] using (obsZ_pos_and_abs_moment_le hR hsupp lam y).2 1
        rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h2'
          (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h1' 2))) (sqrt_nonneg _))
      (√lam * x₀)
    simpa [integral_const_mul] using hs
  have hnish := (scalarChannel_overlap_eq_mmse_identity hR hsupp hlam.le).1
  simp_rw [scalarChannelMoment_eq_obsMoment hlam.le] at hnish ⊢
  have hfn : (fun p : ℝ × ℝ => (p.1 + p.2 / (2 * √lam)) * obsMoment μ 1 lam (√lam * p.1 + p.2) -
        obsMoment μ 2 lam (√lam * p.1 + p.2) / 2) =
      fun p => p.1 * obsMoment μ 1 lam (√lam * p.1 + p.2) +
        (2 * √lam)⁻¹ * (p.2 * obsMoment μ 1 lam (√lam * p.1 + p.2)) -
        (1 / 2) * obsMoment μ 2 lam (√lam * p.1 + p.2) := funext fun p => by ring
  rw [hfn, integral_sub (h1.add (h2.const_mul _)) (h3.const_mul _),
    integral_add h1 (h2.const_mul _), integral_const_mul, integral_const_mul, hstein, hnish]
  have hs_ne : √lam ≠ 0 := (sqrt_pos.2 hlam).ne'
  have hsub : ∫ p : ℝ × ℝ, (obsMoment μ 2 lam (√lam * p.1 + p.2) -
        (obsMoment μ 1 lam (√lam * p.1 + p.2)) ^ 2) ∂P =
      (∫ p : ℝ × ℝ, obsMoment μ 2 lam (√lam * p.1 + p.2) ∂P) - scalarChannelOverlap μ lam := by
    have hq_int : Integrable (fun p : ℝ × ℝ => (obsMoment μ 1 lam (√lam * p.1 + p.2)) ^ 2) P :=
      (integrable_const (R ^ 2)).mono' (by fun_prop) (.of_forall fun p => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hm := (obsZ_pos_and_abs_moment_le hR hsupp lam (√lam * p.1 + p.2)).2 1
        rw [pow_one] at hm
        exact sq_le_sq.2 (by rwa [abs_of_nonneg hR]))
    rw [integral_sub h3 hq_int, scalarChannelOverlap_def]
    simp_rw [scalarChannelMoment_eq_obsMoment hlam.le]
  rw [hsub]
  field_simp [hs_ne]
  ring

/-- **I-MMSE theorem** (Krzakala--Zdeborová, Theorem 14, Eq. (7.42)): for any bounded-support
probability prior `μ` on `ℝ` and any `λ > 0`, `I'(λ) = MMSE(λ) / 2`. -/
theorem hasDerivAt_scalarChannelMutualInfo [IsProbabilityMeasure μ] {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ᵐ x ∂μ, |x| ≤ R) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (scalarChannelMutualInfo μ) (scalarChannelMMSE μ lam / 2) lam := by
  have hlin : HasDerivAt (fun t : ℝ => t * (∫ x, x ^ 2 ∂μ) / 2) ((∫ x, x ^ 2 ∂μ) / 2) lam := by
    simpa using ((hasDerivAt_id lam).mul_const (∫ x, x ^ 2 ∂μ)).div_const 2
  have h := hlin.sub (hasDerivAt_scalarChannelFreeEntropy hR hsupp hlam)
  refine h.congr_deriv ?_
  rw [(scalarChannel_overlap_eq_mmse_identity hR hsupp hlam.le).2]
  ring

/-- The `lam`-derivative of `scalarChannelMoment μ 1 lam x₀ z`:
`∂_lam ⟨x⟩ = (x₀ + z / (2 √lam)) * (⟨x²⟩ - ⟨x⟩²) - (1 / 2) * (⟨x³⟩ - ⟨x⟩ * ⟨x²⟩)`. -/
private theorem hasDerivAt_scalarChannelMoment_one_lam [IsProbabilityMeasure μ] {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ᵐ x ∂μ, |x| ≤ R) {lam : ℝ} (hlam : 0 < lam) (x₀ z : ℝ) :
    HasDerivAt (fun t => scalarChannelMoment μ 1 t x₀ z)
      ((x₀ + z / (2 * √lam)) *
          (scalarChannelMoment μ 2 lam x₀ z - (scalarChannelMoment μ 1 lam x₀ z) ^ 2) -
        (scalarChannelMoment μ 3 lam x₀ z -
          scalarChannelMoment μ 1 lam x₀ z * scalarChannelMoment μ 2 lam x₀ z) / 2) lam := by
  set C := (R * |x₀| + |z| * R / (2 * √(lam / 2)) + R ^ 2 / 2) *
    exp (2 * lam * R * |x₀| + √(2 * lam) * R * |z| + lam * R ^ 2)
  have hbd_deriv (k : ℕ) : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball lam (lam / 2),
      ‖x ^ k * ((x * x₀ + z * x / (2 * √t) - x ^ 2 / 2) * scalarChannelWeight t x₀ z x)‖ ≤
        R ^ k * C :=
    hsupp.mono fun x hx t ht => by
      have hd : |t - lam| < lam / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      have ht_lo : lam / 2 ≤ t := by linarith [(abs_le.1 hd.le).1]
      rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_pow, Real.norm_eq_abs,
        Real.norm_of_nonneg (exp_pos _).le]
      refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg x) hx k) ?_ (by positivity) (pow_nonneg hR k)
      refine mul_le_mul ?_ (scalarChannelWeight_local_bound hR hlam hx hd.le)
        (exp_pos _).le (by positivity)
      have h1 : |x * x₀| ≤ R * |x₀| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
      have h2 : |z * x / (2 * √t)| ≤ |z| * R / (2 * √(lam / 2)) := by
        rw [abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * √t)]
        exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
          (by positivity) (by gcongr; exact sqrt_le_sqrt ht_lo)
      have h3 : |x ^ 2 / 2| ≤ R ^ 2 / 2 := by
        rw [abs_div, abs_of_nonneg (sq_nonneg x), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact div_le_div_of_nonneg_right (sq_le_sq.2 (by rwa [abs_of_nonneg hR])) (by norm_num)
      calc |x * x₀ + z * x / (2 * √t) - x ^ 2 / 2|
          ≤ |x * x₀ + z * x / (2 * √t)| + |x ^ 2 / 2| := abs_sub _ _
        _ ≤ |x * x₀| + |z * x / (2 * √t)| + |x ^ 2 / 2| := add_le_add_left (abs_add_le _ _) _
        _ ≤ _ := by linarith
  have hd_num (k : ℕ) : HasDerivAt (fun t => ∫ x, x ^ k * scalarChannelWeight t x₀ z x ∂μ)
      ((x₀ + z / (2 * √lam)) * ∫ x, x ^ (k + 1) * scalarChannelWeight lam x₀ z x ∂μ -
        (1 / 2) * ∫ x, x ^ (k + 2) * scalarChannelWeight lam x₀ z x ∂μ) lam := by
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := fun t x => x ^ k * scalarChannelWeight t x₀ z x)
      (F' := fun t x => x ^ k * ((x * x₀ + z * x / (2 * √t) - x ^ 2 / 2) *
        scalarChannelWeight t x₀ z x))
      (bound := fun _ => R ^ k * C) (Metric.ball_mem_nhds lam (half_pos hlam))
      (.of_forall fun t => (by simp_rw [scalarChannelWeight_def]; fun_prop :
        Continuous fun x => x ^ k * scalarChannelWeight t x₀ z x).aestronglyMeasurable)
      (by simpa [scalarChannelWeight_eq_obsWeight hlam.le] using
        integrable_pow_mul_obsWeight hR hsupp k lam (√lam * x₀ + z))
      (by simp_rw [scalarChannelWeight_def]; fun_prop : Continuous fun x => _).aestronglyMeasurable
      (hbd_deriv k) (integrable_const _)
      (.of_forall fun x t ht => by
        have hd : |t - lam| < lam / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
        exact (hasDerivAt_scalarChannelWeight_lam (by linarith [(abs_le.1 hd.le).1]) x₀ z x)
          |>.const_mul (x ^ k))
    refine h.2.congr_deriv ?_
    have hi (j : ℕ) : Integrable (fun x => x ^ j * scalarChannelWeight lam x₀ z x) μ := by
      simpa [scalarChannelWeight_eq_obsWeight hlam.le] using
        integrable_pow_mul_obsWeight hR hsupp j lam (√lam * x₀ + z)
    have hsp : (fun x => x ^ k * ((x * x₀ + z * x / (2 * √lam) - x ^ 2 / 2) *
          scalarChannelWeight lam x₀ z x)) =
        fun x => (x₀ + z / (2 * √lam)) * (x ^ (k + 1) * scalarChannelWeight lam x₀ z x) -
          (1 / 2) * (x ^ (k + 2) * scalarChannelWeight lam x₀ z x) := funext fun x => by ring
    rw [hsp, integral_sub ((hi (k + 1)).const_mul _) ((hi (k + 2)).const_mul _),
      integral_const_mul, integral_const_mul]
  have hZ_pos := (scalarChannelZ_pos_and_abs_moment_le hR hsupp hlam.le x₀ z).1
  have hfn : (fun t => scalarChannelMoment μ 1 t x₀ z) =
      fun t => (∫ x, x ^ 1 * scalarChannelWeight t x₀ z x ∂μ) /
        (∫ x, x ^ 0 * scalarChannelWeight t x₀ z x ∂μ) := funext fun t => by
    simp [scalarChannelMoment_def, scalarChannelZ_def, div_eq_inv_mul]
  rw [hfn]
  refine ((hd_num 1).div (hd_num 0) (by simpa [scalarChannelZ_def] using hZ_pos.ne')).congr_deriv ?_
  simp only [scalarChannelMoment_def, scalarChannelZ_def, pow_zero, one_mul, pow_one]
  have hZ0_ne : ∫ x, scalarChannelWeight lam x₀ z x ∂μ ≠ 0 := by
    simpa [scalarChannelZ_def] using hZ_pos.ne'
  field_simp [hZ0_ne]
  ring

/-- **Second derivative of free entropy (overlap derivative)** (Krzakala--Zdeborová, Exercise 7.3):
for any bounded-support probability prior `μ` on `ℝ` and any `λ > 0`,
`q'(λ) = 𝔼[(⟨x²⟩ - ⟨x⟩²)²] = 𝔼[Var(X | Y)²]`. -/
theorem hasDerivAt_scalarChannelOverlap [IsProbabilityMeasure μ] {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ᵐ x ∂μ, |x| ≤ R) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (scalarChannelOverlap μ)
      (∫ p : ℝ × ℝ, (scalarChannelMoment μ 2 lam p.1 p.2 -
        (scalarChannelMoment μ 1 lam p.1 p.2) ^ 2) ^ 2 ∂(μ.prod (gaussianReal 0 1))) lam := by
  set P := μ.prod (gaussianReal (0 : ℝ) 1)
  have hdom : Integrable (fun p : ℝ × ℝ =>
      2 * R * ((R + |p.2| / (2 * √(lam / 2))) * (2 * R ^ 2) + R ^ 3)) P := by
    have hz : Integrable (fun p : ℝ × ℝ => |p.2|) P := integrable_abs_id_gaussianReal.comp_snd μ
    exact (((integrable_const R).add (hz.div_const (2 * √(lam / 2)))).const_mul (2 * R ^ 2)
      |>.add (integrable_const (R ^ 3))).const_mul (2 * R)
  have hm_c (k : ℕ) : Continuous fun y : ℝ => obsMoment μ k lam y :=
    continuous_iff_continuousAt.2 fun y => (hasDerivAt_obsMoment_y hR hsupp k lam y).continuousAt
  have hm_bd (k : ℕ) (y : ℝ) : |obsMoment μ k lam y| ≤ R ^ k :=
    (obsZ_pos_and_abs_moment_le hR hsupp lam y).2 k
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P)
    (F := fun t p => (scalarChannelMoment μ 1 t p.1 p.2) ^ 2)
    (F' := fun t p => 2 * scalarChannelMoment μ 1 t p.1 p.2 *
      ((p.1 + p.2 / (2 * √t)) *
          (scalarChannelMoment μ 2 t p.1 p.2 - (scalarChannelMoment μ 1 t p.1 p.2) ^ 2) -
        (scalarChannelMoment μ 3 t p.1 p.2 -
          scalarChannelMoment μ 1 t p.1 p.2 * scalarChannelMoment μ 2 t p.1 p.2) / 2))
    (bound := fun p => 2 * R * ((R + |p.2| / (2 * √(lam / 2))) * (2 * R ^ 2) + R ^ 3))
    (Metric.ball_mem_nhds lam (half_pos hlam))
    (Filter.Eventually.of_forall fun t => by
      by_cases ht : 0 ≤ t
      · simp_rw [scalarChannelMoment_eq_obsMoment ht]
        have hc : Continuous fun y : ℝ => obsMoment μ 1 t y :=
          continuous_iff_continuousAt.2 fun y => (hasDerivAt_obsMoment_y hR hsupp 1 t y).continuousAt
        exact (by fun_prop : Continuous fun p : ℝ × ℝ => _).aestronglyMeasurable
      · simp_rw [scalarChannelMoment_def, scalarChannelZ_def, scalarChannelWeight_def]
        exact (by fun_prop : Measurable _).aestronglyMeasurable)
    ((integrable_const (R ^ 2)).mono'
      (by simp_rw [scalarChannelMoment_eq_obsMoment hlam.le]; fun_prop)
      (.of_forall fun p => by
        rw [Real.norm_of_nonneg (sq_nonneg _), scalarChannelMoment_eq_obsMoment hlam.le]
        exact sq_le_sq.2 (by simpa [abs_of_nonneg hR, pow_one] using hm_bd 1 _)))
    (by
      simp_rw [scalarChannelMoment_eq_obsMoment hlam.le]
      exact (by fun_prop : Continuous fun p : ℝ × ℝ => _).aestronglyMeasurable)
    (Measure.ae_prod_of_ae_fst hsupp |>.mono fun p hp t ht => by
      have hd : |t - lam| < lam / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      have ht_lo : lam / 2 ≤ t := by linarith [(abs_le.1 hd.le).1]
      have ht0 : 0 ≤ t := by linarith
      have hm (k : ℕ) := (scalarChannelZ_pos_and_abs_moment_le hR hsupp ht0 p.1 p.2).2 k
      have hm1 : |scalarChannelMoment μ 1 t p.1 p.2| ≤ R := by simpa [pow_one] using hm 1
      have hvar : |scalarChannelMoment μ 2 t p.1 p.2 - (scalarChannelMoment μ 1 t p.1 p.2) ^ 2| ≤
          2 * R ^ 2 := by
        have h1sq : (scalarChannelMoment μ 1 t p.1 p.2) ^ 2 ≤ R ^ 2 :=
          sq_le_sq.2 (by rwa [abs_of_nonneg hR])
        calc |scalarChannelMoment μ 2 t p.1 p.2 - (scalarChannelMoment μ 1 t p.1 p.2) ^ 2|
            ≤ |scalarChannelMoment μ 2 t p.1 p.2| + |(scalarChannelMoment μ 1 t p.1 p.2) ^ 2| :=
              abs_sub _ _
          _ ≤ R ^ 2 + R ^ 2 := add_le_add (hm 2) (by rwa [abs_of_nonneg (sq_nonneg _)])
          _ = 2 * R ^ 2 := by ring
      have hcov : |(scalarChannelMoment μ 3 t p.1 p.2 -
          scalarChannelMoment μ 1 t p.1 p.2 * scalarChannelMoment μ 2 t p.1 p.2) / 2| ≤ R ^ 3 := by
        rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have h12 : |scalarChannelMoment μ 1 t p.1 p.2 * scalarChannelMoment μ 2 t p.1 p.2| ≤
            R ^ 3 := by
          rw [abs_mul]
          exact (mul_le_mul hm1 (hm 2) (abs_nonneg _) hR).trans_eq (by ring)
        linarith [(abs_sub _ _).trans (add_le_add (hm 3) h12)]
      have hfac : |p.1 + p.2 / (2 * √t)| ≤ R + |p.2| / (2 * √(lam / 2)) := by
        calc |p.1 + p.2 / (2 * √t)| ≤ |p.1| + |p.2 / (2 * √t)| := abs_add_le _ _
          _ ≤ R + |p.2| / (2 * √(lam / 2)) := by
            rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ 2 * √t)]
            have := sqrt_le_sqrt ht_lo
            exact add_le_add hp (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith))
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Real.norm_eq_abs,
        Real.norm_eq_abs]
      refine mul_le_mul (mul_le_mul_of_nonneg_left hm1 (by norm_num)) ?_ (abs_nonneg _) (by positivity)
      exact (abs_sub _ _).trans (add_le_add (by
        rw [abs_mul]; exact mul_le_mul hfac hvar (abs_nonneg _) (by positivity)) hcov))
    hdom
    (Measure.ae_prod_of_ae_fst hsupp |>.mono fun p _ t ht => by
      have hd : |t - lam| < lam / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      have ht_pos : 0 < t := by linarith [(abs_le.1 hd.le).1]
      exact ((hasDerivAt_scalarChannelMoment_one_lam hR hsupp ht_pos p.1 p.2).pow 2).congr_deriv
        (by ring))
  refine hderiv.2.congr_deriv ?_
  set m : ℝ → ℝ := obsMoment μ 1 lam
  set v : ℝ → ℝ := fun y => obsMoment μ 2 lam y - (obsMoment μ 1 lam y) ^ 2
  set c3 : ℝ → ℝ := fun y => obsMoment μ 3 lam y - obsMoment μ 1 lam y * obsMoment μ 2 lam y
  have hm_bd1 (y : ℝ) : |m y| ≤ R := by simpa [m, pow_one] using hm_bd 1 y
  have hv_bd (y : ℝ) : |v y| ≤ 2 * R ^ 2 := by
    have h1sq : (m y) ^ 2 ≤ R ^ 2 := sq_le_sq.2 (by rwa [abs_of_nonneg hR])
    exact (abs_sub _ _).trans ((add_le_add (hm_bd 2 y) (by rwa [abs_of_nonneg (sq_nonneg _)]))
      |>.trans_eq (by ring))
  have hc3_bd (y : ℝ) : |c3 y| ≤ 2 * R ^ 3 := by
    have h12 : |m y * obsMoment μ 2 lam y| ≤ R ^ 3 := by
      rw [abs_mul]; exact (mul_le_mul (hm_bd1 y) (hm_bd 2 y) (abs_nonneg _) hR).trans_eq (by ring)
    exact (abs_sub _ _).trans ((add_le_add (hm_bd 3 y) h12).trans_eq (by ring))
  have hmv_d (y : ℝ) : HasDerivAt (fun t => m t * v t)
      (√lam * ((v y) ^ 2 + m y * (c3 y - 2 * m y * v y))) y := by
    have hdm := (hasDerivAt_obsMoment_y hR hsupp 1 lam y).congr_deriv (by rw [sq])
    have hd2 := hasDerivAt_obsMoment_y hR hsupp 2 lam y
    have hdv := (hd2.sub (hdm.pow 2)).congr_deriv (by dsimp only [m, v, c3]; ring)
    exact (hdm.mul hdv).congr_deriv (by dsimp only [m, v, c3]; ring)
  have hmv_bd (y : ℝ) : |m y * v y| ≤ 2 * R ^ 3 := by
    rw [abs_mul]; exact (mul_le_mul (hm_bd1 y) (hv_bd y) (abs_nonneg _) hR).trans_eq (by ring)
  have hmv'_bd (y : ℝ) : |√lam * ((v y) ^ 2 + m y * (c3 y - 2 * m y * v y))| ≤
      √lam * (4 * R ^ 4 + R * (2 * R ^ 3 + 2 * R * (2 * R ^ 2))) := by
    rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)
    have hv2 : |(v y) ^ 2| ≤ 4 * R ^ 4 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      have := sq_le_sq.2 (by rwa [abs_of_nonneg (by positivity : 0 ≤ 2 * R ^ 2)] : |v y| ≤ |2 * R ^ 2|)
      linarith
    have h1 : |c3 y - 2 * m y * v y| ≤ 2 * R ^ 3 + 2 * R * (2 * R ^ 2) :=
      (abs_sub _ _).trans (add_le_add (hc3_bd y) (by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hm_bd1 y) (by norm_num)) (hv_bd y)
          (abs_nonneg _) (by positivity)))
    exact (abs_add_le _ _).trans (add_le_add hv2 (by
      rw [abs_mul]; exact mul_le_mul (hm_bd1 y) h1 (abs_nonneg _) hR))
  have hi_t1 : Integrable (fun p : ℝ × ℝ => p.1 * (m (√lam * p.1 + p.2) * v (√lam * p.1 + p.2))) P :=
    (integrable_const (R * (2 * R ^ 3))).mono' (by fun_prop)
      (Measure.ae_prod_of_ae_fst hsupp |>.mono fun p hp => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul hp (hmv_bd _) (abs_nonneg _) hR)
  have hi_t2 : Integrable (fun p : ℝ × ℝ => p.2 * (m (√lam * p.1 + p.2) * v (√lam * p.1 + p.2))) P :=
    ((integrable_abs_id_gaussianReal.comp_snd μ).const_mul (2 * R ^ 3)).mono' (by fun_prop)
      (.of_forall fun p => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hmv_bd _) (abs_nonneg _) |>.trans_eq (mul_comm _ _))
  have hi_t3 : Integrable (fun p : ℝ × ℝ => m (√lam * p.1 + p.2) * c3 (√lam * p.1 + p.2)) P :=
    (integrable_const (R * (2 * R ^ 3))).mono' (by fun_prop) (.of_forall fun p => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (hm_bd1 _) (hc3_bd _) (abs_nonneg _) hR)
  have hi_v2 : Integrable (fun p : ℝ × ℝ => (v (√lam * p.1 + p.2)) ^ 2) P :=
    (integrable_const ((2 * R ^ 2) ^ 2)).mono' (by fun_prop) (.of_forall fun p => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.2 (by rwa [abs_of_nonneg (by positivity : 0 ≤ 2 * R ^ 2)]))
  have hi_m2v : Integrable (fun p : ℝ × ℝ => (m (√lam * p.1 + p.2)) ^ 2 * v (√lam * p.1 + p.2)) P :=
    (integrable_const (R ^ 2 * (2 * R ^ 2))).mono' (by fun_prop) (.of_forall fun p => by
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
      exact mul_le_mul (sq_le_sq.2 (by rwa [abs_of_nonneg hR])) (hv_bd _) (abs_nonneg _)
        (sq_nonneg R))
  have hnish := integral_scalarChannel_nishimori hR hsupp hlam.le
    (g := fun y => m y * v y) (by fun_prop) hmv_bd
  have hstein : ∫ p : ℝ × ℝ, p.2 * (m (√lam * p.1 + p.2) * v (√lam * p.1 + p.2)) ∂P =
      √lam * ∫ p : ℝ × ℝ, ((v (√lam * p.1 + p.2)) ^ 2 +
        m (√lam * p.1 + p.2) * (c3 (√lam * p.1 + p.2) -
          2 * m (√lam * p.1 + p.2) * v (√lam * p.1 + p.2))) ∂P := by
    rw [integral_prod _ hi_t2, ← integral_const_mul]
    have hi_rhs : Integrable (fun p : ℝ × ℝ => √lam * ((v (√lam * p.1 + p.2)) ^ 2 +
        m (√lam * p.1 + p.2) * (c3 (√lam * p.1 + p.2) -
          2 * m (√lam * p.1 + p.2) * v (√lam * p.1 + p.2)))) P :=
      (hi_v2.add (hi_t3.sub (hi_m2v.const_mul 2) |>.congr (.of_forall fun p => by ring))).const_mul _
    rw [integral_prod _ hi_rhs]
    refine integral_congr_ae (.of_forall fun x₀ => ?_)
    have hs := integral_mul_comp_add_gaussianReal_eq_deriv hmv_d hmv_bd hmv'_bd (√lam * x₀)
    simpa [integral_const_mul] using hs
  simp_rw [scalarChannelMoment_eq_obsMoment hlam.le]
  have hfn : (fun p : ℝ × ℝ => 2 * m (√lam * p.1 + p.2) *
        ((p.1 + p.2 / (2 * √lam)) * v (√lam * p.1 + p.2) - c3 (√lam * p.1 + p.2) / 2)) =
      fun p => 2 * (p.1 * (m (√lam * p.1 + p.2) * v (√lam * p.1 + p.2))) +
        (√lam)⁻¹ * (p.2 * (m (√lam * p.1 + p.2) * v (√lam * p.1 + p.2))) -
        m (√lam * p.1 + p.2) * c3 (√lam * p.1 + p.2) := funext fun p => by ring
  rw [hfn, integral_sub ((hi_t1.const_mul 2).add (hi_t2.const_mul _)) hi_t3,
    integral_add (hi_t1.const_mul 2) (hi_t2.const_mul _),
    integral_const_mul, integral_const_mul, hnish, hstein]
  have hs_ne : √lam ≠ 0 := (sqrt_pos.2 hlam).ne'
  have hstep : (√lam)⁻¹ * (√lam * ∫ p : ℝ × ℝ, ((v (√lam * p.1 + p.2)) ^ 2 +
        m (√lam * p.1 + p.2) * (c3 (√lam * p.1 + p.2) -
          2 * m (√lam * p.1 + p.2) * v (√lam * p.1 + p.2))) ∂P) =
      (∫ p : ℝ × ℝ, (v (√lam * p.1 + p.2)) ^ 2 ∂P) +
        (∫ p : ℝ × ℝ, m (√lam * p.1 + p.2) * c3 (√lam * p.1 + p.2) ∂P) -
        2 * ∫ p : ℝ × ℝ, (m (√lam * p.1 + p.2)) ^ 2 * v (√lam * p.1 + p.2) ∂P := by
    rw [← mul_assoc, inv_mul_cancel₀ hs_ne, one_mul]
    have heq : (fun p : ℝ × ℝ => (v (√lam * p.1 + p.2)) ^ 2 +
          m (√lam * p.1 + p.2) * (c3 (√lam * p.1 + p.2) -
            2 * m (√lam * p.1 + p.2) * v (√lam * p.1 + p.2))) =
        fun p => (v (√lam * p.1 + p.2)) ^ 2 +
          m (√lam * p.1 + p.2) * c3 (√lam * p.1 + p.2) -
          2 * ((m (√lam * p.1 + p.2)) ^ 2 * v (√lam * p.1 + p.2)) := funext fun p => by ring
    rw [heq, integral_sub (hi_v2.add hi_t3) (hi_m2v.const_mul 2),
      integral_add hi_v2 hi_t3, integral_const_mul]
  rw [hstep]
  have hsq_eq : (∫ p : ℝ × ℝ, m (√lam * p.1 + p.2) *
        (m (√lam * p.1 + p.2) * v (√lam * p.1 + p.2)) ∂P) =
      ∫ p : ℝ × ℝ, (m (√lam * p.1 + p.2)) ^ 2 * v (√lam * p.1 + p.2) ∂P :=
    integral_congr_ae (.of_forall fun p => by ring)
  rw [hsq_eq]
  ring

/-- **Convexity of the scalar Gaussian channel free entropy** (Krzakala--Zdeborová, Exercise 7.3):
for any bounded-support probability prior `μ` on `ℝ`, `F` is convex on `(0, ∞)`. -/
theorem convexOn_scalarChannelFreeEntropy [IsProbabilityMeasure μ] {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ᵐ x ∂μ, |x| ≤ R) :
    ConvexOn ℝ (Set.Ioi 0) (scalarChannelFreeEntropy μ) := by
  have hq_mono : MonotoneOn (scalarChannelOverlap μ) (Set.Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (continuousOn_iff_continuousAt.2 fun x hx =>
        (hasDerivAt_scalarChannelOverlap hR hsupp hx).continuousAt)
      (fun x hx => (hasDerivAt_scalarChannelOverlap hR hsupp hx).differentiableAt.differentiableWithinAt)
      fun x hx => by
        rw [interior_Ioi] at hx
        rw [(hasDerivAt_scalarChannelOverlap hR hsupp hx).deriv]
        exact integral_nonneg fun _ => sq_nonneg _
  exact convexOn_of_deriv_mono (convex_Ioi 0)
    (continuousOn_iff_continuousAt.2 fun x hx =>
      (hasDerivAt_scalarChannelFreeEntropy hR hsupp hx).continuousAt)
    (fun x hx => (hasDerivAt_scalarChannelFreeEntropy hR hsupp hx).differentiableAt.differentiableWithinAt)
    fun x hx y hy hxy => by
      rw [interior_Ioi] at hx hy
      rw [(hasDerivAt_scalarChannelFreeEntropy hR hsupp hx).deriv,
        (hasDerivAt_scalarChannelFreeEntropy hR hsupp hy).deriv]
      exact div_le_div_of_nonneg_right (hq_mono hx hy hxy) (by norm_num)

/-- **Concavity of the scalar Gaussian channel mutual information** (Krzakala--Zdeborová,
Exercise 7.3): for any bounded-support probability prior `μ` on `ℝ`, `I` is concave on `(0, ∞)`. -/
theorem concaveOn_scalarChannelMutualInfo [IsProbabilityMeasure μ] {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ᵐ x ∂μ, |x| ≤ R) :
    ConcaveOn ℝ (Set.Ioi 0) (scalarChannelMutualInfo μ) := by
  have hlin : ConcaveOn ℝ (Set.Ioi 0) (fun t : ℝ => t * (∫ x, x ^ 2 ∂μ) / 2) :=
    ⟨convex_Ioi 0, fun x _ y _ a b _ _ hab => by
      simp only [smul_eq_mul]
      linarith [show (a * x + b * y) * (∫ t, t ^ 2 ∂μ) / 2 =
        a * (x * (∫ t, t ^ 2 ∂μ) / 2) + b * (y * (∫ t, t ^ 2 ∂μ) / 2) by ring]⟩
  exact hlin.sub (convexOn_scalarChannelFreeEntropy hR hsupp)

end ScalarChannel

end ProbabilityTheory
