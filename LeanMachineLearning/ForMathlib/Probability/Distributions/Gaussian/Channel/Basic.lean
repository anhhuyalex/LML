/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.JensenLog
public import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.CGFConvex
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianPoincareRademacher
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import TauCeti.InformationTheory.DifferentialEntropy.Gaussian
public import TauCeti.InformationTheory.KullbackLeibler.ChainRule
public import TauCeti.InformationTheory.KullbackLeibler.WithDensity
public import TauCeti.MeasureTheory.Group.Convolution.Integrable
public import TauCeti.Probability.DenoisingDiffusion.Tweedie
public import TauCeti.Probability.Kernel.Posterior

/-!
# Additive Gaussian channels, free entropy, and mutual information

This file formalizes Section 7.2.3 and Exercise 7.1 of Krzakala--Zdeborová,
*Statistical physics of inference*, built directly on Tau Ceti's isotropic Gaussian channel
(`TauCeti.Probability.gaussianKernel`, `smoothedDensity`) and differential entropy
(`TauCeti.differentialEntropy`). The three scalar posteriors of Section 7.2.1 are in
`LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.Posteriors`.

* **Section 7.2.3 (free entropy, KL divergence, mutual information):** on `EuclideanSpace ℝ ι`
  for any finite `ι` and any prior `μ` (with `λ = Δ⁻¹ > 0`),
  - `gaussianChannelZ μ lam y = ∫ x, exp (lam * ⟪x, y⟫ - lam * ‖x‖² / 2) ∂μ` is the exact
    likelihood ratio `smoothedDensity μ 1 √Δ y / multivariateGaussianPDFReal 0 (Δ • 1) y`;
  - `klDiv_conv_multivariateGaussian_eq_freeEntropy` (Eq. (7.34)):
    `D_KL(P_Y || N(0, Δ I)) = F(Δ⁻¹) = 𝔼_Y[log Z(Δ⁻¹, Y)]`;
  - `differentialEntropy_conv_multivariateGaussian_eq` (Eq. (7.35)):
    `h(Y) = 𝔼[‖Y‖²] / (2 Δ) + (d / 2) log (2 π Δ) - F(Δ⁻¹)`;
  - `klDiv_compProd_gaussianKernel_eq_mutualInfo` (Eq. (7.39), fixing the sign typo in (7.38)):
    `I(X; Y) = (Δ⁻¹ / 2) 𝔼[‖X‖²] - F(Δ⁻¹)`.
* **Exercise 7.1:**
  - `differentialEntropy_gaussianReal`: `h(N(m, v)) = (1 / 2) log (2 π e v)`;
  - `differentialEntropy_gaussianKernel_eq_const`: `h(Y | X = x) = (d / 2) log (2 π e Δ)` (noting
    the printed typo `H(X | Y)`).

## Main definitions

* `ProbabilityTheory.gaussianChannelZ`
* `ProbabilityTheory.gaussianChannelFreeEntropy`
* `ProbabilityTheory.gaussianChannelMutualInfo`

## Main results

* `ProbabilityTheory.klDiv_conv_multivariateGaussian_eq_freeEntropy`
* `ProbabilityTheory.differentialEntropy_conv_multivariateGaussian_eq`
* `ProbabilityTheory.klDiv_compProd_gaussianKernel_eq_mutualInfo`
* `ProbabilityTheory.differentialEntropy_gaussianReal`
* `ProbabilityTheory.differentialEntropy_gaussianKernel_eq_const`

## References

* F. Krzakala and L. Zdeborová, *Statistical physics of inference*, Chapter 7, Section 7.2.3
  and Exercise 7.1.
-/

@[expose] public section

noncomputable section

open MeasureTheory InformationTheory Real TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Gaussian channel likelihood ratio, free entropy, and mutual information -/

section Channel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Gaussian channel partition function (likelihood ratio `P_Y / P_noise`) at SNR `lam`
for a prior `μ` on `EuclideanSpace ℝ ι`:
`Z(lam, y) = ∫ x, exp (lam * ⟪x, y⟫ - lam * ‖x‖² / 2) ∂μ`. -/
def gaussianChannelZ (μ : Measure (EuclideanSpace ℝ ι)) (lam : ℝ)
    (y : EuclideanSpace ℝ ι) : ℝ :=
  ∫ x, exp (lam * inner ℝ x y - lam * ‖x‖ ^ 2 / 2) ∂μ

omit [DecidableEq ι] in
/-- Unfolding lemma for `gaussianChannelZ`. -/
theorem gaussianChannelZ_def (μ : Measure (EuclideanSpace ℝ ι)) (lam : ℝ)
    (y : EuclideanSpace ℝ ι) :
    gaussianChannelZ μ lam y = ∫ x, exp (lam * inner ℝ x y - lam * ‖x‖ ^ 2 / 2) ∂μ :=
  (rfl)

/-- The expected free entropy `F(lam) = 𝔼_{Y ∼ μ ∗ N(0, lam⁻¹ I)} [log Z(lam, Y)]` of the additive
Gaussian channel at SNR `lam`. -/
def gaussianChannelFreeEntropy (μ : Measure (EuclideanSpace ℝ ι)) (lam : ℝ) : ℝ :=
  ∫ y, log (gaussianChannelZ μ lam y)
    ∂(μ ∗ multivariateGaussian 0 (lam⁻¹ • (1 : Matrix ι ι ℝ)))

/-- Unfolding lemma for `gaussianChannelFreeEntropy`. -/
theorem gaussianChannelFreeEntropy_def (μ : Measure (EuclideanSpace ℝ ι)) (lam : ℝ) :
    gaussianChannelFreeEntropy μ lam = ∫ y, log (gaussianChannelZ μ lam y)
      ∂(μ ∗ multivariateGaussian 0 (lam⁻¹ • (1 : Matrix ι ι ℝ))) :=
  (rfl)

/-- The mutual information formula `I(lam) = (lam / 2) 𝔼[‖X‖²] - F(lam)` of the additive Gaussian
channel at SNR `lam` (Krzakala--Zdeborová, Eq. (7.39)). -/
def gaussianChannelMutualInfo (μ : Measure (EuclideanSpace ℝ ι)) (lam : ℝ) : ℝ :=
  lam * (∫ x, ‖x‖ ^ 2 ∂μ) / 2 - gaussianChannelFreeEntropy μ lam

/-- Unfolding lemma for `gaussianChannelMutualInfo`. -/
theorem gaussianChannelMutualInfo_def (μ : Measure (EuclideanSpace ℝ ι)) (lam : ℝ) :
    gaussianChannelMutualInfo μ lam =
      lam * (∫ x, ‖x‖ ^ 2 ∂μ) / 2 - gaussianChannelFreeEntropy μ lam :=
  (rfl)

/-- Factorization of the isotropic Gaussian density at `y - x` into the noise density at `y`
times the channel likelihood factor `exp (Δ⁻¹ * ⟪x, y⟫ - Δ⁻¹ * ‖x‖² / 2)`. -/
theorem multivariateGaussianPDFReal_sub_eq_mul_exp {Δ : ℝ} (hΔ : 0 < Δ)
    (x y : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal 0 (Δ • (1 : Matrix ι ι ℝ)) (y - x) =
      multivariateGaussianPDFReal 0 (Δ • (1 : Matrix ι ι ℝ)) y *
        exp (Δ⁻¹ * inner ℝ x y - Δ⁻¹ * ‖x‖ ^ 2 / 2) := by
  have hinv : (Δ • (1 : Matrix ι ι ℝ))⁻¹ = Δ⁻¹ • (1 : Matrix ι ι ℝ) := by
    have h := Matrix.inv_smul' (Units.mk0 Δ hΔ.ne') (A := (1 : Matrix ι ι ℝ)) (by simp)
    simpa [Units.smul_def] using h
  have hnorm (z : EuclideanSpace ℝ ι) :
      inner ℝ (z - 0) ((Δ • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (z - 0)) = Δ⁻¹ * ‖z‖ ^ 2 := by
    simp [hinv, map_smul, inner_smul_right]
  simp only [multivariateGaussianPDFReal_def, hnorm, norm_sub_sq_real, mul_assoc]
  rw [← exp_add]
  congr 2
  rw [real_inner_comm]
  ring_nf

/-- The smoothed density factors as the noise density times `gaussianChannelZ`. -/
theorem smoothedDensity_eq_mul_gaussianChannelZ (μ : Measure (EuclideanSpace ℝ ι))
    {Δ : ℝ} (hΔ : 0 < Δ) (y : EuclideanSpace ℝ ι) :
    smoothedDensity μ 1 (√Δ) y =
      multivariateGaussianPDFReal 0 (Δ • (1 : Matrix ι ι ℝ)) y *
        gaussianChannelZ μ Δ⁻¹ y := by
  simp only [smoothedDensity_apply, one_smul, sq_sqrt hΔ.le, gaussianChannelZ_def]
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x =>
    multivariateGaussianPDFReal_sub_eq_mul_exp hΔ x y)

omit [DecidableEq ι] in
/-- `gaussianChannelZ μ Δ⁻¹ y` is strictly positive for any finite nonzero prior `μ` and
`Δ > 0`. -/
theorem gaussianChannelZ_pos (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] [NeZero μ]
    {Δ : ℝ} (hΔ : 0 < Δ) (y : EuclideanSpace ℝ ι) :
    0 < gaussianChannelZ μ Δ⁻¹ y := by
  classical
  have hs : √Δ ≠ 0 := (sqrt_pos.2 hΔ).ne'
  have hp : 0 < smoothedDensity μ 1 (√Δ) y := smoothedDensity_pos (c := 1) hs y
  have hφ : 0 < multivariateGaussianPDFReal 0 (Δ • (1 : Matrix ι ι ℝ)) y :=
    multivariateGaussianPDFReal_pos (Matrix.PosDef.one.smul hΔ).det_pos 0 y
  have hfac := smoothedDensity_eq_mul_gaussianChannelZ μ hΔ y
  rw [hfac] at hp
  exact pos_of_mul_pos_right hp hφ.le

omit [DecidableEq ι] in
/-- `y ↦ gaussianChannelZ μ Δ⁻¹ y` is measurable for any `SFinite` prior `μ` and `Δ > 0`. -/
theorem measurable_gaussianChannelZ (μ : Measure (EuclideanSpace ℝ ι)) [SFinite μ]
    {Δ : ℝ} (hΔ : 0 < Δ) :
    Measurable (gaussianChannelZ μ Δ⁻¹) := by
  classical
  have heq (y : EuclideanSpace ℝ ι) : gaussianChannelZ μ Δ⁻¹ y =
      smoothedDensity μ 1 (√Δ) y / multivariateGaussianPDFReal 0 (Δ • (1 : Matrix ι ι ℝ)) y := by
    have hφ := (multivariateGaussianPDFReal_pos (Matrix.PosDef.one.smul hΔ).det_pos 0 y).ne'
    rw [smoothedDensity_eq_mul_gaussianChannelZ μ hΔ y, mul_div_cancel_left₀ _ hφ]
  have hfun : gaussianChannelZ μ Δ⁻¹ = fun y =>
      smoothedDensity μ 1 (√Δ) y / multivariateGaussianPDFReal 0 (Δ • (1 : Matrix ι ι ℝ)) y :=
    funext heq
  rw [hfun]
  have hφ_m : Measurable (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ ι)
      (Δ • (1 : Matrix ι ι ℝ))) := (continuous_multivariateGaussianPDFReal _ _).measurable
  exact (measurable_smoothedDensity μ 1 (√Δ)).div hφ_m

/-- The output law `μ ∗ N(0, Δ I)` is `N(0, Δ I)` tilted by the likelihood ratio
`gaussianChannelZ μ Δ⁻¹`. -/
theorem conv_multivariateGaussian_eq_withDensity_gaussianChannelZ
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] {Δ : ℝ} (hΔ : 0 < Δ) :
    μ ∗ multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ)) =
      (multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))).withDensity
        fun y => ENNReal.ofReal (gaussianChannelZ μ Δ⁻¹ y) := by
  have hS : (Δ • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hΔ
  have hs : √Δ ≠ 0 := (sqrt_pos.2 hΔ).ne'
  have hconv := conv_multivariateGaussian_eq_withDensity_smoothedDensity (μ₀ := μ) hs
  rw [sq_sqrt hΔ.le] at hconv
  have hγ : multivariateGaussian (0 : EuclideanSpace ℝ ι) (Δ • (1 : Matrix ι ι ℝ)) =
      volume.withDensity (multivariateGaussianPDF 0 (Δ • (1 : Matrix ι ι ℝ))) :=
    multivariateGaussian_eq_withDensity hS 0
  have hγ' : multivariateGaussian (0 : EuclideanSpace ℝ ι) (Δ • (1 : Matrix ι ι ℝ)) =
      volume.withDensity fun y =>
        ENNReal.ofReal (multivariateGaussianPDFReal 0 (Δ • (1 : Matrix ι ι ℝ)) y) := by
    rw [hγ]; exact congrArg (volume.withDensity ·) (multivariateGaussianPDF_def _ _)
  have hmZ : Measurable fun y => ENNReal.ofReal (gaussianChannelZ μ Δ⁻¹ y) :=
    (measurable_gaussianChannelZ μ hΔ).ennreal_ofReal
  have hφ_m : Measurable (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ ι)
      (Δ • (1 : Matrix ι ι ℝ))) := (continuous_multivariateGaussianPDFReal _ _).measurable
  rw [hconv, hγ', ← withDensity_mul _ hφ_m.ennreal_ofReal hmZ]
  congr 1; funext y
  change ENNReal.ofReal (smoothedDensity μ 1 (√Δ) y) =
    ENNReal.ofReal (multivariateGaussianPDFReal 0 (Δ • (1 : Matrix ι ι ℝ)) y) *
      ENNReal.ofReal (gaussianChannelZ μ Δ⁻¹ y)
  rw [smoothedDensity_eq_mul_gaussianChannelZ μ hΔ y,
    ENNReal.ofReal_mul (multivariateGaussianPDFReal_pos hS.det_pos 0 y).le]

/-- The Radon--Nikodym derivative of `μ ∗ N(0, Δ I)` with respect to `N(0, Δ I)` is
`gaussianChannelZ μ Δ⁻¹` almost everywhere. -/
theorem rnDeriv_conv_multivariateGaussian_ae_eq
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] {Δ : ℝ} (hΔ : 0 < Δ) :
    (μ ∗ multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))).rnDeriv
        (multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))) =ᵐ[
      multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))]
      fun y => ENNReal.ofReal (gaussianChannelZ μ Δ⁻¹ y) := by
  rw [conv_multivariateGaussian_eq_withDensity_gaussianChannelZ μ hΔ]
  exact Measure.rnDeriv_withDensity _ (measurable_gaussianChannelZ μ hΔ).ennreal_ofReal

omit [DecidableEq ι] in
/-- The exponent of the channel likelihood ratio is bounded above:
`λ ⟪x, y⟫ - λ ‖x‖² / 2 ≤ λ ‖y‖² / 2` for `λ ≥ 0`. -/
private theorem channel_exponent_le {lam : ℝ} (hlam : 0 ≤ lam) (x y : EuclideanSpace ℝ ι) :
    lam * inner ℝ x y - lam * ‖x‖ ^ 2 / 2 ≤ lam * ‖y‖ ^ 2 / 2 := by
  have h1 : inner ℝ x y ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
  have h2 : inner ℝ x y ≤ (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 := by
    linarith [two_mul_le_add_sq ‖x‖ ‖y‖]
  linarith [mul_le_mul_of_nonneg_left h2 hlam]

omit [DecidableEq ι] in
/-- The integrand of `gaussianChannelZ` is integrable (it is bounded). -/
private theorem integrable_channel_exp (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] {lam : ℝ} (hlam : 0 ≤ lam) (y : EuclideanSpace ℝ ι) :
    Integrable (fun x => exp (lam * inner ℝ x y - lam * ‖x‖ ^ 2 / 2)) μ :=
  integrable_of_measurable_bound (M := exp (lam * ‖y‖ ^ 2 / 2))
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ ι =>
      exp (lam * inner ℝ x y - lam * ‖x‖ ^ 2 / 2)).measurable fun x => by
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_exp.2 (channel_exponent_le hlam x y)

omit [DecidableEq ι] in
/-- **Upper bound on the log likelihood ratio:** `log Z(λ, y) ≤ λ ‖y‖² / 2`. -/
theorem log_gaussianChannelZ_le (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ]
    {Δ : ℝ} (hΔ : 0 < Δ) (y : EuclideanSpace ℝ ι) :
    log (gaussianChannelZ μ Δ⁻¹ y) ≤ Δ⁻¹ * ‖y‖ ^ 2 / 2 := by
  have hlam : 0 ≤ Δ⁻¹ := (inv_pos.2 hΔ).le
  have hZ : gaussianChannelZ μ Δ⁻¹ y ≤ exp (Δ⁻¹ * ‖y‖ ^ 2 / 2) :=
    calc gaussianChannelZ μ Δ⁻¹ y
        ≤ ∫ _x, exp (Δ⁻¹ * ‖y‖ ^ 2 / 2) ∂μ :=
          integral_mono (integrable_channel_exp μ hlam y) (integrable_const _)
            fun x => exp_le_exp.2 (channel_exponent_le hlam x y)
      _ = exp (Δ⁻¹ * ‖y‖ ^ 2 / 2) := by simp
  exact (log_le_log (gaussianChannelZ_pos μ hΔ y) hZ).trans_eq (log_exp _)

omit [DecidableEq ι] in
/-- **Lower bound on the log likelihood ratio** for a square-integrable prior (Jensen):
`log Z(λ, y) ≥ -(λ 𝔼‖x‖ ‖y‖ + λ 𝔼‖x‖² / 2)`. -/
theorem neg_le_log_gaussianChannelZ (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ]
    {Δ : ℝ} (hΔ : 0 < Δ) (hμ : MemLp id 2 μ) (y : EuclideanSpace ℝ ι) :
    -(Δ⁻¹ * (∫ x, ‖x‖ ∂μ) * ‖y‖ + Δ⁻¹ * (∫ x, ‖x‖ ^ 2 ∂μ) / 2) ≤
      log (gaussianChannelZ μ Δ⁻¹ y) := by
  have hlam : 0 < Δ⁻¹ := inv_pos.2 hΔ
  have hx1 : Integrable (fun x : EuclideanSpace ℝ ι => ‖x‖) μ :=
    (memLp_one_iff_integrable.1 (hμ.mono_exponent one_le_two)).norm
  have hx2 : Integrable (fun x : EuclideanSpace ℝ ι => ‖x‖ ^ 2) μ :=
    hμ.integrable_norm_pow two_ne_zero
  have hin' : Integrable (fun x : EuclideanSpace ℝ ι => inner ℝ x y) μ :=
    (hx1.mul_const ‖y‖).mono' (by fun_prop : Continuous fun x : EuclideanSpace ℝ ι =>
      inner ℝ x y).aestronglyMeasurable
      (.of_forall fun x => by simpa using norm_inner_le_norm (𝕜 := ℝ) x y)
  have hA_int : Integrable (fun x => Δ⁻¹ * inner ℝ x y - Δ⁻¹ * ‖x‖ ^ 2 / 2) μ :=
    (hin'.const_mul _).sub ((hx2.const_mul _).div_const 2)
  rw [gaussianChannelZ_def]
  have hJ := MeasureTheory.integral_le_log_integral_exp (μ := μ) hA_int
    (integrable_channel_exp μ hlam.le y)
  have hin : |∫ x, inner ℝ x y ∂μ| ≤ (∫ x, ‖x‖ ∂μ) * ‖y‖ :=
    calc |∫ x, inner ℝ x y ∂μ| ≤ ∫ x, ‖x‖ * ‖y‖ ∂μ := by
          refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
            (.of_forall fun _ => abs_nonneg _) (hx1.mul_const _) (.of_forall fun x => ?_))
          simpa using abs_real_inner_le_norm x y
      _ = (∫ x, ‖x‖ ∂μ) * ‖y‖ := by rw [integral_mul_const]
  have hint_eq : ∫ x, (Δ⁻¹ * inner ℝ x y - Δ⁻¹ * ‖x‖ ^ 2 / 2) ∂μ =
      Δ⁻¹ * ∫ x, inner ℝ x y ∂μ - Δ⁻¹ * (∫ x, ‖x‖ ^ 2 ∂μ) / 2 := by
    rw [integral_sub (hin'.const_mul _) ((hx2.const_mul _).div_const 2),
      integral_const_mul, integral_div, integral_const_mul]
  have hneg := mul_le_mul_of_nonneg_left (neg_abs_le (∫ x, inner ℝ x y ∂μ)) hlam.le
  have hup := mul_le_mul_of_nonneg_left hin hlam.le
  linarith [hJ, hint_eq]

/-- **The log likelihood ratio is integrable, also for a mismatched prior.** Let the hidden signal
have the law `ν` and let the likelihood ratio be computed with the prior `μ`, both
square-integrable. Then `log Z` is bounded above by `λ ‖y‖² / 2` and below by `-(λ 𝔼‖x‖ ‖y‖ + λ
𝔼‖x‖² / 2)`, and `‖y‖²` is integrable under the output law `ν ∗ N(0, Δ I)`. -/
theorem integrable_log_gaussianChannelZ_of_prior (μ ν : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {Δ : ℝ} (hΔ : 0 < Δ) (hμ : MemLp id 2 μ)
    (hν : MemLp id 2 ν) :
    Integrable (fun y => log (gaussianChannelZ μ Δ⁻¹ y))
      (ν ∗ multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))) := by
  set P := ν ∗ multivariateGaussian (0 : EuclideanSpace ℝ ι) (Δ • (1 : Matrix ι ι ℝ))
  have hP2 : MemLp id 2 P := Measure.memLp_id_conv hν IsGaussian.memLp_two_id
  have hy2 : Integrable (fun y : EuclideanSpace ℝ ι => ‖y‖ ^ 2) P :=
    hP2.integrable_norm_pow two_ne_zero
  have hy1 : Integrable (fun y : EuclideanSpace ℝ ι => ‖y‖) P :=
    (memLp_one_iff_integrable.1 (hP2.mono_exponent one_le_two)).norm
  have hdom : Integrable (fun y : EuclideanSpace ℝ ι =>
      Δ⁻¹ / 2 * ‖y‖ ^ 2 + Δ⁻¹ * (∫ x, ‖x‖ ∂μ) * ‖y‖ + Δ⁻¹ * (∫ x, ‖x‖ ^ 2 ∂μ) / 2) P :=
    ((hy2.const_mul (Δ⁻¹ / 2)).add (hy1.const_mul (Δ⁻¹ * ∫ x, ‖x‖ ∂μ))).add
      (integrable_const _)
  refine hdom.mono' ((measurable_gaussianChannelZ μ hΔ).log.aestronglyMeasurable)
    (.of_forall fun y => ?_)
  have hlam : 0 < Δ⁻¹ := inv_pos.2 hΔ
  have h1 : 0 ≤ ∫ x, ‖x‖ ∂μ := integral_nonneg fun x => norm_nonneg x
  have h2 : 0 ≤ ∫ x, ‖x‖ ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg ‖x‖
  have hy : 0 ≤ ‖y‖ := norm_nonneg y
  have hb : 0 ≤ Δ⁻¹ * (∫ x, ‖x‖ ∂μ) * ‖y‖ := by positivity
  have hc : 0 ≤ Δ⁻¹ * (∫ x, ‖x‖ ^ 2 ∂μ) / 2 := by positivity
  have hsq : 0 ≤ Δ⁻¹ / 2 * ‖y‖ ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [neg_le_log_gaussianChannelZ μ hΔ hμ y]
  · linarith [log_gaussianChannelZ_le μ hΔ y]

/-- **The log likelihood ratio is integrable** for a square-integrable prior. This removes the
hypothesis `Integrable (log Z)` that the book never makes. -/
theorem integrable_log_gaussianChannelZ (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] {Δ : ℝ} (hΔ : 0 < Δ) (hμ : MemLp id 2 μ) :
    Integrable (fun y => log (gaussianChannelZ μ Δ⁻¹ y))
      (μ ∗ multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))) :=
  integrable_log_gaussianChannelZ_of_prior μ μ hΔ hμ hμ

/-- The Gaussian average of the likelihood ratio is at most one (it is equal to one), and the
likelihood ratio is integrable. -/
theorem integrable_gaussianChannelZ_and_integral_eq_one (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] {Δ : ℝ} (hΔ : 0 < Δ) :
    Integrable (gaussianChannelZ μ Δ⁻¹) (multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))) ∧
      ∫ y, gaussianChannelZ μ Δ⁻¹ y ∂multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ)) = 1 := by
  have h0 : 0 ≤ᵐ[multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))] gaussianChannelZ μ Δ⁻¹ :=
    ae_of_all _ fun y => (gaussianChannelZ_pos μ hΔ y).le
  have h1 : ∫⁻ y, ENNReal.ofReal (gaussianChannelZ μ Δ⁻¹ y)
      ∂multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ)) = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ .univ,
      ← conv_multivariateGaussian_eq_withDensity_gaussianChannelZ μ hΔ, measure_univ]
  have hm := (measurable_gaussianChannelZ μ hΔ).aestronglyMeasurable
    (μ := multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ)))
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal h0).2 (h1 ▸ ENNReal.one_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h0 hm, h1, ENNReal.toReal_one]

/-- **Gibbs' inequality for the Gaussian channel.** If the hidden signal has the law `ν`, the
expected log-likelihood ratio computed with a prior `μ` is at most the free entropy of the channel
with the true prior `ν`. -/
theorem integral_log_gaussianChannelZ_le_of_prior (μ ν : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {Δ : ℝ} (hΔ : 0 < Δ) (hμ : MemLp id 2 μ)
    (hν : MemLp id 2 ν) :
    ∫ y, log (gaussianChannelZ μ Δ⁻¹ y) ∂(ν ∗ multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))) ≤
      gaussianChannelFreeEntropy ν Δ⁻¹ := by
  have h1 := integrable_log_gaussianChannelZ_of_prior μ ν hΔ hμ hν
  have h2 := integrable_log_gaussianChannelZ ν hΔ hν
  have hlaw := conv_multivariateGaussian_eq_withDensity_gaussianChannelZ ν hΔ
  have hP : IsProbabilityMeasure (ν ∗ multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))) :=
    inferInstance
  obtain ⟨hi, hone⟩ := integrable_gaussianChannelZ_and_integral_eq_one μ hΔ
  rw [gaussianChannelFreeEntropy_def, inv_inv]
  rw [hlaw] at h1 h2 hP ⊢
  exact integral_log_le_integral_log_withDensity (measurable_gaussianChannelZ ν hΔ).aemeasurable
    (ae_of_all _ (gaussianChannelZ_pos μ hΔ)) (ae_of_all _ (gaussianChannelZ_pos ν hΔ)) hi hone.le
    h1 h2

/-- The output law `μ ∗ N(0, Δ I)` of the Gaussian channel is absolutely continuous with respect to
the noise law. -/
theorem conv_multivariateGaussian_absolutelyContinuous
    (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ] {Δ : ℝ} (hΔ : 0 < Δ) :
    μ ∗ multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ)) ≪
      multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ)) := by
  rw [conv_multivariateGaussian_eq_withDensity_gaussianChannelZ μ hΔ]
  exact withDensity_absolutelyContinuous _ _

/-- The log-likelihood ratio of the output law against the noise law is `log Z`. -/
theorem llr_conv_multivariateGaussian_ae_eq
    (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ] {Δ : ℝ} (hΔ : 0 < Δ) :
    llr (μ ∗ multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ)))
        (multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))) =ᵐ[
      μ ∗ multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))] fun y =>
      log (gaussianChannelZ μ Δ⁻¹ y) := by
  filter_upwards [(conv_multivariateGaussian_absolutelyContinuous μ hΔ).ae_le
    (rnDeriv_conv_multivariateGaussian_ae_eq μ hΔ)] with y hy
  have hZ := (gaussianChannelZ_pos μ hΔ y).le
  change log ((μ ∗ multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))).rnDeriv
    (multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))) y).toReal = _
  rw [show (μ ∗ multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))).rnDeriv
      (multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))) y =
        ENNReal.ofReal (gaussianChannelZ μ Δ⁻¹ y) from hy, ENNReal.toReal_ofReal hZ]

/-- The free entropy of an integrable-`log Z` channel is nonnegative (it is a KL divergence). -/
theorem gaussianChannelFreeEntropy_nonneg
    (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ] {Δ : ℝ} (hΔ : 0 < Δ)
    (hint : Integrable (fun y => log (gaussianChannelZ μ Δ⁻¹ y))
      (μ ∗ multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ)))) :
    0 ≤ gaussianChannelFreeEntropy μ Δ⁻¹ := by
  have hac := conv_multivariateGaussian_absolutelyContinuous μ hΔ
  have hllr := llr_conv_multivariateGaussian_ae_eq μ hΔ
  have hval : (klDiv (μ ∗ multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ)))
      (multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ)))).toReal =
      gaussianChannelFreeEntropy μ Δ⁻¹ := by
    rw [toReal_klDiv hac (hint.congr hllr.symm), probReal_univ, probReal_univ,
      integral_congr_ae hllr, gaussianChannelFreeEntropy_def, inv_inv]
    ring
  rw [← hval]
  exact ENNReal.toReal_nonneg

/-- **Free entropy equals KL divergence** (Krzakala--Zdeborová, Eq. (7.34)): for any probability
prior `μ` on `EuclideanSpace ℝ ι` and noise variance `Δ > 0`,
`D_KL(μ ∗ N(0, Δ I) || N(0, Δ I)) = ENNReal.ofReal (F(Δ⁻¹))`, provided `log Z` is integrable under
the output law (automatic for `MemLp id 2 μ`, see `integrable_log_gaussianChannelZ`). -/
theorem klDiv_conv_multivariateGaussian_eq_freeEntropy
    (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ] {Δ : ℝ} (hΔ : 0 < Δ)
    (hint : Integrable (fun y => log (gaussianChannelZ μ Δ⁻¹ y))
      (μ ∗ multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ)))) :
    klDiv (μ ∗ multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ)))
        (multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))) =
      ENNReal.ofReal (gaussianChannelFreeEntropy μ Δ⁻¹) := by
  have hac := conv_multivariateGaussian_absolutelyContinuous μ hΔ
  have hllr := llr_conv_multivariateGaussian_ae_eq μ hΔ
  rw [klDiv_of_ac_of_integrable hac (hint.congr hllr.symm), probReal_univ, probReal_univ,
    add_sub_cancel_right, integral_congr_ae hllr, gaussianChannelFreeEntropy_def, inv_inv]

/-- **Differential entropy of a Gaussian-noised output** (Krzakala--Zdeborová, Eq. (7.35)):
for any probability prior `μ` on `EuclideanSpace ℝ ι` with `MemLp id 2 μ` and noise variance
`Δ > 0`, `h(Y) = 𝔼[‖Y‖²] / (2 Δ) + (d / 2) log (2 π Δ) - F(Δ⁻¹)`. -/
theorem differentialEntropy_conv_multivariateGaussian_eq
    (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ] {Δ : ℝ} (hΔ : 0 < Δ)
    (hμ : MemLp id 2 μ) :
    differentialEntropy (μ ∗ multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))) =
      (((∫ y, ‖y‖ ^ 2 ∂(μ ∗ multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ)))) / (2 * Δ) +
        (Fintype.card ι : ℝ) * log (2 * π * Δ) / 2 -
        gaussianChannelFreeEntropy μ Δ⁻¹ : ℝ) : EReal) := by
  have hint := integrable_log_gaussianChannelZ μ hΔ hμ
  set γ := multivariateGaussian (0 : EuclideanSpace ℝ ι) (Δ • (1 : Matrix ι ι ℝ))
  set P := μ ∗ γ
  have hP2 : MemLp id 2 P := Measure.memLp_id_conv hμ IsGaussian.memLp_two_id
  have hS : (Δ • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hΔ
  have hkl := klDiv_multivariateGaussian_eq_sub_differentialEntropy hP2 hS 0
  have hdet : (Δ • (1 : Matrix ι ι ℝ)).det = Δ ^ Fintype.card ι := by simp
  have hinv : (Δ • (1 : Matrix ι ι ℝ))⁻¹ = Δ⁻¹ • (1 : Matrix ι ι ℝ) := by
    have h := Matrix.inv_smul' (Units.mk0 Δ hΔ.ne') (A := (1 : Matrix ι ι ℝ)) (by simp)
    simpa [Units.smul_def] using h
  have hquad : ∫ y, inner ℝ (y - 0) ((Δ • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (y - 0)) ∂P =
      Δ⁻¹ * ∫ y, ‖y‖ ^ 2 ∂P := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp [hinv, map_smul, inner_smul_right]
  have hlog : log ((2 * π) ^ Fintype.card ι * (Δ • (1 : Matrix ι ι ℝ)).det) / 2 =
      (Fintype.card ι : ℝ) * log (2 * π * Δ) / 2 := by
    rw [hdet, ← mul_pow, log_pow]
  have hac : P ≪ γ := conv_multivariateGaussian_absolutelyContinuous μ hΔ
  have hllr := llr_conv_multivariateGaussian_ae_eq μ hΔ
  have hF_nn := gaussianChannelFreeEntropy_nonneg μ hΔ hint
  have hleft : (klDiv P γ : EReal) = ((gaussianChannelFreeEntropy μ Δ⁻¹ : ℝ) : EReal) := by
    rw [klDiv_conv_multivariateGaussian_eq_freeEntropy μ hΔ hint, EReal.coe_ennreal_ofReal,
      max_eq_left hF_nn]
  rw [hleft, hlog, hquad] at hkl
  have hsub : ((∫ y, ‖y‖ ^ 2 ∂P) / (2 * Δ) + (Fintype.card ι : ℝ) * log (2 * π * Δ) / 2 -
      gaussianChannelFreeEntropy μ Δ⁻¹ : ℝ) =
      (Fintype.card ι : ℝ) * log (2 * π * Δ) / 2 + Δ⁻¹ * (∫ y, ‖y‖ ^ 2 ∂P) / 2 -
        gaussianChannelFreeEntropy μ Δ⁻¹ := by ring
  rw [hsub, EReal.coe_sub]
  have := hkl
  generalize differentialEntropy P = h at this ⊢
  induction h using EReal.rec with
  | bot => simp at this
  | top => simp at this
  | coe r =>
    norm_cast at this ⊢
    linarith

/-- A nondegenerate Gaussian on `EuclideanSpace ℝ ι` is `volume` with the real-valued density
`multivariateGaussianPDFReal` (as a `withDensity` of `ENNReal.ofReal`). -/
theorem multivariateGaussian_eq_withDensity_ofReal {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (m : EuclideanSpace ℝ ι) :
    multivariateGaussian m S =
      volume.withDensity fun y => ENNReal.ofReal (multivariateGaussianPDFReal m S y) := by
  rw [multivariateGaussian_eq_withDensity hS m]
  exact congrArg (volume.withDensity ·) (multivariateGaussianPDF_def _ _)

/-- **Each Gaussian channel output law is a tilt of the output marginal:** for every input `x`,
`N(x, Δ I) = (μ ∗ N(0, Δ I))` tilted by `exp (Δ⁻¹ ⟪x, y⟫ - Δ⁻¹ ‖x‖² / 2) / Z(Δ⁻¹, y)`. -/
theorem gaussianKernel_eq_withDensity_conv (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] {Δ : ℝ} (hΔ : 0 < Δ) (x : EuclideanSpace ℝ ι) :
    gaussianKernel 1 Δ x =
      (μ ∗ multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))).withDensity fun y =>
        ENNReal.ofReal (exp (Δ⁻¹ * inner ℝ x y - Δ⁻¹ * ‖x‖ ^ 2 / 2) /
          gaussianChannelZ μ Δ⁻¹ y) := by
  set γ := multivariateGaussian (0 : EuclideanSpace ℝ ι) (Δ • (1 : Matrix ι ι ℝ))
  set P := μ ∗ γ
  set r : EuclideanSpace ℝ ι → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (exp (Δ⁻¹ * inner ℝ x y - Δ⁻¹ * ‖x‖ ^ 2 / 2) / gaussianChannelZ μ Δ⁻¹ y)
  have hS : (Δ • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hΔ
  have hZ_m := measurable_gaussianChannelZ μ hΔ
  have hrx_m : Measurable r :=
    Measurable.ennreal_ofReal (Measurable.div (by fun_prop) hZ_m)
  have hP : P = γ.withDensity fun y => ENNReal.ofReal (gaussianChannelZ μ Δ⁻¹ y) :=
    conv_multivariateGaussian_eq_withDensity_gaussianChannelZ μ hΔ
  have hγ : γ = volume.withDensity fun y =>
      ENNReal.ofReal (multivariateGaussianPDFReal 0 (Δ • (1 : Matrix ι ι ℝ)) y) :=
    multivariateGaussian_eq_withDensity_ofReal hS 0
  have hφ_m : Measurable (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ ι)
      (Δ • (1 : Matrix ι ι ℝ))) := (continuous_multivariateGaussianPDFReal _ _).measurable
  have hgx : multivariateGaussian x (Δ • (1 : Matrix ι ι ℝ)) =
      volume.withDensity fun y =>
        ENNReal.ofReal (multivariateGaussianPDFReal x (Δ • (1 : Matrix ι ι ℝ)) y) :=
    multivariateGaussian_eq_withDensity_ofReal hS x
  rw [gaussianKernel_apply, one_smul, hgx, hP, hγ]
  rw [← withDensity_mul _ hφ_m.ennreal_ofReal hZ_m.ennreal_ofReal,
    ← withDensity_mul _ (hφ_m.ennreal_ofReal.mul hZ_m.ennreal_ofReal) hrx_m]
  refine congrArg (volume.withDensity ·) (funext fun y => ?_)
  have hφ := (multivariateGaussianPDFReal_pos hS.det_pos 0 y).le
  have hZ := (gaussianChannelZ_pos μ hΔ y).le
  have hZ_ne := (gaussianChannelZ_pos μ hΔ y).ne'
  change ENNReal.ofReal (multivariateGaussianPDFReal x (Δ • 1) y) =
    ENNReal.ofReal (multivariateGaussianPDFReal 0 (Δ • 1) y) *
      ENNReal.ofReal (gaussianChannelZ μ Δ⁻¹ y) * r y
  have hshift : multivariateGaussianPDFReal x (Δ • (1 : Matrix ι ι ℝ)) y =
      multivariateGaussianPDFReal 0 (Δ • (1 : Matrix ι ι ℝ)) (y - x) := by
    simp only [multivariateGaussianPDFReal_def, sub_zero]
  simp only [r, hshift, multivariateGaussianPDFReal_sub_eq_mul_exp hΔ x y]
  rw [← ENNReal.ofReal_mul hφ, ← ENNReal.ofReal_mul (mul_nonneg hφ hZ)]
  congr 1; rw [mul_assoc, mul_div_cancel₀ _ hZ_ne]

/-- The joint law `(X, Y)` of the isotropic Gaussian channel is `(μ × P_Y)` tilted by
`exp (Δ⁻¹ * ⟪x, y⟫ - Δ⁻¹ * ‖x‖² / 2) / Z(Δ⁻¹, y)`. -/
private theorem compProd_gaussianKernel_eq_withDensity
    (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ] {Δ : ℝ} (hΔ : 0 < Δ) :
    μ ⊗ₘ gaussianKernel 1 Δ =
      (μ.prod (μ ∗ multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ)))).withDensity fun p =>
        ENNReal.ofReal (exp (Δ⁻¹ * inner ℝ p.1 p.2 - Δ⁻¹ * ‖p.1‖ ^ 2 / 2) /
          gaussianChannelZ μ Δ⁻¹ p.2) := by
  set γ := multivariateGaussian (0 : EuclideanSpace ℝ ι) (Δ • (1 : Matrix ι ι ℝ))
  set P := μ ∗ γ
  set r : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (exp (Δ⁻¹ * inner ℝ p.1 p.2 - Δ⁻¹ * ‖p.1‖ ^ 2 / 2) /
      gaussianChannelZ μ Δ⁻¹ p.2)
  have hS : (Δ • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hΔ
  have hZ_m := measurable_gaussianChannelZ μ hΔ
  have hr_meas : Measurable r := by
    refine Measurable.ennreal_ofReal (Measurable.div ?_ (hZ_m.comp measurable_snd))
    fun_prop
  have hslice (x : EuclideanSpace ℝ ι) := gaussianKernel_eq_withDensity_conv μ hΔ x
  ext s hs
  rw [Measure.compProd_apply hs, withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_prod _ (hr_meas.indicator hs).aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [hslice x, withDensity_apply _ (measurable_prodMk_left hs),
    ← lintegral_indicator (measurable_prodMk_left hs)]
  rfl

/-- The output law of the isotropic Gaussian channel with input law `μ` is `μ ∗ N(0, Δ I)`. -/
theorem snd_compProd_gaussianKernel_eq_conv (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] {Δ : ℝ} (hΔ : 0 < Δ) :
    (μ ⊗ₘ gaussianKernel 1 Δ).snd = μ ∗ multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ)) := by
  have hs : √Δ ≠ 0 := (sqrt_pos.2 hΔ).ne'
  rw [Measure.snd_compProd]
  have h1 := bind_gaussianKernel_eq_withDensity_smoothedDensity (μ₀ := μ) (c := 1) hs
  have h2 := conv_multivariateGaussian_eq_withDensity_smoothedDensity (μ₀ := μ) hs
  rw [sq_sqrt hΔ.le] at h1 h2
  exact h1.trans h2.symm

/-- The input coordinate of the Gaussian channel is square integrable when the prior is. -/
theorem memLp_two_fst_compProd_gaussianKernel (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] {Δ : ℝ} (hμ : MemLp id 2 μ) :
    MemLp (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι => p.1) 2 (μ ⊗ₘ gaussianKernel 1 Δ) :=
  hμ.comp_measurePreserving ⟨measurable_fst, by rw [← Measure.fst, Measure.fst_compProd]⟩

/-- The output coordinate of the Gaussian channel is square integrable when the prior is. -/
theorem memLp_two_snd_compProd_gaussianKernel (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] {Δ : ℝ} (hΔ : 0 < Δ) (hμ : MemLp id 2 μ) :
    MemLp (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι => p.2) 2 (μ ⊗ₘ gaussianKernel 1 Δ) :=
  (Measure.memLp_id_conv hμ IsGaussian.memLp_two_id).comp_measurePreserving
    ⟨measurable_snd, by rw [← Measure.snd, snd_compProd_gaussianKernel_eq_conv μ hΔ]⟩

/-- `⟪X, Y⟫` is integrable under the joint law of the Gaussian channel when the prior is square
integrable. -/
theorem integrable_inner_compProd_gaussianKernel (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] {Δ : ℝ} (hΔ : 0 < Δ) (hμ : MemLp id 2 μ) :
    Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι => inner ℝ p.1 p.2)
      (μ ⊗ₘ gaussianKernel 1 Δ) :=
  memLp_one_iff_integrable.1 <| (memLp_two_fst_compProd_gaussianKernel μ hμ).of_bilin
    (fun u v => inner ℝ u v) 1 (memLp_two_snd_compProd_gaussianKernel μ hΔ hμ)
    continuous_inner (.of_forall fun p => by simpa using nnNorm_inner_le_nnNorm _ _)

/-- Under the joint law `μ ⊗ₘ gaussianKernel 1 Δ`, `𝔼⟪X, Y⟫ = 𝔼‖X‖²` (the noise has mean zero). -/
theorem integral_inner_compProd_gaussianKernel (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] {Δ : ℝ} (hΔ : 0 < Δ) (hμ : MemLp id 2 μ) :
    ∫ p, inner ℝ p.1 p.2 ∂(μ ⊗ₘ gaussianKernel 1 Δ) = ∫ x, ‖x‖ ^ 2 ∂μ := by
  have hint_xy := (integrable_inner_compProd_gaussianKernel μ hΔ hμ).const_mul Δ⁻¹
  have hraw := Measure.integral_compProd (hint_xy.const_mul Δ)
  simp_rw [← mul_assoc, mul_inv_cancel₀ hΔ.ne', one_mul] at hraw
  rw [hraw]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have hmean : ∫ y, y ∂gaussianKernel 1 Δ x = x := by
    rw [gaussianKernel_apply, one_smul]
    exact integral_id_multivariateGaussian
  have hint_id : Integrable (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      (gaussianKernel 1 Δ x) := by
    rw [gaussianKernel_apply, one_smul]; exact IsGaussian.integrable_id
  have h := (innerSL ℝ x).integral_comp_comm hint_id
  simpa [hmean, real_inner_self_eq_norm_sq] using h

/-- Under the joint law of the Gaussian channel, `𝔼‖X‖²` is the second moment of the prior. -/
theorem integral_norm_sq_fst_compProd_gaussianKernel (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] {Δ : ℝ} :
    ∫ p, ‖p.1‖ ^ 2 ∂(μ ⊗ₘ gaussianKernel 1 Δ) = ∫ x, ‖x‖ ^ 2 ∂μ := by
  have := integral_map (μ := μ ⊗ₘ gaussianKernel 1 Δ) measurable_fst.aemeasurable
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ ι => ‖x‖ ^ 2).aestronglyMeasurable
  rw [← Measure.fst, Measure.fst_compProd] at this
  exact this.symm

/-- **The log-likelihood ratio of the joint law against the product of its marginals** is, almost
surely under the joint law, `Δ⁻¹ ⟪x, y⟫ - Δ⁻¹ ‖x‖² / 2 - log Z(Δ⁻¹, y)`. -/
theorem llr_compProd_gaussianKernel_ae_eq (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] {Δ : ℝ} (hΔ : 0 < Δ) :
    llr (μ ⊗ₘ gaussianKernel 1 Δ) (μ.prod (μ ∗ multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ)))) =ᵐ[
      μ ⊗ₘ gaussianKernel 1 Δ] fun p =>
      Δ⁻¹ * inner ℝ p.1 p.2 - Δ⁻¹ * ‖p.1‖ ^ 2 / 2 - log (gaussianChannelZ μ Δ⁻¹ p.2) := by
  set γ := multivariateGaussian (0 : EuclideanSpace ℝ ι) (Δ • (1 : Matrix ι ι ℝ))
  set P := μ ∗ γ
  set Q := μ ⊗ₘ gaussianKernel 1 Δ
  set R := μ.prod P
  have hZ_m := measurable_gaussianChannelZ μ hΔ
  have hQR : Q = R.withDensity fun p =>
      ENNReal.ofReal (exp (Δ⁻¹ * inner ℝ p.1 p.2 - Δ⁻¹ * ‖p.1‖ ^ 2 / 2) /
        gaussianChannelZ μ Δ⁻¹ p.2) :=
    compProd_gaussianKernel_eq_withDensity μ hΔ
  have hr_meas : Measurable fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      ENNReal.ofReal (exp (Δ⁻¹ * inner ℝ p.1 p.2 - Δ⁻¹ * ‖p.1‖ ^ 2 / 2) /
        gaussianChannelZ μ Δ⁻¹ p.2) :=
    Measurable.ennreal_ofReal (Measurable.div (by fun_prop) (hZ_m.comp measurable_snd))
  have hac : Q ≪ R := hQR ▸ withDensity_absolutelyContinuous R _
  have hrn := hQR ▸ Measure.rnDeriv_withDensity R hr_meas
  filter_upwards [hac.ae_le hrn] with p hp
  have hZ_pos := gaussianChannelZ_pos μ hΔ p.2
  have hpos : 0 < exp (Δ⁻¹ * inner ℝ p.1 p.2 - Δ⁻¹ * ‖p.1‖ ^ 2 / 2) /
      gaussianChannelZ μ Δ⁻¹ p.2 := div_pos (exp_pos _) hZ_pos
  change log (Q.rnDeriv R p).toReal = _
  rw [hp, ENNReal.toReal_ofReal hpos.le, log_div (exp_pos _).ne' hZ_pos.ne', log_exp]

/-- **Mutual information in terms of free entropy** (Krzakala--Zdeborová, Eq. (7.39), fixing the
sign typo in (7.38)): for any probability prior `μ` on `EuclideanSpace ℝ ι` with `MemLp id 2 μ`
and noise variance `Δ > 0`, `I(X; Y) = (Δ⁻¹ / 2) 𝔼[‖X‖²] - F(Δ⁻¹)`. -/
theorem klDiv_compProd_gaussianKernel_eq_mutualInfo
    (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ] {Δ : ℝ} (hΔ : 0 < Δ)
    (hμ : MemLp id 2 μ) :
    klDiv (μ ⊗ₘ gaussianKernel 1 Δ)
        (μ.prod (μ ∗ multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ)))) =
      ENNReal.ofReal (gaussianChannelMutualInfo μ Δ⁻¹) := by
  have hint := integrable_log_gaussianChannelZ μ hΔ hμ
  set γ := multivariateGaussian (0 : EuclideanSpace ℝ ι) (Δ • (1 : Matrix ι ι ℝ))
  set P := μ ∗ γ
  set Q := μ ⊗ₘ gaussianKernel 1 Δ
  set R := μ.prod P
  have hS : (Δ • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hΔ
  have hZ_m := measurable_gaussianChannelZ μ hΔ
  have hQR : Q = R.withDensity fun p =>
      ENNReal.ofReal (exp (Δ⁻¹ * inner ℝ p.1 p.2 - Δ⁻¹ * ‖p.1‖ ^ 2 / 2) /
        gaussianChannelZ μ Δ⁻¹ p.2) :=
    compProd_gaussianKernel_eq_withDensity μ hΔ
  have hac : Q ≪ R := hQR ▸ withDensity_absolutelyContinuous R _
  have hllr := llr_compProd_gaussianKernel_ae_eq μ hΔ
  have hsnd : Q.snd = P := snd_compProd_gaussianKernel_eq_conv μ hΔ
  have hL2_x : MemLp (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι => p.1) 2 Q :=
    memLp_two_fst_compProd_gaussianKernel μ hμ
  have hint_xy : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      Δ⁻¹ * inner ℝ p.1 p.2) Q := (integrable_inner_compProd_gaussianKernel μ hΔ hμ).const_mul _
  have hint_x2 : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      Δ⁻¹ * ‖p.1‖ ^ 2 / 2) Q :=
    ((hL2_x.integrable_norm_pow two_ne_zero).const_mul _).div_const 2
  have hmp_snd : MeasurePreserving Prod.snd Q P := ⟨measurable_snd, by rw [← Measure.snd, hsnd]⟩
  have hint_log : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      log (gaussianChannelZ μ Δ⁻¹ p.2)) Q :=
    hmp_snd.integrable_comp_of_integrable hint
  have hI_xy : ∫ p, inner ℝ p.1 p.2 ∂Q = ∫ x, ‖x‖ ^ 2 ∂μ :=
    integral_inner_compProd_gaussianKernel μ hΔ hμ
  have hI_x2 : ∫ p, ‖p.1‖ ^ 2 ∂Q = ∫ x, ‖x‖ ^ 2 ∂μ :=
    integral_norm_sq_fst_compProd_gaussianKernel μ
  have hI_log : ∫ p, log (gaussianChannelZ μ Δ⁻¹ p.2) ∂Q = gaussianChannelFreeEntropy μ Δ⁻¹ := by
    rw [gaussianChannelFreeEntropy_def, inv_inv]
    exact (integral_map (μ := Q) measurable_snd.aemeasurable
      (hsnd.symm ▸ hint).aestronglyMeasurable).symm.trans (by rw [← Measure.snd, hsnd])
  have h_int_llr : Integrable (llr Q R) Q :=
    ((hint_xy.sub hint_x2).sub hint_log).congr hllr.symm
  have h_val : ∫ p, llr Q R p ∂Q = gaussianChannelMutualInfo μ Δ⁻¹ := by
    rw [integral_congr_ae hllr]
    have h1 := integral_sub (hint_xy.sub hint_x2) hint_log
    have h2 := integral_sub hint_xy hint_x2
    dsimp only [Pi.sub_apply] at h1 h2
    rw [h1, h2, integral_const_mul, integral_div, integral_const_mul,
      hI_xy, hI_x2, hI_log, gaussianChannelMutualInfo_def]
    ring
  have hkl_real : (klDiv Q R).toReal = gaussianChannelMutualInfo μ Δ⁻¹ := by
    rw [toReal_klDiv_of_measure_eq hac (by simp), h_val]
  have hne : klDiv Q R ≠ ⊤ := by
    rw [klDiv_ne_top_iff]; exact ⟨hac, h_int_llr⟩
  rw [← hkl_real, ENNReal.ofReal_toReal hne]

/-! ### Exercise 7.1: Gaussian differential entropy and conditional entropy -/

/-- The Mahalanobis quadratic form of `N(e m, v • 1)` on `EuclideanSpace ℝ (Fin 1)`, transported
by a linear isometry `e` from `ℝ`, is `v⁻¹ (x - m)²`. -/
theorem inner_inv_smul_one_toEuclideanLin_eq (e : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)) {v : ℝ}
    (hv : 0 < v) (x m : ℝ) :
    inner ℝ (e x - e m)
        ((v • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹.toEuclideanLin (e x - e m)) =
      v⁻¹ * (x - m) ^ 2 := by
  have hinv : (v • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = v⁻¹ • 1 := by
    have h := Matrix.inv_smul' (Units.mk0 v hv.ne')
      (A := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (by simp)
    simpa [Units.smul_def] using h
  rw [hinv, map_smul, LinearMap.smul_apply, inner_smul_right]
  congr 1
  rw [show (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin = LinearMap.id by
        ext z i; simp [Matrix.toEuclideanLin],
      LinearMap.id_apply, ← map_sub e x m, real_inner_self_eq_norm_sq, e.norm_map,
      Real.norm_eq_abs, sq_abs]

/-- `x ^ (-1 / 2) = (√x)⁻¹` for `0 ≤ x`: the normalising power of a one-dimensional Gaussian. -/
private lemma rpow_neg_one_div_two_eq_inv_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ (-(1 : ℝ) / 2) = (√x)⁻¹ := by
  rw [show (-(1 : ℝ) / 2) = -(1 / 2) by ring, Real.rpow_neg hx, ← Real.sqrt_eq_rpow]

/-- **A real Gaussian transported by a linear isometry onto `EuclideanSpace ℝ (Fin 1)`** is the
multivariate Gaussian with covariance `v • 1` centred at the image of the mean. -/
theorem map_gaussianReal_linearIsometryEquiv (e : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)) (m : ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal m v).map e =
      multivariateGaussian (e m) ((v : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  have hvpos : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have hS : ((v : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef := Matrix.PosDef.one.smul hvpos
  have he_mp : MeasurePreserving e volume volume := e.measurePreserving
  have hpdf : (gaussianReal m v).map e =
      volume.withDensity (multivariateGaussianPDF (e m) ((v : ℝ) • 1)) := by
    rw [gaussianReal_of_var_ne_zero m hv]
    ext s hs
    rw [Measure.map_apply e.continuous.measurable hs,
      withDensity_apply _ (e.continuous.measurable hs),
      withDensity_apply _ hs, ← he_mp.setLIntegral_comp_preimage_emb
        e.toHomeomorph.measurableEmbedding (multivariateGaussianPDF (e m) ((v : ℝ) • 1)) s]
    refine setLIntegral_congr_fun (e.continuous.measurable hs) fun x _ => ?_
    have hnorm := inner_inv_smul_one_toEuclideanLin_eq e hvpos x m
    simp only [gaussianPDF_def, gaussianPDFReal, multivariateGaussianPDF_def,
      multivariateGaussianPDFReal_def, hnorm, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin, pow_one, Nat.cast_one]
    rw [rpow_neg_one_div_two_eq_inv_sqrt (by positivity),
      rpow_neg_one_div_two_eq_inv_sqrt hvpos.le, Real.sqrt_mul (by positivity : 0 ≤ 2 * π)]
    congr 1; ring_nf
  rw [hpdf, ← multivariateGaussian_eq_withDensity hS (e m)]

/-- **Differential entropy of a nondegenerate real Gaussian** (Krzakala--Zdeborová, Exercise 7.1):
for `v ≠ 0`, `h(N(m, v)) = (1 / 2) log (2 π e v)`. -/
theorem differentialEntropy_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    differentialEntropy (gaussianReal m v) = ((log (2 * π * exp 1 * v) / 2 : ℝ) : EReal) := by
  have hvpos : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have hS : ((v : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef := Matrix.PosDef.one.smul hvpos
  let e : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    LinearEquiv.isometryOfInner
      ((LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
        (EuclideanSpace.equiv (Fin 1) ℝ).symm.toLinearEquiv)
      fun x y => by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  let em : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) := e.toHomeomorph.toMeasurableEquiv
  have he_mp : MeasurePreserving e volume volume := e.measurePreserving
  have hmap := map_gaussianReal_linearIsometryEquiv e m hv
  have h := differentialEntropy_multivariateGaussian hS (e m)
  rw [← hmap] at h
  have hinv := em.internalEnergy_map (U := fun r => r * Real.log r)
    (m := volume) (μ := gaussianReal m v)
  have hmap_vol : volume.map em = volume := he_mp.map_eq
  rw [hmap_vol] at hinv
  change differentialEntropy (gaussianReal m v) = _
  simp only [differentialEntropy_eq_neg_boltzmannEntropy, boltzmannEntropy_def] at h ⊢
  simpa [pow_one, mul_assoc] using (congrArg Neg.neg hinv).symm.trans h

/-- **Conditional differential entropy of an additive Gaussian channel** (Krzakala--Zdeborová,
Exercise 7.1, fixing the printed typo `H(X | Y)` for `H(Y | X)`): for every `x` and `Δ > 0`,
`h(gaussianKernel 1 Δ x) = (d / 2) log (2 π e Δ)`. -/
theorem differentialEntropy_gaussianKernel_eq_const {Δ : ℝ} (hΔ : 0 < Δ)
    (x : EuclideanSpace ℝ ι) :
    differentialEntropy (gaussianKernel 1 Δ x) =
      (((Fintype.card ι : ℝ) * log (2 * π * exp 1 * Δ) / 2 : ℝ) : EReal) := by
  rw [gaussianKernel_apply, one_smul,
    differentialEntropy_multivariateGaussian (Matrix.PosDef.one.smul hΔ) x]
  simp only [Matrix.det_smul, Matrix.det_one, mul_one, ← mul_pow, log_pow]

end Channel

end ProbabilityTheory
