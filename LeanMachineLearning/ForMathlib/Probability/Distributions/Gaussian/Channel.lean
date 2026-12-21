/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianPoincareRademacher
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import TauCeti.InformationTheory.DifferentialEntropy.Gaussian
public import TauCeti.InformationTheory.KullbackLeibler.ChainRule
public import TauCeti.InformationTheory.KullbackLeibler.WithDensity
public import TauCeti.Probability.DenoisingDiffusion.Tweedie
public import TauCeti.Probability.Kernel.Posterior

/-!
# Additive Gaussian channels, posteriors, free entropy, and mutual information

This file formalizes Sections 7.2.1, 7.2.3, and Exercise 7.1 of Krzakala--Zdeborová,
*Statistical physics of inference*, built directly on Tau Ceti's isotropic Gaussian channel
(`TauCeti.Probability.gaussianKernel`, `smoothedDensity`, `gaussianPosterior`) and differential
entropy (`TauCeti.differentialEntropy`):

* **Section 7.2.1 (three scalar posteriors from `N` i.i.d. observations `y i = x + √Δ z i`):**
  - `posterior_rademacher_gaussianObs`: Rademacher prior `±1` with probability `1/2` gives the
    sigmoid posterior `Real.sigmoid (2 * x * (∑ i, y i) / Δ)` (Eq. (7.7)).
  - `posterior_gaussian_gaussianObs`: Gaussian prior `N(m, u)` gives the conjugate Gaussian
    posterior `N((u * ∑ y + Δ * m) / (N * u + Δ), u * Δ / (N * u + Δ))` (Eq. (7.9)).
  - `posterior_gaussBernoulli_gaussianObs`: sparse Gauss--Bernoulli prior `(1 - ρ) δ₀ + ρ N(0, 1)`
    gives the exact mixture posterior (Eq. (7.10), fixing the missing `1 / (2 Δ (N + Δ))` factor
    in the printed first denominator).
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

## References

* F. Krzakala and L. Zdeborová, *Statistical physics of inference*, Chapter 7, Sections 7.2.1,
  7.2.3, and Exercise 7.1.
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
    rw [Matrix.inv_smul _ hΔ.ne', inv_one]
  have hnorm (z : EuclideanSpace ℝ ι) :
      inner ℝ (z - 0) ((Δ • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (z - 0)) = Δ⁻¹ * ‖z‖ ^ 2 := by
    simp [hinv, map_smul, inner_smul_right, real_inner_self_eq_norm_sq]
  simp only [multivariateGaussianPDFReal, hnorm, norm_sub_sq_real, mul_assoc]
  rw [← exp_add]
  congr 2
  rw [real_inner_comm]
  ring

/-- The smoothed density factors as the noise density times `gaussianChannelZ`. -/
theorem smoothedDensity_eq_mul_gaussianChannelZ (μ : Measure (EuclideanSpace ℝ ι))
    {Δ : ℝ} (hΔ : 0 < Δ) (y : EuclideanSpace ℝ ι) :
    smoothedDensity μ 1 (√Δ) y =
      multivariateGaussianPDFReal 0 (Δ • (1 : Matrix ι ι ℝ)) y *
        gaussianChannelZ μ Δ⁻¹ y := by
  simp only [smoothedDensity, one_smul, sq_sqrt hΔ.le, gaussianChannelZ_def]
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x =>
    multivariateGaussianPDFReal_sub_eq_mul_exp hΔ x y)

/-- `gaussianChannelZ μ Δ⁻¹ y` is strictly positive for any finite nonzero prior `μ` and
`Δ > 0`. -/
theorem gaussianChannelZ_pos (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] [NeZero μ]
    {Δ : ℝ} (hΔ : 0 < Δ) (y : EuclideanSpace ℝ ι) :
    0 < gaussianChannelZ μ Δ⁻¹ y := by
  have hs : √Δ ≠ 0 := (sqrt_pos.2 hΔ).ne'
  have hp : 0 < smoothedDensity μ 1 (√Δ) y := smoothedDensity_pos (c := 1) hs y
  have hφ : 0 < multivariateGaussianPDFReal 0 (Δ • (1 : Matrix ι ι ℝ)) y :=
    multivariateGaussianPDFReal_pos _ (Matrix.PosDef.one.smul hΔ) y
  rw [smoothedDensity_eq_mul_gaussianChannelZ μ hΔ y] at hp
  exact pos_of_mul_pos_right hp hφ.le

/-- The output law `μ ∗ N(0, Δ I)` is `N(0, Δ I)` tilted by the likelihood ratio
`gaussianChannelZ μ Δ⁻¹`. -/
theorem conv_multivariateGaussian_eq_withDensity_gaussianChannelZ
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] {Δ : ℝ} (hΔ : 0 < Δ) :
    μ ∗ multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ)) =
      (multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))).withDensity
        fun y => ENNReal.ofReal (gaussianChannelZ μ Δ⁻¹ y) := by
  set γ := multivariateGaussian (0 : EuclideanSpace ℝ ι) (Δ • (1 : Matrix ι ι ℝ))
  have hs : √Δ ≠ 0 := (sqrt_pos.2 hΔ).ne'
  have hconv := conv_multivariateGaussian_eq_withDensity_smoothedDensity (μ₀ := μ) hs
  rw [sq_sqrt hΔ.le] at hconv
  have hγ : γ = volume.withDensity fun y =>
      ENNReal.ofReal (multivariateGaussianPDFReal 0 (Δ • (1 : Matrix ι ι ℝ)) y) :=
    multivariateGaussian_eq_withDensity_pdf 0 (Matrix.PosDef.one.smul hΔ)
  rw [hconv, hγ, ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  congr 1; ext y
  rw [smoothedDensity_eq_mul_gaussianChannelZ μ hΔ y,
    ENNReal.ofReal_mul (multivariateGaussianPDFReal_pos _ (Matrix.PosDef.one.smul hΔ) y).le]

/-- The Radon--Nikodym derivative of `μ ∗ N(0, Δ I)` with respect to `N(0, Δ I)` is
`gaussianChannelZ μ Δ⁻¹` almost everywhere. -/
theorem rnDeriv_conv_multivariateGaussian_ae_eq
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] {Δ : ℝ} (hΔ : 0 < Δ) :
    (μ ∗ multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))).rnDeriv
        (multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))) =ᵐ[
      multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))]
      fun y => ENNReal.ofReal (gaussianChannelZ μ Δ⁻¹ y) := by
  rw [conv_multivariateGaussian_eq_withDensity_gaussianChannelZ μ hΔ]
  exact Measure.rnDeriv_withDensity _ (by fun_prop)

/-- **Free entropy equals KL divergence** (Krzakala--Zdeborová, Eq. (7.34)): for any probability
prior `μ` on `EuclideanSpace ℝ ι` and noise variance `Δ > 0`,
`D_KL(μ ∗ N(0, Δ I) || N(0, Δ I)) = ENNReal.ofReal (F(Δ⁻¹))`, provided `log Z` is integrable under
the output law. -/
theorem klDiv_conv_multivariateGaussian_eq_freeEntropy
    (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ] {Δ : ℝ} (hΔ : 0 < Δ)
    (hint : Integrable (fun y => log (gaussianChannelZ μ Δ⁻¹ y))
      (μ ∗ multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ)))) :
    klDiv (μ ∗ multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ)))
        (multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))) =
      ENNReal.ofReal (gaussianChannelFreeEntropy μ Δ⁻¹) := by
  set γ := multivariateGaussian (0 : EuclideanSpace ℝ ι) (Δ • (1 : Matrix ι ι ℝ))
  set P := μ ∗ γ
  have hac : P ≪ γ := by
    rw [conv_multivariateGaussian_eq_withDensity_gaussianChannelZ μ hΔ]
    exact withDensity_absolutelyContinuous _ _
  have hllr : llr P γ =ᵐ[P] fun y => log (gaussianChannelZ μ Δ⁻¹ y) := by
    filter_upwards [hac.ae_le (rnDeriv_conv_multivariateGaussian_ae_eq μ hΔ)] with y hy
    rw [llr_def, hy, ENNReal.toReal_ofReal (gaussianChannelZ_pos μ hΔ y).le]
  rw [klDiv_of_ac_of_integrable hac (hint.congr hllr.symm), probReal_univ, probReal_univ,
    add_sub_cancel_right, integral_congr_ae hllr, gaussianChannelFreeEntropy_def]

/-- **Differential entropy of a Gaussian-noised output** (Krzakala--Zdeborová, Eq. (7.35)):
for any probability prior `μ` on `EuclideanSpace ℝ ι` with `MemLp id 2 μ` and noise variance
`Δ > 0`, `h(Y) = 𝔼[‖Y‖²] / (2 Δ) + (d / 2) log (2 π Δ) - F(Δ⁻¹)`. -/
theorem differentialEntropy_conv_multivariateGaussian_eq
    (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ] {Δ : ℝ} (hΔ : 0 < Δ)
    (hμ : MemLp id 2 μ)
    (hint : Integrable (fun y => log (gaussianChannelZ μ Δ⁻¹ y))
      (μ ∗ multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ)))) :
    differentialEntropy (μ ∗ multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))) =
      (((∫ y, ‖y‖ ^ 2 ∂(μ ∗ multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ)))) / (2 * Δ) +
        (Fintype.card ι : ℝ) * log (2 * π * Δ) / 2 -
        gaussianChannelFreeEntropy μ Δ⁻¹ : ℝ) : EReal) := by
  set γ := multivariateGaussian (0 : EuclideanSpace ℝ ι) (Δ • (1 : Matrix ι ι ℝ))
  set P := μ ∗ γ
  have hP2 : MemLp id 2 P := Measure.memLp_id_conv hμ IsGaussian.memLp_two_id
  have hS : (Δ • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hΔ
  have hkl := klDiv_multivariateGaussian_eq_sub_differentialEntropy hP2 hS 0
  have hdet : (Δ • (1 : Matrix ι ι ℝ)).det = Δ ^ Fintype.card ι := by
    simp [Matrix.det_smul]
  have hinv : (Δ • (1 : Matrix ι ι ℝ))⁻¹ = Δ⁻¹ • (1 : Matrix ι ι ℝ) := by
    rw [Matrix.inv_smul _ hΔ.ne', inv_one]
  have hquad : ∫ y, inner ℝ (y - 0) ((Δ • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (y - 0)) ∂P =
      Δ⁻¹ * ∫ y, ‖y‖ ^ 2 ∂P := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp [hinv, map_smul, inner_smul_right, real_inner_self_eq_norm_sq]
  have hlog : log ((2 * π) ^ Fintype.card ι * (Δ • (1 : Matrix ι ι ℝ)).det) / 2 =
      (Fintype.card ι : ℝ) * log (2 * π * Δ) / 2 := by
    rw [hdet, ← mul_pow, log_pow]
  have hleft : (klDiv P γ : EReal) = ((gaussianChannelFreeEntropy μ Δ⁻¹ : ℝ) : EReal) := by
    rw [klDiv_conv_multivariateGaussian_eq_freeEntropy μ hΔ hint,
      EReal.coe_ennreal_ofReal (by
        have h0 : 0 ≤ (klDiv P γ).toReal := ENNReal.toReal_nonneg
        rw [klDiv_conv_multivariateGaussian_eq_freeEntropy μ hΔ hint] at h0
        by_contra hlt; push_neg at hlt
        exact not_lt.2 (EReal.coe_nonneg.1 (by simp)) hlt)]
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

/-- **Mutual information in terms of free entropy** (Krzakala--Zdeborová, Eq. (7.39), fixing the
sign typo in (7.38)): for any probability prior `μ` on `EuclideanSpace ℝ ι` with `MemLp id 2 μ`
and noise variance `Δ > 0`, `I(X; Y) = (Δ⁻¹ / 2) 𝔼[‖X‖²] - F(Δ⁻¹)`. -/
theorem klDiv_compProd_gaussianKernel_eq_mutualInfo
    (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ] {Δ : ℝ} (hΔ : 0 < Δ)
    (hμ : MemLp id 2 μ)
    (hint : Integrable (fun y => log (gaussianChannelZ μ Δ⁻¹ y))
      (μ ∗ multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ)))) :
    klDiv (μ ⊗ₘ gaussianKernel 1 Δ)
        (μ.prod (μ ∗ multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ)))) =
      ENNReal.ofReal (gaussianChannelMutualInfo μ Δ⁻¹) := by
  set γ := multivariateGaussian (0 : EuclideanSpace ℝ ι) (Δ • (1 : Matrix ι ι ℝ))
  set P := μ ∗ γ
  set Q := μ ⊗ₘ gaussianKernel 1 Δ
  set R := μ.prod P
  set r : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (exp (Δ⁻¹ * inner ℝ p.1 p.2 - Δ⁻¹ * ‖p.1‖ ^ 2 / 2) /
      gaussianChannelZ μ Δ⁻¹ p.2)
  have hS : (Δ • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hΔ
  have hZ_pos (y) : 0 < gaussianChannelZ μ Δ⁻¹ y := gaussianChannelZ_pos μ hΔ y
  have hr_meas : Measurable r := by
    have hZ_meas : Measurable fun y => gaussianChannelZ μ Δ⁻¹ y := by
      simp_rw [gaussianChannelZ_def]
      exact (by fun_prop : Measurable fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
        exp (Δ⁻¹ * inner ℝ p.2 p.1 - Δ⁻¹ * ‖p.2‖ ^ 2 / 2)).stronglyMeasurable.integral_prod_right'
        |>.measurable
    fun_prop
  have hQR : Q = R.withDensity r := by
    have hslice (x : EuclideanSpace ℝ ι) :
        gaussianKernel 1 Δ x = P.withDensity fun y => r (x, y) := by
      rw [gaussianKernel_apply, one_smul, multivariateGaussian_eq_withDensity hS x,
        conv_multivariateGaussian_eq_withDensity_gaussianChannelZ μ hΔ,
        multivariateGaussian_eq_withDensity hS 0,
        ← withDensity_mul _ (by fun_prop) (by fun_prop),
        ← withDensity_mul _ (by fun_prop) (by fun_prop)]
      congr 1; ext y
      have hφ := (multivariateGaussianPDFReal_pos 0 hS y).le
      have hZ := (hZ_pos y).le
      simp only [Pi.mul_apply, r, multivariateGaussianPDFReal_sub_eq_mul_exp hΔ x y,
        ← ENNReal.ofReal_mul (mul_nonneg hφ hZ), ← ENNReal.ofReal_mul hφ]
      congr 1; field_simp
    ext s hs
    rw [Measure.compProd_apply hs, withDensity_apply _ hs,
      lintegral_prod _ (hr_meas.indicator hs).aemeasurable]
    refine lintegral_congr fun x => ?_
    rw [hslice x, withDensity_apply _ (measurable_prodMk_left hs),
      ← lintegral_indicator (measurable_prodMk_left hs)]
    rfl
  have hac : Q ≪ R := hQR ▸ withDensity_absolutelyContinuous R r
  have hllr : llr Q R =ᵐ[Q] fun p =>
      Δ⁻¹ * inner ℝ p.1 p.2 - Δ⁻¹ * ‖p.1‖ ^ 2 / 2 - log (gaussianChannelZ μ Δ⁻¹ p.2) := by
    have hrn : Q.rnDeriv R =ᵐ[R] r := hQR ▸ Measure.rnDeriv_withDensity R hr_meas
    filter_upwards [hac.ae_le hrn] with p hp
    have hpos : 0 < exp (Δ⁻¹ * inner ℝ p.1 p.2 - Δ⁻¹ * ‖p.1‖ ^ 2 / 2) /
        gaussianChannelZ μ Δ⁻¹ p.2 := div_pos (exp_pos _) (hZ_pos p.2)
    rw [llr_def, hp, ENNReal.toReal_ofReal hpos.le, log_div (exp_pos _).ne' (hZ_pos p.2).ne',
      log_exp]
  have hsnd : Q.snd = P := by
    rw [Measure.snd_compProd, ← conv_multivariateGaussian_eq_withDensity_gaussianChannelZ μ hΔ]
    exact Measure.bind_congr_right fun x => by simp [gaussianKernel_apply, one_smul]
  have hL2_x : MemLp (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι => p.1) 2 Q :=
    hμ.comp_measurePreserving ⟨measurable_fst, by rw [← Measure.fst, Measure.fst_compProd]⟩
  have hL2_y : MemLp (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι => p.2) 2 Q :=
    (Measure.memLp_id_conv hμ IsGaussian.memLp_two_id).comp_measurePreserving
      ⟨measurable_snd, by rw [← Measure.snd, hsnd]⟩
  have hint_xy : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      Δ⁻¹ * inner ℝ p.1 p.2) Q :=
    (memLp_one_iff_integrable.1 <| hL2_x.of_bilin (fun u v => inner ℝ u v) 1 hL2_y
      continuous_inner (.of_forall fun p => by simpa using nnNorm_inner_le_nnNorm _ _)).const_mul _
  have hint_x2 : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      Δ⁻¹ * ‖p.1‖ ^ 2 / 2) Q :=
    ((hL2_x.integrable_norm_pow two_ne_zero).const_mul _).div_const 2
  have hint_log : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      log (gaussianChannelZ μ Δ⁻¹ p.2)) Q := by
    have : P = Q.snd := hsnd.symm
    exact (this ▸ hint).comp_measurePreserving ⟨measurable_snd, by rw [← Measure.snd, hsnd]⟩
  have hI_xy : ∫ p, inner ℝ p.1 p.2 ∂Q = ∫ x, ‖x‖ ^ 2 ∂μ := by
    have hraw := Measure.integral_compProd (hint_xy.const_mul Δ)
    simp_rw [← mul_assoc, mul_inv_cancel₀ hΔ.ne', one_mul] at hraw
    rw [hraw]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have hmean : ∫ y, y ∂gaussianKernel 1 Δ x = x := by
      rw [gaussianKernel_apply, one_smul]
      exact integral_id_multivariateGaussian x hS.posSemidef
    have h := (innerSL ℝ x).integral_comp_comm
      (by rw [gaussianKernel_apply, one_smul]; exact IsGaussian.integrable_id)
    simpa [hmean, real_inner_self_eq_norm_sq] using h
  have hI_x2 : ∫ p, ‖p.1‖ ^ 2 ∂Q = ∫ x, ‖x‖ ^ 2 ∂μ := by
    have := integral_map (μ := Q) measurable_fst.aemeasurable
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ ι => ‖x‖ ^ 2).aestronglyMeasurable
    rw [← Measure.fst, Measure.fst_compProd] at this
    exact this.symm
  have hI_log : ∫ p, log (gaussianChannelZ μ Δ⁻¹ p.2) ∂Q = gaussianChannelFreeEntropy μ Δ⁻¹ := by
    rw [gaussianChannelFreeEntropy_def]
    have hmap : ∫ p, log (gaussianChannelZ μ Δ⁻¹ p.2) ∂Q =
        ∫ y, log (gaussianChannelZ μ Δ⁻¹ y) ∂Q.snd :=
      (integral_map (μ := Q) measurable_snd.aemeasurable
        (hsnd.symm ▸ hint).aestronglyMeasurable).symm
    rw [hmap, hsnd]
  have h_int_llr : Integrable (llr Q R) Q :=
    ((hint_xy.sub hint_x2).sub hint_log).congr hllr.symm
  have h_val : ∫ p, llr Q R p ∂Q = gaussianChannelMutualInfo μ Δ⁻¹ := by
    rw [integral_congr_ae hllr, integral_sub (hint_xy.sub hint_x2) hint_log,
      integral_sub hint_xy hint_x2, integral_const_mul, integral_div, integral_const_mul,
      hI_xy, hI_x2, hI_log, gaussianChannelMutualInfo_def]
    ring
  have hkl_real : (klDiv Q R).toReal = gaussianChannelMutualInfo μ Δ⁻¹ := by
    rw [toReal_klDiv_of_measure_eq hac (by simp), h_val]
  have hne : klDiv Q R ≠ ⊤ := by
    rw [klDiv_ne_top_iff]; exact ⟨hac, h_int_llr⟩
  rw [← hkl_real, ENNReal.ofReal_toReal hne]

/-! ### Exercise 7.1: Gaussian differential entropy and conditional entropy -/

/-- **Differential entropy of a nondegenerate real Gaussian** (Krzakala--Zdeborová, Exercise 7.1):
for `v ≠ 0`, `h(N(m, v)) = (1 / 2) log (2 π e v)`. -/
theorem differentialEntropy_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    differentialEntropy (gaussianReal m v) = ((log (2 * π * exp 1 * v) / 2 : ℝ) : EReal) := by
  have hvpos : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have hS : ((v : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef := Matrix.PosDef.one.smul hvpos
  let e : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.toLinearEquiv.isometryOfInner fun x y => by
      simp [EuclideanSpace.inner_eq_star_dotProduct]
  have he_mp : MeasurePreserving e volume volume := e.measurePreserving
  have hmap : (gaussianReal m v).map e =
      multivariateGaussian (e m) ((v : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    have h1 : (gaussianReal m v).map e =
        (gaussianReal m v).map (fun x : ℝ => EuclideanSpace.single (0 : Fin 1) x) := by
      congr 1; funext x; ext i; fin_cases i; simp [e]
    rw [h1]
    have hpdf : (gaussianReal m v).map e =
        volume.withDensity (multivariateGaussianPDF (e m) ((v : ℝ) • 1)) := by
      have hG := gaussianReal_of_var_ne_zero m hv
      have hM : MeasurePreserving e volume volume := he_mp
      rw [← h1, hG]
      ext s hs
      rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable.preimage hs),
        withDensity_apply _ hs, ← hM.setLIntegral_comp_preimage_emb e.toHomeomorph.measurableEmbedding]
      refine setLIntegral_congr_fun (e.measurable.preimage hs) fun x _ => ?_
      simp [gaussianPDF, gaussianPDFReal, multivariateGaussianPDF, multivariateGaussianPDFReal,
        Matrix.det_smul, Matrix.inv_smul _ hvpos.ne', EuclideanSpace.inner_eq_star_dotProduct,
        e, Real.rpow_neg (by positivity : 0 ≤ 2 * π), Real.rpow_neg hvpos.le,
        ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity : 0 ≤ 2 * π)]
      ring_nf
    rw [hpdf, ← multivariateGaussian_eq_withDensity hS (e m)]
  have h := differentialEntropy_multivariateGaussian hS (e m)
  rw [← hmap] at h
  have hinv := differentialEntropy_map_of_measurePreserving (e := e.toHomeomorph.toMeasurableEquiv)
    he_mp (gaussianReal m v)
  simpa [Matrix.det_smul, pow_one, mul_assoc] using hinv.symm.trans h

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
