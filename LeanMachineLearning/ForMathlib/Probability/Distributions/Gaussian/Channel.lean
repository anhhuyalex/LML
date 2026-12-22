/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianPoincareRademacher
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
`LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Posteriors`.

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
private theorem measurable_gaussianChannelZ (μ : Measure (EuclideanSpace ℝ ι)) [SFinite μ]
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
  have hac : μ ∗ multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ)) ≪
      multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ)) := by
    rw [conv_multivariateGaussian_eq_withDensity_gaussianChannelZ μ hΔ]
    exact withDensity_absolutelyContinuous _ _
  have hllr : llr (μ ∗ multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ)))
      (multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))) =ᵐ[
        μ ∗ multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))]
      fun y => log (gaussianChannelZ μ Δ⁻¹ y) := by
    filter_upwards [hac.ae_le (rnDeriv_conv_multivariateGaussian_ae_eq μ hΔ)] with y hy
    change log ((μ ∗ multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))).rnDeriv
      (multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))) y).toReal = _
    rw [hy, ENNReal.toReal_ofReal (gaussianChannelZ_pos μ hΔ y).le]
  rw [klDiv_of_ac_of_integrable hac (hint.congr hllr.symm), probReal_univ, probReal_univ,
    add_sub_cancel_right, integral_congr_ae hllr, gaussianChannelFreeEntropy_def, inv_inv]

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
  have hac : P ≪ γ := by
    change μ ∗ multivariateGaussian 0 (Δ • 1) ≪ multivariateGaussian 0 (Δ • 1)
    rw [conv_multivariateGaussian_eq_withDensity_gaussianChannelZ μ hΔ]
    exact withDensity_absolutelyContinuous _ _
  have hllr : llr P γ =ᵐ[P] fun y => log (gaussianChannelZ μ Δ⁻¹ y) := by
    filter_upwards [hac.ae_le (rnDeriv_conv_multivariateGaussian_ae_eq μ hΔ)] with y hy
    have hZ := (gaussianChannelZ_pos μ hΔ y).le
    change log ((P.rnDeriv γ y).toReal) = _
    rw [show P.rnDeriv γ y = ENNReal.ofReal (gaussianChannelZ μ Δ⁻¹ y) from hy,
      ENNReal.toReal_ofReal hZ]
  have hF_nn : 0 ≤ gaussianChannelFreeEntropy μ Δ⁻¹ := by
    have hval : (klDiv P γ).toReal = gaussianChannelFreeEntropy μ Δ⁻¹ := by
      rw [toReal_klDiv hac (hint.congr hllr.symm), probReal_univ, probReal_univ,
        integral_congr_ae hllr, gaussianChannelFreeEntropy_def, inv_inv]
      ring
    rw [← hval]
    exact ENNReal.toReal_nonneg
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
  have hslice (x : EuclideanSpace ℝ ι) :
      gaussianKernel 1 Δ x = P.withDensity fun y => r (x, y) := by
    have hP : P = γ.withDensity fun y => ENNReal.ofReal (gaussianChannelZ μ Δ⁻¹ y) :=
      conv_multivariateGaussian_eq_withDensity_gaussianChannelZ μ hΔ
    have hγ : γ = volume.withDensity fun y =>
        ENNReal.ofReal (multivariateGaussianPDFReal 0 (Δ • (1 : Matrix ι ι ℝ)) y) := by
      change multivariateGaussian 0 (Δ • 1) = _
      rw [multivariateGaussian_eq_withDensity hS 0]
      exact congrArg (volume.withDensity ·) (multivariateGaussianPDF_def _ _)
    have hφ_m : Measurable (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ ι)
        (Δ • (1 : Matrix ι ι ℝ))) := (continuous_multivariateGaussianPDFReal _ _).measurable
    have hgx : multivariateGaussian x (Δ • (1 : Matrix ι ι ℝ)) =
        volume.withDensity fun y =>
          ENNReal.ofReal (multivariateGaussianPDFReal x (Δ • (1 : Matrix ι ι ℝ)) y) := by
      rw [multivariateGaussian_eq_withDensity hS x]
      exact congrArg (volume.withDensity ·) (multivariateGaussianPDF_def _ _)
    have hrx_m : Measurable fun y => r (x, y) := hr_meas.comp measurable_prodMk_left
    rw [gaussianKernel_apply, one_smul, hgx, hP, hγ]
    rw [← withDensity_mul _ hφ_m.ennreal_ofReal hZ_m.ennreal_ofReal,
      ← withDensity_mul _ (hφ_m.ennreal_ofReal.mul hZ_m.ennreal_ofReal) hrx_m]
    refine congrArg (volume.withDensity ·) (funext fun y => ?_)
    have hφ := (multivariateGaussianPDFReal_pos hS.det_pos 0 y).le
    have hZ := (gaussianChannelZ_pos μ hΔ y).le
    have hZ_ne := (gaussianChannelZ_pos μ hΔ y).ne'
    change ENNReal.ofReal (multivariateGaussianPDFReal x (Δ • 1) y) =
      ENNReal.ofReal (multivariateGaussianPDFReal 0 (Δ • 1) y) *
        ENNReal.ofReal (gaussianChannelZ μ Δ⁻¹ y) * r (x, y)
    have hshift : multivariateGaussianPDFReal x (Δ • (1 : Matrix ι ι ℝ)) y =
        multivariateGaussianPDFReal 0 (Δ • (1 : Matrix ι ι ℝ)) (y - x) := by
      simp only [multivariateGaussianPDFReal_def, sub_zero]
    simp only [r, hshift, multivariateGaussianPDFReal_sub_eq_mul_exp hΔ x y]
    rw [← ENNReal.ofReal_mul hφ, ← ENNReal.ofReal_mul (mul_nonneg hφ hZ)]
    congr 1; rw [mul_assoc, mul_div_cancel₀ _ hZ_ne]
  ext s hs
  rw [Measure.compProd_apply hs, withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_prod _ (hr_meas.indicator hs).aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [hslice x, withDensity_apply _ (measurable_prodMk_left hs),
    ← lintegral_indicator (measurable_prodMk_left hs)]
  rfl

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
  have hS : (Δ • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hΔ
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
  have hllr : llr Q R =ᵐ[Q] fun p =>
      Δ⁻¹ * inner ℝ p.1 p.2 - Δ⁻¹ * ‖p.1‖ ^ 2 / 2 - log (gaussianChannelZ μ Δ⁻¹ p.2) := by
    have hrn := hQR ▸ Measure.rnDeriv_withDensity R hr_meas
    filter_upwards [hac.ae_le hrn] with p hp
    have hZ_pos := gaussianChannelZ_pos μ hΔ p.2
    have hpos : 0 < exp (Δ⁻¹ * inner ℝ p.1 p.2 - Δ⁻¹ * ‖p.1‖ ^ 2 / 2) /
        gaussianChannelZ μ Δ⁻¹ p.2 := div_pos (exp_pos _) hZ_pos
    change log (Q.rnDeriv R p).toReal = _
    rw [hp, ENNReal.toReal_ofReal hpos.le, log_div (exp_pos _).ne' hZ_pos.ne', log_exp]
  have hsnd : Q.snd = P := by
    have hs : √Δ ≠ 0 := (sqrt_pos.2 hΔ).ne'
    rw [Measure.snd_compProd]
    have h1 := bind_gaussianKernel_eq_withDensity_smoothedDensity (μ₀ := μ) (c := 1) hs
    have h2 := conv_multivariateGaussian_eq_withDensity_smoothedDensity (μ₀ := μ) hs
    rw [sq_sqrt hΔ.le] at h1 h2
    exact h1.trans h2.symm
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
  have hmp_snd : MeasurePreserving Prod.snd Q P := ⟨measurable_snd, by rw [← Measure.snd, hsnd]⟩
  have hint_log : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      log (gaussianChannelZ μ Δ⁻¹ p.2)) Q :=
    hmp_snd.integrable_comp_of_integrable hint
  have hI_xy : ∫ p, inner ℝ p.1 p.2 ∂Q = ∫ x, ‖x‖ ^ 2 ∂μ := by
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
  have hI_x2 : ∫ p, ‖p.1‖ ^ 2 ∂Q = ∫ x, ‖x‖ ^ 2 ∂μ := by
    have := integral_map (μ := Q) measurable_fst.aemeasurable
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ ι => ‖x‖ ^ 2).aestronglyMeasurable
    rw [← Measure.fst, Measure.fst_compProd] at this
    exact this.symm
  have hI_log : ∫ p, log (gaussianChannelZ μ Δ⁻¹ p.2) ∂Q = gaussianChannelFreeEntropy μ Δ⁻¹ := by
    rw [gaussianChannelFreeEntropy_def, inv_inv]
    have hmap : ∫ p, log (gaussianChannelZ μ Δ⁻¹ p.2) ∂Q =
        ∫ y, log (gaussianChannelZ μ Δ⁻¹ y) ∂Q.snd :=
      (integral_map (μ := Q) measurable_snd.aemeasurable
        (hsnd.symm ▸ hint).aestronglyMeasurable).symm
    rw [hmap, hsnd]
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
  have hmap : (gaussianReal m v).map e =
      multivariateGaussian (e m) ((v : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    have hpdf : (gaussianReal m v).map e =
        volume.withDensity (multivariateGaussianPDF (e m) ((v : ℝ) • 1)) := by
      rw [gaussianReal_of_var_ne_zero m hv]
      ext s hs
      rw [Measure.map_apply e.continuous.measurable hs,
        withDensity_apply _ (e.continuous.measurable hs),
        withDensity_apply _ hs, ← he_mp.setLIntegral_comp_preimage_emb
          e.toHomeomorph.measurableEmbedding (multivariateGaussianPDF (e m) ((v : ℝ) • 1)) s]
      refine setLIntegral_congr_fun (e.continuous.measurable hs) fun x _ => ?_
      have hinv : ((v : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = (v : ℝ)⁻¹ • 1 := by
        have h := Matrix.inv_smul' (Units.mk0 (v : ℝ) hvpos.ne')
          (A := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (by simp)
        simpa [Units.smul_def] using h
      have hnorm : inner ℝ (e x - e m)
          (((v : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹.toEuclideanLin (e x - e m)) =
          (v : ℝ)⁻¹ * (x - m) ^ 2 := by
        rw [hinv, map_smul, LinearMap.smul_apply, inner_smul_right]
        congr 1
        rw [show (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin = LinearMap.id by
              ext z i; simp [Matrix.toEuclideanLin],
            LinearMap.id_apply, ← map_sub e x m, real_inner_self_eq_norm_sq, e.norm_map,
            Real.norm_eq_abs, sq_abs]
      simp only [gaussianPDF_def, gaussianPDFReal, multivariateGaussianPDF_def,
        multivariateGaussianPDFReal_def, hnorm, Matrix.det_smul, Matrix.det_one, mul_one,
        Fintype.card_fin, pow_one, Nat.cast_one]
      have hpow1 : (2 * π) ^ (-(1 : ℝ) / 2) = (√(2 * π))⁻¹ := by
        rw [show (-(1 : ℝ) / 2) = -(1 / 2) by ring, Real.rpow_neg (by positivity),
          ← Real.sqrt_eq_rpow]
      have hpow2 : (v : ℝ) ^ (-(1 : ℝ) / 2) = (√(v : ℝ))⁻¹ := by
        rw [show (-(1 : ℝ) / 2) = -(1 / 2) by ring, Real.rpow_neg hvpos.le, ← Real.sqrt_eq_rpow]
      rw [hpow1, hpow2, Real.sqrt_mul (by positivity : 0 ≤ 2 * π)]
      congr 1; ring_nf
    rw [hpdf, ← multivariateGaussian_eq_withDensity hS (e m)]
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
