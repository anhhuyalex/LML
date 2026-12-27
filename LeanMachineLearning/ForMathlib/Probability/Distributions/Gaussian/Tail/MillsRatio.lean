/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
public import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
public import LeanMachineLearning.ForMathlib.Probability.CDFDerivative
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.GaussianAffineDerivative
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
public import LeanMachineLearning.ForMathlib.Probability.Moments.NegativePart
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.DensityBounds
public import TauCeti.Probability.Distributions.Gaussian.MillsRatio
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ChebyshevAssociation
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.WeightedTailMean

/-!
# Tail of the standard Gaussian, the inverse Mills ratio and truncated moments

With `p = gaussianPDFReal 0 1` and `T v = ℙ (ξ ≥ v)` for a standard Gaussian `ξ`, this file proves
the classical bounds `v T v ≤ p v` and `v p v ≤ (1 + v²) T v`, differentiates the inverse Mills
ratio `A = p / T`, and proves two estimates built on them (Talagrand, *Spin Glasses*, Vol. I,
Lemmas 3.3.7--3.3.9).

## Main declarations

* `ProbabilityTheory.mul_measureReal_gaussianReal_Ici_le`: Eq. (3.133), `v T v ≤ p v`.
* `ProbabilityTheory.mul_gaussianPDFReal_le_one_add_sq_mul`: Eq. (3.136).
* `ProbabilityTheory.gaussianPDFReal_div_le_measureReal_Ici`,
  `ProbabilityTheory.neg_sq_div_two_sub_log_le_log_measureReal_Ici`: for `v ≥ 1`,
  `T v ≥ p v / (2 v)`, and its logarithm.
* `ProbabilityTheory.exp_neg_mul_sq_div_le_measureReal_Ici`: a lower bound for `T v` at every `v`.
* `ProbabilityTheory.hasDerivAt_measureReal_gaussianReal_Ici`: `T' = -p`.
* `ProbabilityTheory.hasDerivAt_gaussianPDFReal_div_measureReal_Ici`: Eq. (3.134), `A' = A² - v A`,
  with `A' ≥ 0`.
* `ProbabilityTheory.mul_gaussianPDFReal_lt_one_add_sq_mul`: the strict form of Eq. (3.136).
* `ProbabilityTheory.monotone_gaussianPDFReal_div_measureReal_Ici`,
  `ProbabilityTheory.exists_gaussianPDFReal_div_measureReal_Ici_le`,
  `ProbabilityTheory.exists_abs_log_measureReal_gaussianReal_Ici_le`: monotonicity and growth of
  the inverse Mills ratio and of `log ℙ (ξ ≥ v)`.
* `ProbabilityTheory.integral_min_zero_sq_gaussianReal`: Eq. (3.143). The general-measure parts
  of Lemma 3.3.9 are in `ForMathlib/Probability/Moments/NegativePart.lean`; the bounds from the
  maximal density are in `Gaussian/DensityBounds.lean`.
* `ProbabilityTheory.integral_id_mul_div_integral_le_gaussianPDFReal_div`: the Gaussian mean for a
  weight that is one on `[Y, ∞)` is at most the inverse Mills ratio at `Y`.
* `ProbabilityTheory.sq_integral_id_mul_exp_div_le`: Lemma 3.3.8, with the constant `2`.
* `ProbabilityTheory.integrable_gaussianPDFReal_div_measureReal_Ici_comp`,
  `ProbabilityTheory.integral_id_mul_gaussianPDFReal_div_measureReal_Ici_comp`,
  `ProbabilityTheory.one_add_sq_mul_integral_id_mul_gaussianPDFReal_div_measureReal_Ici`:
  integrability and integration by parts at an affine Gaussian argument.
* `ProbabilityTheory.setIntegral_Ici_id_gaussianReal`,
  `ProbabilityTheory.setIntegral_Ici_sq_sub_one_gaussianReal`: truncated Gaussian moments.
* `ProbabilityTheory.exists_abs_deriv_gaussianPDFReal_div_measureReal_Ici_le`: quadratic growth
  of the derivative of the ratio.
* `ProbabilityTheory.exists_abs_sq_gaussianPDFReal_div_measureReal_Ici_le`: cubic growth of the
  squared ratio and of its derivative.
* `ProbabilityTheory.hasDerivAt_integral_log_gaussianTail`,
  `ProbabilityTheory.hasDerivAt_integral_sq_gaussianPDFReal_div_measureReal_Ici_comp`:
  differentiation of the Gaussian averages of `log ℙ (ξ ≥ ·)` and `A²` at an affine argument.
* `ProbabilityTheory.sq_gaussianPDFReal_div_measureReal_Ici_le`: `A v² ≤ (v₊)² + 2`.
* `ProbabilityTheory.one_add_sq_mul_integral_mul_gaussianPDFReal_div_measureReal_Ici`: the average
  of `v A v` at an affine argument.
* `ContinuousOn.integral_comp_gaussianReal_overlap`,
  `ContinuousOn.integral_log_gaussianTail_overlap`: continuity of Gaussian averages at the argument
  `(τ - √q z) / √(ρ - q)` in the threshold and the two overlaps.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal

namespace ProbabilityTheory

/-- A function valued in a real normed space and integrable against the standard Gaussian is
integrable against its density. -/
theorem integrable_gaussianPDFReal_smul_of_integrable {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} (hf : Integrable f (gaussianReal 0 1)) :
    Integrable fun t => gaussianPDFReal 0 1 t • f t := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hf
  refine hf.congr (ae_of_all _ fun t => ?_)
  simp only [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]

/-- A function integrable against the standard Gaussian is integrable against its density. -/
theorem integrable_mul_gaussianPDFReal_of_integrable {f : ℝ → ℝ}
    (hf : Integrable f (gaussianReal 0 1)) :
    Integrable fun t => f t * gaussianPDFReal 0 1 t := by
  simpa only [smul_eq_mul, mul_comm (gaussianPDFReal 0 1 _)] using
    integrable_gaussianPDFReal_smul_of_integrable hf

/-- The standard Gaussian integral over `[v, ∞)` of a function valued in a real normed space,
as an integral against the density. -/
theorem setIntegral_Ici_gaussianReal_eq_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) (v : ℝ) :
    ∫ t in Ici v, f t ∂(gaussianReal 0 1) = ∫ t in Ioi v, gaussianPDFReal 0 1 t • f t := by
  rw [← integral_indicator measurableSet_Ici, integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  by_cases ht : t ∈ Ici v
  · simp only [indicator_of_mem ht]
  · simp only [indicator_of_notMem ht, smul_zero]

/-- The standard Gaussian integral over `[v, ∞)` as an integral against the density. -/
theorem setIntegral_Ici_gaussianReal (f : ℝ → ℝ) (v : ℝ) :
    ∫ t in Ici v, f t ∂(gaussianReal 0 1) = ∫ t in Ioi v, f t * gaussianPDFReal 0 1 t := by
  simpa only [smul_eq_mul, mul_comm (gaussianPDFReal 0 1 _)] using
    setIntegral_Ici_gaussianReal_eq_smul f v

/-- `ℙ (ξ ≥ v) = ∫_v^∞ p`. -/
theorem measureReal_gaussianReal_Ici (v : ℝ) :
    (gaussianReal 0 1).real (Ici v) = ∫ t in Ioi v, gaussianPDFReal 0 1 t := by
  simpa using setIntegral_Ici_gaussianReal (fun _ => 1) v

/-- The mass of `[v, ∞)` is one minus the distribution function at `v`. -/
theorem measureReal_gaussianReal_Ici_eq_one_sub_cdf (v : ℝ) :
    (gaussianReal 0 1).real (Ici v) = 1 - cdf (gaussianReal 0 1) v := by
  simpa using TauCeti.Probability.measureReal_Ici_gaussianReal_eq_one_sub_cdf 0 one_ne_zero v

/-- The tail is Tau Ceti's `millsRatio` times the density. -/
theorem millsRatio_mul_gaussianPDFReal_eq_measureReal_Ici (v : ℝ) :
    TauCeti.Probability.millsRatio v * gaussianPDFReal 0 1 v = (gaussianReal 0 1).real (Ici v) := by
  rw [TauCeti.Probability.millsRatio_mul_gaussianPDFReal,
    measureReal_gaussianReal_Ici_eq_one_sub_cdf]

/-- The density divided by the tail is Tau Ceti's `gaussianHazard`. -/
theorem gaussianPDFReal_div_measureReal_Ici_eq_gaussianHazard (v : ℝ) :
    gaussianPDFReal 0 1 v / (gaussianReal 0 1).real (Ici v) =
      TauCeti.Probability.gaussianHazard v := by
  rw [TauCeti.Probability.gaussianHazard_def, measureReal_gaussianReal_Ici_eq_one_sub_cdf]

/-- The tail of the standard Gaussian is positive. -/
theorem measureReal_gaussianReal_Ici_pos (v : ℝ) : 0 < (gaussianReal 0 1).real (Ici v) := by
  rw [measureReal_gaussianReal_Ici_eq_one_sub_cdf]
  exact sub_pos.2 (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero v)

private theorem integrable_pow_mul_gaussianPDFReal (n : ℕ) :
    Integrable fun t : ℝ => t ^ n * gaussianPDFReal 0 1 t := by
  refine integrable_mul_gaussianPDFReal_of_integrable ?_
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) n).integrable_norm_pow'
  refine Integrable.mono' h (by fun_prop) (ae_of_all _ fun t => ?_)
  rw [norm_pow, id_eq]

private theorem hasDerivAt_neg_gaussianPDFReal (t : ℝ) :
    HasDerivAt (fun x => -gaussianPDFReal 0 1 x) (t * gaussianPDFReal 0 1 t) t := by
  refine (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 t).neg.congr_deriv ?_
  rw [NNReal.coe_one, div_one, sub_zero]
  ring

/-- `∫_v^∞ t p t = p v`. -/
theorem integral_Ioi_id_mul_gaussianPDFReal (v : ℝ) :
    ∫ t in Ioi v, t * gaussianPDFReal 0 1 t = gaussianPDFReal 0 1 v := by
  have h1 : Integrable fun t : ℝ => t * gaussianPDFReal 0 1 t := by
    simpa using integrable_pow_mul_gaussianPDFReal 1
  have hlim : Tendsto (fun x => -gaussianPDFReal 0 1 x) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := v)
      (fun t _ => hasDerivAt_neg_gaussianPDFReal t) h1.integrableOn
      (integrable_gaussianPDFReal 0 1).neg.integrableOn
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hasDerivAt_neg_gaussianPDFReal t)
    h1.integrableOn hlim]
  ring

/-- `∫_v^∞ t² p t = v p v + ℙ (ξ ≥ v)`. -/
theorem integral_Ioi_sq_mul_gaussianPDFReal (v : ℝ) :
    ∫ t in Ioi v, t ^ 2 * gaussianPDFReal 0 1 t =
      v * gaussianPDFReal 0 1 v + (gaussianReal 0 1).real (Ici v) := by
  have h1 : Integrable fun t : ℝ => t * gaussianPDFReal 0 1 t := by
    simpa using integrable_pow_mul_gaussianPDFReal 1
  have h2 := integrable_pow_mul_gaussianPDFReal 2
  have h0 := integrable_gaussianPDFReal 0 1
  have hd : ∀ t, HasDerivAt (fun x => x * -gaussianPDFReal 0 1 x)
      (t ^ 2 * gaussianPDFReal 0 1 t - gaussianPDFReal 0 1 t) t := fun t => by
    refine ((hasDerivAt_id t).mul (hasDerivAt_neg_gaussianPDFReal t)).congr_deriv ?_
    simp only [id_eq]
    ring
  have hi : IntegrableOn (fun t => t ^ 2 * gaussianPDFReal 0 1 t - gaussianPDFReal 0 1 t)
      (Ioi v) := (h2.sub h0).integrableOn
  have hlim : Tendsto (fun x => x * -gaussianPDFReal 0 1 x) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := v) (fun t _ => hd t) hi
      (h1.neg.congr (ae_of_all _ fun t => by
        change -(t * gaussianPDFReal 0 1 t) = t * -gaussianPDFReal 0 1 t
        ring)).integrableOn
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hd t) hi hlim
  rw [integral_sub h2.integrableOn h0.integrableOn, ← measureReal_gaussianReal_Ici] at h
  linarith

/-- The first truncated standard Gaussian moment: `∫_{ξ ≥ v} ξ dγ = p(v)`. -/
theorem setIntegral_Ici_id_gaussianReal (v : ℝ) :
    ∫ ξ in Ici v, ξ ∂(gaussianReal 0 1) = gaussianPDFReal 0 1 v := by
  rw [setIntegral_Ici_gaussianReal, integral_Ioi_id_mul_gaussianPDFReal]

/-- The second truncated standard Gaussian moment: `∫_{ξ ≥ v} (ξ² - 1) dγ = v p(v)`. -/
theorem setIntegral_Ici_sq_sub_one_gaussianReal (v : ℝ) :
    ∫ ξ in Ici v, (ξ ^ 2 - 1) ∂(gaussianReal 0 1) = v * gaussianPDFReal 0 1 v := by
  rw [setIntegral_Ici_gaussianReal]
  have hsub : ∀ t : ℝ, (t ^ 2 - 1) * gaussianPDFReal 0 1 t =
      t ^ 2 * gaussianPDFReal 0 1 t - gaussianPDFReal 0 1 t := fun t => by ring
  simp_rw [hsub]
  have hsq_i : Integrable (fun t : ℝ => t ^ 2 * gaussianPDFReal 0 1 t) volume :=
    integrable_mul_gaussianPDFReal_of_integrable ((memLp_id_gaussianReal 2).integrable_sq)
  rw [integral_sub hsq_i.integrableOn (integrable_gaussianPDFReal 0 1).integrableOn,
    integral_Ioi_sq_mul_gaussianPDFReal, ← measureReal_gaussianReal_Ici]
  ring

/-- **Eq. (3.133):** `v ℙ (ξ ≥ v) ≤ p v` for every `v`. -/
theorem mul_measureReal_gaussianReal_Ici_le (v : ℝ) :
    v * (gaussianReal 0 1).real (Ici v) ≤ gaussianPDFReal 0 1 v := by
  rw [← millsRatio_mul_gaussianPDFReal_eq_measureReal_Ici, ← mul_assoc]
  exact mul_le_of_le_one_left (gaussianPDFReal_nonneg _ _ _)
    (TauCeti.Probability.mul_millsRatio_lt_one v).le

/-- The strict form of Eq. (3.136): `v p v < (1 + v²) ℙ (ξ ≥ v)`. -/
theorem mul_gaussianPDFReal_lt_one_add_sq_mul (v : ℝ) :
    v * gaussianPDFReal 0 1 v < (1 + v ^ 2) * (gaussianReal 0 1).real (Ici v) := by
  rw [← millsRatio_mul_gaussianPDFReal_eq_measureReal_Ici, ← mul_assoc]
  exact mul_lt_mul_of_pos_right ((div_lt_iff₀' (by positivity)).1
    (TauCeti.Probability.div_one_add_sq_lt_millsRatio v)) (gaussianPDFReal_pos 0 1 v one_ne_zero)

/-- **Eq. (3.136):** `v p v ≤ (1 + v²) ℙ (ξ ≥ v)` for every `v`. -/
theorem mul_gaussianPDFReal_le_one_add_sq_mul (v : ℝ) :
    v * gaussianPDFReal 0 1 v ≤ (1 + v ^ 2) * (gaussianReal 0 1).real (Ici v) :=
  (mul_gaussianPDFReal_lt_one_add_sq_mul v).le

open Real in
/-- The standard Gaussian tail is at least `p(v) / (2 v)` for `v ≥ 1`. -/
theorem gaussianPDFReal_div_le_measureReal_Ici {v : ℝ} (hv : 1 ≤ v) :
    gaussianPDFReal 0 1 v / (2 * v) ≤ (gaussianReal 0 1).real (Ici v) := by
  have h := mul_gaussianPDFReal_le_one_add_sq_mul v
  have h2 : (1 + v ^ 2) * (gaussianReal 0 1).real (Ici v) ≤
      2 * v ^ 2 * (gaussianReal 0 1).real (Ici v) :=
    mul_le_mul_of_nonneg_right (by nlinarith) measureReal_nonneg
  rw [div_le_iff₀ (by linarith)]
  exact le_of_mul_le_mul_left (by linear_combination h.trans h2) (zero_lt_one.trans_le hv)

open Real in
/-- The logarithm of the Gaussian tail at `v ≥ 1`, up to a logarithmic error. -/
theorem neg_sq_div_two_sub_log_le_log_measureReal_Ici {v : ℝ} (hv : 1 ≤ v) :
    -(v ^ 2 / 2) - log (2 * √(2 * π) * v) ≤ log ((gaussianReal 0 1).real (Ici v)) := by
  have hv0 : 0 < v := zero_lt_one.trans_le hv
  have h2π : 0 < √(2 * π) := sqrt_pos.2 (by positivity)
  have hpdf : gaussianPDFReal 0 1 v = (√(2 * π))⁻¹ * exp (-(v ^ 2 / 2)) := by
    simp [gaussianPDFReal, neg_div]
  have h := log_le_log (div_pos (gaussianPDFReal_pos 0 1 v one_ne_zero) (by linarith))
    (gaussianPDFReal_div_le_measureReal_Ici hv)
  have e : gaussianPDFReal 0 1 v / (2 * v) = exp (-(v ^ 2 / 2)) / (2 * √(2 * π) * v) := by
    rw [hpdf]
    field_simp
  rwa [e, log_div (exp_pos _).ne' (by positivity), log_exp] at h

open Real in
/-- **A lower bound for the Gaussian tail at every point**, with the sharp constant `1 / 2` in the
exponent up to a factor `1 + s`: for `s > 0`,
`ℙ (ξ ≥ v) ≥ exp (-(1 + s) v² / 2) / (2 √(1 + 1 / s))`. It is an equality in the limit `s → ∞` for
`v = 0`. For `s = 1` it is van Handel, *Probability in High Dimension*, Problem 5.1(e). -/
theorem exp_neg_mul_sq_div_le_measureReal_Ici {s : ℝ} (hs : 0 < s) (v : ℝ) :
    exp (-((1 + s) * v ^ 2 / 2)) / (2 * √(1 + s⁻¹)) ≤ (gaussianReal 0 1).real (Ici v) := by
  have hs' : 0 < 1 + s⁻¹ := by positivity
  have hint : IntegrableOn (fun x ↦ gaussianPDFReal 0 1 (x + v)) (Ioi 0) :=
    ((integrable_gaussianPDFReal 0 1).comp_add_right v).integrableOn
  have hP : (gaussianReal 0 1).real (Ici v) = ∫ x in Ioi 0, gaussianPDFReal 0 1 (x + v) := by
    have h := (measurePreserving_add_right volume v).setIntegral_preimage_emb
      (measurableEmbedding_addRight v) (gaussianPDFReal 0 1) (Ioi v)
    rw [preimage_add_const_Ioi, sub_self] at h
    rw [h, measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero]
    rw [integral_Ici_eq_integral_Ioi,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ gaussianPDFReal_nonneg _ _ _)]
  have hle (x : ℝ) : (√(2 * π))⁻¹ * exp (-((1 + s) * v ^ 2 / 2)) *
      exp (-((1 + s⁻¹) / 2) * x ^ 2) ≤ gaussianPDFReal 0 1 (x + v) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← exp_add]
    gcongr
    have h : (1 + s) * v ^ 2 + (1 + s⁻¹) * x ^ 2 - (x + v) ^ 2 = s⁻¹ * (s * v - x) ^ 2 := by
      field_simp
      ring
    linarith only [h, mul_nonneg (inv_pos.2 hs).le (sq_nonneg (s * v - x))]
  have h := setIntegral_mono ((integrable_exp_neg_mul_sq (half_pos hs')).integrableOn.const_mul _)
    hint hle
  rw [integral_const_mul, integral_gaussian_Ioi] at h
  refine le_trans (le_of_eq ?_) (h.trans_eq hP.symm)
  rw [show π / ((1 + s⁻¹) / 2) = 2 * π / (1 + s⁻¹) by field_simp, sqrt_div (by positivity)]
  field_simp

open Real in
/-- The logarithmic form of the lower bound for the Gaussian tail at every point: for `s > 0`,
`log ℙ (ξ ≥ v) ≥ -(1 + s) v₊² / 2 - (1 + 1 / s) / 2 - log (2 π) / 2`. -/
theorem neg_mul_max_sq_sub_le_log_measureReal_Ici {s : ℝ} (hs : 0 < s) (v : ℝ) :
    -((1 + s) * max v 0 ^ 2 / 2) - ((1 + s⁻¹) / 2 + log (2 * π) / 2) ≤
      log ((gaussianReal 0 1).real (Ici v)) := by
  have hs' : 0 < s⁻¹ := inv_pos.2 hs
  have h := log_le_log (by positivity) ((exp_neg_mul_sq_div_le_measureReal_Ici hs (max v 0)).trans
    (measureReal_mono (Ici_subset_Ici.2 (le_max_left v 0))))
  rw [log_div (exp_pos _).ne' (by positivity), log_exp, log_mul two_ne_zero (by positivity),
    log_sqrt (by positivity)] at h
  have h1 := log_le_sub_one_of_pos (by positivity : 0 < 1 + s⁻¹)
  have h2 : 2 * log 2 ≤ log (2 * π) := by
    rw [← log_rpow two_pos]
    refine log_le_log (by positivity) ?_
    norm_num
    linarith [two_le_pi]
  linarith

/-- The derivative of the Gaussian tail is minus the density. -/
theorem hasDerivAt_measureReal_gaussianReal_Ici (v : ℝ) :
    HasDerivAt (fun x => (gaussianReal 0 1).real (Ici x)) (-gaussianPDFReal 0 1 v) v := by
  simp only [measureReal_gaussianReal_Ici_eq_one_sub_cdf]
  exact (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero v).const_sub 1

/-- **Lemma 3.3.7, Eq. (3.134):** the inverse Mills ratio `A v = p v / ℙ (ξ ≥ v)` satisfies
`A' = A² - v A ≥ 0`. -/
theorem hasDerivAt_gaussianPDFReal_div_measureReal_Ici (v : ℝ) :
    ∀ A : ℝ → ℝ, (∀ x, A x = gaussianPDFReal 0 1 x / (gaussianReal 0 1).real (Ici x)) →
      HasDerivAt A (A v ^ 2 - v * A v) v ∧ 0 ≤ A v ^ 2 - v * A v := by
  intro A hA
  obtain rfl : A = TauCeti.Probability.gaussianHazard :=
    funext fun x => (hA x).trans (gaussianPDFReal_div_measureReal_Ici_eq_gaussianHazard x)
  rw [show ∀ a : ℝ, a ^ 2 - v * a = a * (a - v) from fun a => by ring]
  exact ⟨TauCeti.Probability.hasDerivAt_gaussianHazard v,
    (TauCeti.Probability.gaussianHazard_mul_sub_pos v).le⟩

/-- The inverse Mills ratio is nonnegative. -/
theorem gaussianPDFReal_div_measureReal_Ici_nonneg (v : ℝ) :
    0 ≤ gaussianPDFReal 0 1 v / (gaussianReal 0 1).real (Ici v) :=
  div_nonneg (gaussianPDFReal_nonneg _ _ _) measureReal_nonneg

/-- The inverse Mills ratio is nondecreasing. -/
theorem monotone_gaussianPDFReal_div_measureReal_Ici :
    Monotone fun v => gaussianPDFReal 0 1 v / (gaussianReal 0 1).real (Ici v) := by
  simp only [gaussianPDFReal_div_measureReal_Ici_eq_gaussianHazard]
  exact TauCeti.Probability.strictMono_gaussianHazard.monotone

/-- The inverse Mills ratio is continuous. -/
theorem continuous_gaussianPDFReal_div_measureReal_Ici :
    Continuous fun v => gaussianPDFReal 0 1 v / (gaussianReal 0 1).real (Ici v) :=
  continuous_iff_continuousAt.2 fun v =>
    (hasDerivAt_gaussianPDFReal_div_measureReal_Ici v _ fun _ => rfl).1.continuousAt

/-- The square of the inverse Mills ratio exceeds the square of the positive part by at most `2`. -/
theorem sq_gaussianPDFReal_div_measureReal_Ici_le (v : ℝ) :
    (gaussianPDFReal 0 1 v / (gaussianReal 0 1).real (Ici v)) ^ 2 ≤ max v 0 ^ 2 + 2 := by
  have h0 := gaussianPDFReal_div_measureReal_Ici_nonneg v
  rw [gaussianPDFReal_div_measureReal_Ici_eq_gaussianHazard] at h0 ⊢
  have h1 := TauCeti.Probability.gaussianHazard_mul_sub_lt_one v
  have h2 := TauCeti.Probability.lt_gaussianHazard v
  rcases le_total v 0 with hv | hv
  · rw [max_eq_right hv]
    nlinarith only [h1, mul_nonneg h0 (neg_nonneg.2 hv)]
  · rw [max_eq_left hv]
    nlinarith only [h1, mul_nonneg (sub_nonneg.2 h2.le) (sub_nonneg.2 h2.le)]

/-- The inverse Mills ratio grows at most linearly. -/
theorem exists_gaussianPDFReal_div_measureReal_Ici_le :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ v, gaussianPDFReal 0 1 v / (gaussianReal 0 1).real (Ici v) ≤ C + |v| := by
  refine ⟨gaussianPDFReal 0 1 1 / (gaussianReal 0 1).real (Ici 1) + 1,
    add_nonneg (gaussianPDFReal_div_measureReal_Ici_nonneg 1) zero_le_one, fun v => ?_⟩
  have h1 := gaussianPDFReal_div_measureReal_Ici_nonneg 1
  rcases le_total v 1 with hv | hv
  · have := monotone_gaussianPDFReal_div_measureReal_Ici hv
    have := abs_nonneg v
    linarith
  · have hv0 : 0 < v := one_pos.trans_le hv
    have h : gaussianPDFReal 0 1 v / (gaussianReal 0 1).real (Ici v) ≤ v + 1 := by
      rw [div_le_iff₀ (measureReal_gaussianReal_Ici_pos v)]
      refine le_of_mul_le_mul_left ((mul_gaussianPDFReal_le_one_add_sq_mul v).trans ?_) hv0
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
      nlinarith
    rw [abs_of_pos hv0]
    linarith

/-- `d/dv log ℙ (ξ ≥ v) = -p v / ℙ (ξ ≥ v)` (Talagrand, Eq. (3.132)). -/
theorem hasDerivAt_log_measureReal_gaussianReal_Ici (v : ℝ) :
    HasDerivAt (fun x => Real.log ((gaussianReal 0 1).real (Ici x)))
      (-(gaussianPDFReal 0 1 v / (gaussianReal 0 1).real (Ici v))) v := by
  rw [← neg_div]
  exact (hasDerivAt_measureReal_gaussianReal_Ici v).log (measureReal_gaussianReal_Ici_pos v).ne'

/-- The logarithm of the Gaussian tail grows at most quadratically. -/
theorem exists_abs_log_measureReal_gaussianReal_Ici_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v, |Real.log ((gaussianReal 0 1).real (Ici v))| ≤ C * (1 + |v|) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_gaussianPDFReal_div_measureReal_Ici_le
  set c0 := |Real.log ((gaussianReal 0 1).real (Ici (0 : ℝ)))| with hc0
  refine ⟨c0 + C + 1, by positivity, fun v => ?_⟩
  have h := (convex_uIcc (0 : ℝ) v).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hasDerivAt_log_measureReal_gaussianReal_Ici x).hasDerivWithinAt)
    (C := C + |v|) (fun x hx => by
      rw [norm_neg, Real.norm_of_nonneg (gaussianPDFReal_div_measureReal_Ici_nonneg x)]
      refine (hC x).trans (add_le_add le_rfl ?_)
      simpa using abs_sub_left_of_mem_uIcc hx)
    left_mem_uIcc right_mem_uIcc
  rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
  have h1 := (abs_sub_abs_le_abs_sub _ _).trans h
  rw [← hc0] at h1
  have h2 := abs_nonneg v
  have h3 : 0 ≤ c0 := abs_nonneg _
  nlinarith [mul_nonneg h3 h2, mul_nonneg h3 (sq_nonneg |v|), mul_nonneg hC0 h2,
    mul_nonneg hC0 (sq_nonneg |v|)]

/-- `𝔼 (min ξ 0)² = 1 / 2` for a standard Gaussian `ξ` (Talagrand, Eq. (3.143)). -/
theorem integral_min_zero_sq_gaussianReal :
    ∫ z, min z 0 ^ 2 ∂(gaussianReal 0 1) = 1 / 2 := by
  have hsym : (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by
    rw [show (Neg.neg : ℝ → ℝ) = fun x => -x from rfl, gaussianReal_map_neg, neg_zero]
  rw [integral_min_zero_sq_of_map_neg_eq (memLp_id_gaussianReal' 2 (by simp)) hsym,
    integral_sq_gaussianReal_zero_one]

/-- **A weight below `Y` lowers the Gaussian mean.** If a weight `w ≥ 0` is one on `[Y, ∞)`, then
its Gaussian mean `𝔼 [ξ w(ξ)] / 𝔼 w(ξ)` is at most the inverse Mills ratio at `Y`, which is the mean
of `ξ` conditioned on `ξ ≥ Y`. -/
theorem integral_id_mul_div_integral_le_gaussianPDFReal_div {w : ℝ → ℝ} {Y : ℝ} (hw : 0 ≤ w)
    (hwY : ∀ x, Y ≤ x → w x = 1) (hi : Integrable w (gaussianReal 0 1))
    (hxi : Integrable (fun x => x * w x) (gaussianReal 0 1)) :
    (∫ x, x * w x ∂gaussianReal 0 1) / ∫ x, w x ∂gaussianReal 0 1 ≤
      gaussianPDFReal 0 1 Y / (gaussianReal 0 1).real (Ici Y) := by
  have hT := measureReal_gaussianReal_Ici_pos Y
  have hZ : 0 < ∫ x, w x ∂gaussianReal 0 1 := by
    have h := setIntegral_le_integral (s := Ici Y) hi (ae_of_all _ hw)
    rw [setIntegral_congr_fun (g := fun _ => (1 : ℝ)) measurableSet_Ici hwY, setIntegral_const,
      smul_eq_mul, mul_one] at h
    exact hT.trans_le h
  rw [div_le_div_iff₀ hZ hT, ← setIntegral_Ici_id_gaussianReal]
  exact integral_id_mul_mul_measureReal_Ici_le hw hwY hi hxi

/-- **Lemma 3.3.8:** for every nondecreasing `v` which vanishes on `[Y, ∞)`,
`(𝔼 [ξ e^{v ξ}] / 𝔼 e^{v ξ})² ≤ (max Y 0)² + 2` for a standard Gaussian `ξ`. -/
theorem sq_integral_id_mul_exp_div_le {v : ℝ → ℝ} {Y : ℝ} (hv : Monotone v)
    (hvY : ∀ x, Y ≤ x → v x = 0) :
    ((∫ ξ, ξ * Real.exp (v ξ) ∂(gaussianReal 0 1)) /
      ∫ ξ, Real.exp (v ξ) ∂(gaussianReal 0 1)) ^ 2 ≤ max Y 0 ^ 2 + 2 := by
  have hexp (x : ℝ) : ‖Real.exp (v x)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact (hv (le_max_left x Y)).trans_eq (hvY _ (le_max_right x Y))
  have hm : Measurable fun x => Real.exp (v x) := Real.measurable_exp.comp hv.measurable
  have hi : Integrable (fun x => Real.exp (v x)) (gaussianReal 0 1) :=
    .of_bound hm.aestronglyMeasurable 1 (ae_of_all _ hexp)
  have hid : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hxi : Integrable (fun x => x * Real.exp (v x)) (gaussianReal 0 1) :=
    hid.mul_bdd hm.aestronglyMeasurable (ae_of_all _ hexp)
  have hN : 0 ≤ ∫ x, x * Real.exp (v x) ∂gaussianReal 0 1 := by
    simpa only [integral_id_gaussianReal, zero_mul] using
      integral_comp_mul_integral_comp_le (μ := gaussianReal 0 1) (X := fun x : ℝ => x)
        (f := fun x => x) (g := fun x => Real.exp (v x)) monotone_id
        (fun _ _ h => Real.exp_le_exp.2 (hv h)) hid hi hxi
  exact (pow_le_pow_left₀ (div_nonneg hN (integral_nonneg fun _ => (Real.exp_pos _).le))
    (integral_id_mul_div_integral_le_gaussianPDFReal_div (fun _ => (Real.exp_pos _).le)
      (fun x hx => by rw [hvY x hx, Real.exp_zero]) hi hxi) 2).trans
        (sq_gaussianPDFReal_div_measureReal_Ici_le Y)

section AffineArgument

/-- The inverse Mills ratio `φ(v) / ℙ(g ≥ v)` of a standard Gaussian, as notation (scoped in
`ProbabilityTheory`). -/
scoped notation "mills " v:arg =>
  gaussianPDFReal 0 1 v / Measure.real (gaussianReal 0 1) (Ici v)

/-- The inverse Mills ratio at an affine Gaussian argument `A (m + σ z)`, its product with `z`
and its square are integrable. -/
theorem integrable_gaussianPDFReal_div_measureReal_Ici_comp (m σ : ℝ) :
    Integrable (fun z => mills (m + σ * z)) (gaussianReal 0 1) ∧
      Integrable (fun z => z * mills (m + σ * z)) (gaussianReal 0 1) ∧
      Integrable (fun z => mills (m + σ * z) ^ 2) (gaussianReal 0 1) := by
  obtain ⟨C, hC0, hC⟩ := exists_gaussianPDFReal_div_measureReal_Ici_le
  have hAm : Measurable fun v : ℝ => mills v :=
    monotone_gaussianPDFReal_div_measureReal_Ici.measurable
  have hWm : Measurable fun z : ℝ => m + σ * z := by fun_prop
  set B : ℝ := C + |m| + |σ| + 1 with hB
  have hAb : ∀ z : ℝ, ‖mills (m + σ * z)‖ ≤ B * (1 + |z|) := fun z => by
    rw [Real.norm_of_nonneg (gaussianPDFReal_div_measureReal_Ici_nonneg _)]
    refine (hC _).trans ?_
    have h1 : |m + σ * z| ≤ |m| + |σ| * |z| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
    have h2 := abs_nonneg z
    rw [hB]
    nlinarith [mul_nonneg hC0 h2, mul_nonneg (abs_nonneg m) h2, abs_nonneg σ]
  refine ⟨?_, ?_, ?_⟩
  · refine integrable_gaussianReal_of_norm_le_pow (hAm.comp hWm).aestronglyMeasurable
      (C := B) (k := 1) (ae_of_all _ fun z => ?_)
    rw [pow_one]; exact hAb z
  · refine integrable_gaussianReal_of_norm_le_pow
      (measurable_id.mul (hAm.comp hWm)).aestronglyMeasurable (C := B) (k := 2)
      (ae_of_all _ fun z => ?_)
    rw [norm_mul, Real.norm_eq_abs, sq,
      show B * ((1 + |z|) * (1 + |z|)) = (1 + |z|) * (B * (1 + |z|)) by ring]
    exact mul_le_mul (le_add_of_nonneg_left zero_le_one) (hAb z) (norm_nonneg _) (by positivity)
  · refine integrable_gaussianReal_of_norm_le_pow
      ((hAm.comp hWm).pow_const 2).aestronglyMeasurable (C := B ^ 2) (k := 2)
      (ae_of_all _ fun z => ?_)
    rw [norm_pow, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hAb z) 2

/-- Gaussian integration by parts for the inverse Mills ratio:
`𝔼 [z A (m + σ z)] = σ 𝔼 [A² - W A]` at `W = m + σ z`. -/
theorem integral_id_mul_gaussianPDFReal_div_measureReal_Ici_comp (m σ : ℝ) :
    ∫ z, z * mills (m + σ * z) ∂(gaussianReal 0 1) =
      σ * ∫ z, (mills (m + σ * z) ^ 2 - (m + σ * z) * mills (m + σ * z))
        ∂(gaussianReal 0 1) := by
  obtain ⟨h1, hz, h2⟩ := integrable_gaussianPDFReal_div_measureReal_Ici_comp m σ
  have hdiff (z : ℝ) : HasDerivAt (fun z => mills (m + σ * z))
      (σ * (mills (m + σ * z) ^ 2 - (m + σ * z) * mills (m + σ * z))) z :=
    ((hasDerivAt_gaussianPDFReal_div_measureReal_Ici _ _ fun _ => rfl).1.comp z
      (((hasDerivAt_id z).const_mul σ).const_add m)).congr_deriv (by rw [id_eq]; ring)
  have h := integral_id_smul_gaussianReal_eq 1 hdiff hz ((h2.sub ((h1.const_mul m).add
    (hz.const_mul σ))).const_mul σ |>.congr (.of_forall fun z => by
      simp only [Pi.sub_apply, Pi.add_apply]; ring))
  simp only [smul_eq_mul, NNReal.coe_one, one_mul] at h
  rw [h, integral_const_mul]

/-- The average of an affine function times the inverse Mills ratio at an affine argument, in terms
of `𝔼 A` and `𝔼 [z A]`, with integrability. -/
theorem integral_add_mul_mul_gaussianPDFReal_div_measureReal_Ici_comp (m σ a b : ℝ) :
    Integrable (fun z => (a + b * z) * mills (m + σ * z)) (gaussianReal 0 1) ∧
      ∫ z, (a + b * z) * mills (m + σ * z) ∂(gaussianReal 0 1) =
        a * (∫ z, mills (m + σ * z) ∂(gaussianReal 0 1)) +
          b * ∫ z, z * mills (m + σ * z) ∂(gaussianReal 0 1) := by
  obtain ⟨hi, hzi, -⟩ := integrable_gaussianPDFReal_div_measureReal_Ici_comp m σ
  have e : (fun z => (a + b * z) * mills (m + σ * z)) =
      fun z => a * mills (m + σ * z) + b * (z * mills (m + σ * z)) := funext fun z => by ring
  rw [e]
  exact ⟨(hi.const_mul a).add (hzi.const_mul b), by
    rw [integral_add (hi.const_mul a) (hzi.const_mul b), integral_const_mul, integral_const_mul]⟩

/-- The integration by parts identity solved for `J = 𝔼 [z A (m + σ z)]`:
`(1 + σ²) J = σ (𝔼 A² - m 𝔼 A)`. -/
theorem one_add_sq_mul_integral_id_mul_gaussianPDFReal_div_measureReal_Ici (m σ : ℝ) :
    (1 + σ ^ 2) * ∫ z, z * mills (m + σ * z) ∂(gaussianReal 0 1) =
      σ * ((∫ z, mills (m + σ * z) ^ 2 ∂(gaussianReal 0 1)) -
        m * ∫ z, mills (m + σ * z) ∂(gaussianReal 0 1)) := by
  obtain ⟨hWA, hWAeq⟩ := integral_add_mul_mul_gaussianPDFReal_div_measureReal_Ici_comp m σ m σ
  have h := integral_id_mul_gaussianPDFReal_div_measureReal_Ici_comp m σ
  rw [integral_sub (integrable_gaussianPDFReal_div_measureReal_Ici_comp m σ).2.2 hWA, hWAeq] at h
  linear_combination h

/-- The average of `v A v` at the affine argument `v = m + σ z`, in terms of `𝔼 A` and `𝔼 A²`:
`(1 + σ²) 𝔼 [v A v] = m 𝔼 A + σ² 𝔼 A²`. -/
theorem one_add_sq_mul_integral_mul_gaussianPDFReal_div_measureReal_Ici (m σ : ℝ) :
    (1 + σ ^ 2) * ∫ z, (m + σ * z) * mills (m + σ * z) ∂(gaussianReal 0 1) =
      m * (∫ z, mills (m + σ * z) ∂(gaussianReal 0 1)) +
        σ ^ 2 * ∫ z, mills (m + σ * z) ^ 2 ∂(gaussianReal 0 1) := by
  rw [(integral_add_mul_mul_gaussianPDFReal_div_measureReal_Ici_comp m σ m σ).2]
  linear_combination
    σ * one_add_sq_mul_integral_id_mul_gaussianPDFReal_div_measureReal_Ici m σ

/-- The derivative `A² - v A` of the inverse Mills ratio grows at most quadratically. -/
theorem exists_abs_deriv_gaussianPDFReal_div_measureReal_Ici_le :
    ∃ C : ℝ, ∀ v : ℝ, |mills v ^ 2 - v * mills v| ≤ C * (1 + |v|) ^ 2 := by
  obtain ⟨C, hC₀, hC⟩ := exists_gaussianPDFReal_div_measureReal_Ici_le
  let B := C + 1
  refine ⟨B ^ 2 + B, fun v => ?_⟩
  have hB : mills v ≤ B * (1 + |v|) := (hC v).trans (by
    dsimp only [B]
    nlinarith [mul_nonneg hC₀ (abs_nonneg v)])
  obtain ⟨-, hd⟩ := hasDerivAt_gaussianPDFReal_div_measureReal_Ici v _ fun _ => rfl
  have hA := gaussianPDFReal_div_measureReal_Ici_nonneg v
  have hv : |v| ≤ 1 + |v| := by linarith
  rw [abs_of_nonneg hd]
  calc
    _ ≤ mills v ^ 2 + |v| * mills v := by
      linarith [mul_le_mul_of_nonneg_right (neg_le_abs v) hA]
    _ ≤ (B * (1 + |v|)) ^ 2 + (1 + |v|) * (B * (1 + |v|)) := by
      exact add_le_add (pow_le_pow_left₀ hA hB 2)
        (mul_le_mul hv hB hA (by positivity))
    _ = _ := by ring

/-- The square of the inverse Mills ratio and its derivative grow at most cubically. -/
theorem exists_abs_sq_gaussianPDFReal_div_measureReal_Ici_le :
    ∃ K : ℝ, ∀ v, |mills v ^ 2| ≤ K * (1 + |v|) ^ 3 ∧
      |2 * mills v * (mills v ^ 2 - v * mills v)| ≤ K * (1 + |v|) ^ 3 := by
  obtain ⟨C, hC0, hC⟩ := exists_gaussianPDFReal_div_measureReal_Ici_le
  have hA0 : ∀ v, 0 ≤ mills v := gaussianPDFReal_div_measureReal_Ici_nonneg
  set A' : ℝ → ℝ := fun v => mills v ^ 2 - v * mills v with hA'
  have hAC : ∀ v, mills v ≤ (C + 1) * (1 + |v|) := fun v => by
    refine (hC v).trans ?_
    nlinarith [mul_nonneg hC0 (abs_nonneg v), abs_nonneg v]
  set K : ℝ := 2 * (C + 1) ^ 2 * (C + 2) + (C + 1) ^ 2 with hK
  have hg1 : ∀ v, |mills v ^ 2| ≤ K * (1 + |v|) ^ 3 := fun v => by
    rw [abs_of_nonneg (sq_nonneg _)]
    have h1 := pow_le_pow_left₀ (hA0 v) (hAC v) 2
    rw [mul_pow] at h1
    have h2 : (1 + |v|) ^ 2 ≤ (1 + |v|) ^ 3 :=
      pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) (by norm_num)
    refine h1.trans (mul_le_mul ?_ h2 (by positivity) (by positivity))
    rw [hK]
    exact le_add_of_nonneg_left (by positivity)
  have hg2 : ∀ v, |2 * mills v * A' v| ≤ K * (1 + |v|) ^ 3 := fun v => by
    have h1 : |A' v| ≤ mills v * ((C + 2) * (1 + |v|)) := by
      have e : A' v = mills v * (mills v - v) := by simp only [hA']; ring
      rw [e, abs_mul, abs_of_nonneg (hA0 v)]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (hA0 v)
      rw [abs_of_nonneg (hA0 v)]
      have := hC v
      nlinarith [mul_nonneg hC0 (abs_nonneg v), abs_nonneg v]
    rw [abs_mul, abs_of_nonneg (mul_nonneg two_pos.le (hA0 v))]
    refine (mul_le_mul_of_nonneg_left h1 (mul_nonneg two_pos.le (hA0 v))).trans ?_
    have h2 := pow_le_pow_left₀ (hA0 v) (hAC v) 2
    calc 2 * mills v * (mills v * ((C + 2) * (1 + |v|)))
        = 2 * (C + 2) * (1 + |v|) * mills v ^ 2 := by ring
      _ ≤ 2 * (C + 2) * (1 + |v|) * ((C + 1) * (1 + |v|)) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * (C + 1) ^ 2 * (C + 2) * (1 + |v|) ^ 3 := by ring
      _ ≤ K * (1 + |v|) ^ 3 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [hK]
          exact le_add_of_nonneg_right (sq_nonneg _)
  exact ⟨K, fun v => ⟨hg1 v, hg2 v⟩⟩

/-- Differentiation of `t ↦ 𝔼 log ℙ (ξ ≥ m t + σ t z)`. -/
theorem hasDerivAt_integral_log_gaussianTail {m σ m' σ' : ℝ → ℝ} {t : ℝ}
    (hm : ∀ᶠ s in 𝓝 t, HasDerivAt m (m' s) s) (hσ : ∀ᶠ s in 𝓝 t, HasDerivAt σ (σ' s) s)
    (hm' : ContinuousAt m' t) (hσ' : ContinuousAt σ' t) :
    HasDerivAt (fun s => ∫ z, Real.log ((gaussianReal 0 1).real (Ici (m s + σ s * z)))
        ∂(gaussianReal 0 1))
      (∫ z, -(mills (m t + σ t * z)) * (m' t + σ' t * z) ∂(gaussianReal 0 1)) t := by
  obtain ⟨C, hC0, hC⟩ := exists_gaussianPDFReal_div_measureReal_Ici_le
  refine hasDerivAt_integral_comp_add_mul_gaussianReal
    (f := fun v => Real.log ((gaussianReal 0 1).real (Ici v))) (C := C + 1) (k := 1)
    hasDerivAt_log_measureReal_gaussianReal_Ici (fun y => ?_) hm hσ hm' hσ'
  rw [abs_neg, abs_of_nonneg (gaussianPDFReal_div_measureReal_Ici_nonneg _), pow_one]
  exact (hC y).trans (by nlinarith [mul_nonneg hC0 (abs_nonneg y)])

/-- Differentiation of `t ↦ 𝔼 A (m t + σ t z)²`, with integrability of the derivative of the
integrand. -/
theorem hasDerivAt_integral_sq_gaussianPDFReal_div_measureReal_Ici_comp {m σ m' σ' : ℝ → ℝ}
    {t : ℝ} (hm : ∀ᶠ s in 𝓝 t, HasDerivAt m (m' s) s)
    (hσ : ∀ᶠ s in 𝓝 t, HasDerivAt σ (σ' s) s) (hm' : ContinuousAt m' t)
    (hσ' : ContinuousAt σ' t) :
    Integrable (fun z => 2 * mills (m t + σ t * z) *
        (mills (m t + σ t * z) ^ 2 - (m t + σ t * z) * mills (m t + σ t * z)) *
        (m' t + σ' t * z)) (gaussianReal 0 1) ∧
      HasDerivAt (fun s => ∫ z, mills (m s + σ s * z) ^ 2 ∂(gaussianReal 0 1))
        (∫ z, 2 * mills (m t + σ t * z) *
          (mills (m t + σ t * z) ^ 2 - (m t + σ t * z) * mills (m t + σ t * z)) *
          (m' t + σ' t * z) ∂(gaussianReal 0 1)) t := by
  obtain ⟨K, hK⟩ := exists_abs_sq_gaussianPDFReal_div_measureReal_Ici_le
  have hAm : Measurable fun v : ℝ => mills v :=
    monotone_gaussianPDFReal_div_measureReal_Ici.measurable
  have hdm : Measurable fun v : ℝ => 2 * mills v * (mills v ^ 2 - v * mills v) :=
    (measurable_const.mul hAm).mul ((hAm.pow_const 2).sub (measurable_id.mul hAm))
  have hf : ∀ v, HasDerivAt (fun v => mills v ^ 2)
      (2 * mills v * (mills v ^ 2 - v * mills v)) v := fun v => by
    refine ((hasDerivAt_gaussianPDFReal_div_measureReal_Ici v _
      fun _ => rfl).1.pow 2).congr_deriv ?_
    push_cast
    ring
  exact ⟨integrable_comp_add_mul_mul_add_mul_gaussianReal hdm (fun v => (hK v).2) _ _ _ _,
    hasDerivAt_integral_comp_add_mul_gaussianReal (f := fun v => mills v ^ 2) (C := K) (k := 3)
      hf (fun v => (hK v).2) hm hσ hm' hσ'⟩

end AffineArgument

section

local notation "tail(" x ")" => Measure.real (gaussianReal 0 1) (Ici x)

/-- Averaging the log of the standard Gaussian tail at affine thresholds is continuous in
the two coefficients if the variable in the threshold has a second moment. -/
theorem continuous_integral_log_measureReal_gaussianReal_Ici_affine {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : MemLp X 2 μ) :
    Continuous fun p : ℝ × ℝ => ∫ z, Real.log (tail(p.1 + p.2 * X z)) ∂μ := by
  obtain ⟨C, -, hC⟩ := exists_abs_log_measureReal_gaussianReal_Ici_le
  exact continuous_integral_comp_add_smul_of_norm_le_pow (k := 2) hX
    (f := fun x => Real.log (tail(x)))
    (continuous_iff_continuousAt.2 fun x =>
      (hasDerivAt_log_measureReal_gaussianReal_Ici x).continuousAt) hC

end

end ProbabilityTheory

open ProbabilityTheory in
/-- For a continuous `f` of polynomial growth, the Gaussian average of `f ((τ - √q z) / √(ρ - q))`
is continuous in `τ`, `q` and `ρ` where `q < ρ`. -/
theorem ContinuousOn.integral_comp_gaussianReal_overlap {X F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set X} {τ q ρ : X → ℝ} (hτ : ContinuousOn τ s)
    (hq : ContinuousOn q s) (hρ : ContinuousOn ρ s) (hqρ : ∀ x ∈ s, q x < ρ x) {f : ℝ → F}
    (hf : Continuous f) {C : ℝ} {k : ℕ} (hC : ∀ v, ‖f v‖ ≤ C * (1 + |v|) ^ k) :
    ContinuousOn (fun x => ∫ z, f ((τ x - Real.sqrt (q x) * z) / Real.sqrt (ρ x - q x))
      ∂(gaussianReal 0 1)) s := by
  intro x hx
  have hg : Real.sqrt (ρ x - q x) ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 (hqρ x hx))).ne'
  have hs : ContinuousWithinAt (fun y => Real.sqrt (ρ y - q y)) s x :=
    ((hρ x hx).sub (hq x hx)).sqrt
  have h := (continuous_integral_comp_add_smul_of_norm_le_pow (𝕜 := ℝ)
    (memLp_id_gaussianReal (μ := 0) (v := 1) k) hf hC).continuousAt.comp_continuousWithinAt
      (ContinuousWithinAt.prodMk ((hτ x hx).div hs hg) ((hq x hx).sqrt.neg.div hs hg))
  simpa only [Function.comp_def, id_eq, smul_eq_mul, sub_eq_add_neg, add_div, div_mul_eq_mul_div,
    neg_mul, neg_div, Pi.div_apply, Pi.neg_apply] using h

open ProbabilityTheory in
/-- The Gaussian average of `log ℙ (ξ ≥ (τ - √q z) / √(ρ - q))` is continuous in `τ`, `q` and `ρ`
where `q < ρ`. -/
theorem ContinuousOn.integral_log_gaussianTail_overlap {X : Type*} [TopologicalSpace X]
    {s : Set X} {τ q ρ : X → ℝ} (hτ : ContinuousOn τ s) (hq : ContinuousOn q s)
    (hρ : ContinuousOn ρ s) (hqρ : ∀ x ∈ s, q x < ρ x) :
    ContinuousOn (fun x => ∫ z, Real.log ((gaussianReal 0 1).real
        (Ici ((τ x - Real.sqrt (q x) * z) / Real.sqrt (ρ x - q x)))) ∂(gaussianReal 0 1)) s := by
  obtain ⟨C, -, hC⟩ := exists_abs_log_measureReal_gaussianReal_Ici_le
  exact hτ.integral_comp_gaussianReal_overlap hq hρ hqρ (continuous_iff_continuousAt.2 fun v =>
    (hasDerivAt_log_measureReal_gaussianReal_Ici v).continuousAt) hC
