/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.StdGaussianRadial

/-!
# Rescaled standard Gaussians: density and moments

For `s > 0` let `ν = (stdGaussian E).map (fun g => (√s)⁻¹ • g)`, the law of `g / √s` for `g` a
standard Gaussian of a finite-dimensional real inner product space `E` of dimension `d` (the
Gaussian of variance `1 / s`).

* `ProbabilityTheory.map_inv_sqrt_smul_stdGaussian_eq_withDensity`: `ν` has the Lebesgue density
  `(s / (2 π)) ^ (d / 2) exp (-s ‖z‖² / 2)`.
* `∫ f dν = (s / 2 π) ^ (d / 2) ∫ f z exp (-s ‖z‖² / 2) dz`, also for `f` valued in a normed
  space (`ProbabilityTheory.integral_map_inv_sqrt_smul_stdGaussian_eq_smul`).
* For `w : E` and `v ∼ ν`: `E ⟪w, v⟫ = E ⟪w, v⟫ ^ 3 = 0`, `E ⟪w, v⟫ ^ 2 = ‖w‖² / s`,
  `E ⟪w, v⟫ ^ 4 = 3 ‖w‖⁴ / s²`, and `E ‖v‖² = dim E / s`.
-/

@[expose] public section

open MeasureTheory Module ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **A rescaled standard Gaussian has an explicit density:** for `a > 0`, the law of
`g / √a`, `g ∼ stdGaussian E`, has Lebesgue density `(a / (2 π)) ^ (d / 2) exp (-a ‖z‖² / 2)`. -/
theorem map_inv_sqrt_smul_stdGaussian_eq_withDensity {a : ℝ} (ha : 0 < a) :
    (stdGaussian E).map (fun g => (Real.sqrt a)⁻¹ • g) =
      (volume : Measure E).withDensity fun z => ENNReal.ofReal
        ((a / (2 * Real.pi)) ^ ((finrank ℝ E : ℝ) / 2) * Real.exp (-(a * ‖z‖ ^ 2 / 2))) := by
  set c : ℝ := (Real.sqrt a)⁻¹ with hc
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hc0 : 0 < c := inv_pos.2 hsa
  have hca : a * c ^ 2 = 1 := by
    rw [hc, inv_pow, Real.sq_sqrt ha.le]; field_simp
  set d : ℝ := (finrank ℝ E : ℝ) with hd
  have hcd : |(c ^ finrank ℝ E)⁻¹| = a ^ (d / 2) := by
    rw [abs_of_nonneg (by positivity), hc, inv_pow, inv_inv, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul ha.le, ← hd]
    ring_nf
  have hmeas : Measurable fun g : E => c • g := measurable_const_smul c
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  set ρ₁ : E → ℝ≥0∞ := fun x => ENNReal.ofReal
    ((2 * Real.pi) ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)) with hρ₁
  set ρ₂ : E → ℝ≥0∞ := fun z => ENNReal.ofReal
    ((a / (2 * Real.pi)) ^ (d / 2) * Real.exp (-(a * ‖z‖ ^ 2 / 2))) with hρ₂
  have hφc : Measurable fun z => φ (c • z) := hφ.comp hmeas
  rw [lintegral_map hφ hmeas, stdGaussian_eq_withDensity,
    lintegral_withDensity_eq_lintegral_mul (f := ρ₁) (g := fun z => φ (c • z)) _ (by fun_prop) hφc,
    lintegral_withDensity_eq_lintegral_mul (f := ρ₂) (g := φ) _ (by fun_prop) hφ]
  have hF : Measurable (ρ₂ * φ) := by fun_prop
  have h1 : ∫⁻ z, (ρ₂ * φ) (c • z) = ENNReal.ofReal (a ^ (d / 2)) * ∫⁻ w, (ρ₂ * φ) w := by
    have := Measure.map_addHaar_smul (volume : Measure E) hc0.ne'
    rw [← lintegral_map hF hmeas, this, lintegral_smul_measure, hcd]
    rfl
  have h2 : ∀ z, (ρ₂ * φ) (c • z) =
      ENNReal.ofReal (a ^ (d / 2)) * ((ρ₁ * fun z => φ (c • z)) z) := by
    intro z
    have hn : ‖c • z‖ ^ 2 = c ^ 2 * ‖z‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hc0.le, mul_pow]
    simp only [Pi.mul_apply, hρ₁, hρ₂, hn]
    have e1 : (a / (2 * Real.pi)) ^ (d / 2) = a ^ (d / 2) * (2 * Real.pi) ^ (-d / 2) := by
      rw [Real.div_rpow ha.le (by positivity), div_eq_mul_inv, neg_div,
        Real.rpow_neg (by positivity)]
    have e2 : -(a * (c ^ 2 * ‖z‖ ^ 2) / 2) = -‖z‖ ^ 2 / 2 := by
      linear_combination (-‖z‖ ^ 2 / 2) * hca
    rw [e1, e2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_assoc]
  simp_rw [h2] at h1
  rw [lintegral_const_mul _ (by fun_prop)] at h1
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 (by positivity)).ne'
    ENNReal.ofReal_ne_top).1 h1

/-! ### Integrals against `ν` -/

/-- **`ν`-integrals as Lebesgue integrals against the Gaussian density,** for functions valued in
any real normed space. -/
theorem integral_map_inv_sqrt_smul_stdGaussian_eq_smul {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {s : ℝ} (hs : 0 < s) (f : E → V) :
    ∫ v, f v ∂(stdGaussian E).map (fun g => (Real.sqrt s)⁻¹ • g) =
      (s / (2 * Real.pi)) ^ ((finrank ℝ E : ℝ) / 2) •
        ∫ z, Real.exp (-(s * ‖z‖ ^ 2 / 2)) • f z := by
  rw [map_inv_sqrt_smul_stdGaussian_eq_withDensity hs,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (by positivity), smul_smul]

/-- **`ν`-integrals as Lebesgue integrals against the Gaussian density.** -/
theorem integral_map_inv_sqrt_smul_stdGaussian {s : ℝ} (hs : 0 < s) (f : E → ℝ) :
    ∫ v, f v ∂(stdGaussian E).map (fun g => (Real.sqrt s)⁻¹ • g) =
      (s / (2 * Real.pi)) ^ ((finrank ℝ E : ℝ) / 2) *
        ∫ z, Real.exp (-(s * ‖z‖ ^ 2 / 2)) * f z := by
  simpa only [smul_eq_mul] using integral_map_inv_sqrt_smul_stdGaussian_eq_smul hs f

/-- **`ν`-integrability from Lebesgue integrability against the Gaussian density,** for functions
valued in any real normed space. -/
theorem integrable_map_inv_sqrt_smul_stdGaussian_of_integrable_smul {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {s : ℝ} (hs : 0 < s)
    {f : E → V} (hf : Integrable (fun z => Real.exp (-(s * ‖z‖ ^ 2 / 2)) • f z)) :
    Integrable f ((stdGaussian E).map (fun g => (Real.sqrt s)⁻¹ • g)) := by
  rw [map_inv_sqrt_smul_stdGaussian_eq_withDensity hs,
    integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine (hf.smul ((s / (2 * Real.pi)) ^ ((finrank ℝ E : ℝ) / 2))).congr
    (ae_of_all _ fun z => ?_)
  simp only [Pi.smul_apply]
  rw [ENNReal.toReal_ofReal (by positivity), smul_smul]

/-- **`ν`-integrability from Lebesgue integrability against the Gaussian density.** -/
theorem integrable_map_inv_sqrt_smul_stdGaussian_of_integrable_mul {s : ℝ} (hs : 0 < s)
    {f : E → ℝ} (hf : Integrable (fun z => Real.exp (-(s * ‖z‖ ^ 2 / 2)) * f z)) :
    Integrable f ((stdGaussian E).map (fun g => (Real.sqrt s)⁻¹ • g)) :=
  integrable_map_inv_sqrt_smul_stdGaussian_of_integrable_smul hs (by simpa only [smul_eq_mul])

/-- **Moments of the marginals of `ν`.** `E ⟪w, v⟫ ^ k = ((√s)⁻¹ ‖w‖) ^ k E y ^ k`, `y ∼ N(0,1)`. -/
theorem integral_inner_pow_map_inv_sqrt_smul_stdGaussian (s : ℝ) (w : E) (k : ℕ) :
    ∫ v, ⟪w, v⟫ ^ k ∂(stdGaussian E).map (fun g => (Real.sqrt s)⁻¹ • g) =
      ((Real.sqrt s)⁻¹ * ‖w‖) ^ k * ∫ y : ℝ, y ^ k ∂gaussianReal 0 1 := by
  have hc : Continuous fun v : E => ⟪w, v⟫ ^ k := by fun_prop
  rw [integral_map (by fun_prop) hc.aestronglyMeasurable]
  simp_rw [inner_smul_right, mul_pow]
  rw [integral_const_mul, integral_inner_pow_stdGaussian]
  ring

/-- `⟪w, v⟫ ^ k` is `ν`-integrable. -/
theorem integrable_inner_pow_map_inv_sqrt_smul_stdGaussian (s : ℝ) (w : E) (k : ℕ) :
    Integrable (fun v => ⟪w, v⟫ ^ k) ((stdGaussian E).map (fun g => (Real.sqrt s)⁻¹ • g)) := by
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, inner_smul_right, mul_pow]
  exact (integrable_inner_pow_stdGaussian w k).const_mul _

/-- `‖v‖² = ∑ j, ⟪b j, v⟫²` for an orthonormal basis, so its `ν`-mean is `dim E / s`. -/
theorem integral_norm_sq_map_inv_sqrt_smul_stdGaussian {s : ℝ} (hs : 0 < s) :
    ∫ v, ‖v‖ ^ 2 ∂(stdGaussian E).map (fun g => (Real.sqrt s)⁻¹ • g) =
      (finrank ℝ E : ℝ) / s := by
  simp_rw [← (stdOrthonormalBasis ℝ E).sum_sq_inner_right]
  rw [integral_finsetSum _ fun j _ => integrable_inner_pow_map_inv_sqrt_smul_stdGaussian s _ 2]
  simp_rw [integral_inner_pow_map_inv_sqrt_smul_stdGaussian]
  simp only [integral_sq_gaussianReal_zero_one, (stdOrthonormalBasis ℝ E).norm_eq_one, mul_one,
    inv_pow, Real.sq_sqrt hs.le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [div_eq_mul_inv]

/-- `‖v‖²` is `ν`-integrable. -/
theorem integrable_norm_sq_map_inv_sqrt_smul_stdGaussian (s : ℝ) :
    Integrable (fun v : E => ‖v‖ ^ 2) ((stdGaussian E).map (fun g => (Real.sqrt s)⁻¹ • g)) := by
  simp_rw [← (stdOrthonormalBasis ℝ E).sum_sq_inner_right]
  exact integrable_finsetSum _ fun j _ => integrable_inner_pow_map_inv_sqrt_smul_stdGaussian s _ 2

end ProbabilityTheory
