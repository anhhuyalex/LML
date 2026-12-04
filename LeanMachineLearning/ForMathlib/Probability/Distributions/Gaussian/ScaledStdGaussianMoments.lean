/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.InnerPowMoments
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ScaledStdGaussian

/-!
# Moments of a rescaled standard Gaussian

For `s > 0` let `ν = (stdGaussian E).map (fun g => (√s)⁻¹ • g)`, the Gaussian of variance `1 / s`.
For `w : E` and `v ∼ ν`:

* `E ⟪w, v⟫ = E ⟪w, v⟫ ^ 3 = 0`, `E ⟪w, v⟫ ^ 2 = ‖w‖² / s`, `E ⟪w, v⟫ ^ 4 = 3 ‖w‖⁴ / s²`;
* `E ‖v‖² = dim E / s`;
* `∫ f dν = (s / 2 π) ^ (d / 2) ∫ f z exp (-s ‖z‖² / 2) dz`.
-/

@[expose] public section

open MeasureTheory Module ProbabilityTheory
open scoped RealInnerProductSpace

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **`ν`-integrals as Lebesgue integrals against the Gaussian density.** -/
theorem integral_map_inv_sqrt_smul_stdGaussian {s : ℝ} (hs : 0 < s) (f : E → ℝ) :
    ∫ v, f v ∂(stdGaussian E).map (fun g => (Real.sqrt s)⁻¹ • g) =
      (s / (2 * Real.pi)) ^ ((finrank ℝ E : ℝ) / 2) *
        ∫ z, Real.exp (-(s * ‖z‖ ^ 2 / 2)) * f z := by
  rw [map_inv_sqrt_smul_stdGaussian_eq_withDensity hs,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h : ∀ z : E, (ENNReal.ofReal ((s / (2 * Real.pi)) ^ ((finrank ℝ E : ℝ) / 2) *
      Real.exp (-(s * ‖z‖ ^ 2 / 2)))).toReal * f z =
      (s / (2 * Real.pi)) ^ ((finrank ℝ E : ℝ) / 2) * (Real.exp (-(s * ‖z‖ ^ 2 / 2)) * f z) :=
    fun z => by rw [ENNReal.toReal_ofReal (by positivity), mul_assoc]
  simp_rw [smul_eq_mul, h]
  exact integral_const_mul _ _

/-- **`ν`-integrability from Lebesgue integrability against the Gaussian density.** -/
theorem integrable_map_inv_sqrt_smul_stdGaussian_of_integrable_mul {s : ℝ} (hs : 0 < s)
    {f : E → ℝ} (hf : Integrable (fun z => Real.exp (-(s * ‖z‖ ^ 2 / 2)) * f z)) :
    Integrable f ((stdGaussian E).map (fun g => (Real.sqrt s)⁻¹ • g)) := by
  rw [map_inv_sqrt_smul_stdGaussian_eq_withDensity hs,
    integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h : ∀ z : E, (ENNReal.ofReal ((s / (2 * Real.pi)) ^ ((finrank ℝ E : ℝ) / 2) *
      Real.exp (-(s * ‖z‖ ^ 2 / 2)))).toReal • f z =
      (s / (2 * Real.pi)) ^ ((finrank ℝ E : ℝ) / 2) * (Real.exp (-(s * ‖z‖ ^ 2 / 2)) * f z) :=
    fun z => by rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_assoc]
  simp_rw [h]
  exact hf.const_mul _

/-- `ν`-integrals of continuous functions are integrals of `f (c • g)` under `stdGaussian E`. -/
theorem integral_map_inv_sqrt_smul_stdGaussian_comp (s : ℝ) {f : E → ℝ} (hf : Continuous f) :
    ∫ v, f v ∂(stdGaussian E).map (fun g => (Real.sqrt s)⁻¹ • g) =
      ∫ g, f ((Real.sqrt s)⁻¹ • g) ∂stdGaussian E :=
  integral_map (by fun_prop) hf.aestronglyMeasurable

/-- `⟪w, c • g⟫ ^ k` is integrable under `stdGaussian E`. -/
theorem integrable_inner_pow_smul_stdGaussian (c : ℝ) (w : E) (k : ℕ) :
    Integrable (fun g => ⟪w, c • g⟫ ^ k) (stdGaussian E) := by
  simp_rw [inner_smul_right, mul_pow]
  exact (integrable_inner_pow_stdGaussian w k).const_mul _

/-- **Moments of the marginals of `ν`.** `E ⟪w, v⟫ ^ k = ((√s)⁻¹ ‖w‖) ^ k E y ^ k`, `y ∼ N(0,1)`. -/
theorem integral_inner_pow_map_inv_sqrt_smul_stdGaussian (s : ℝ) (w : E) (k : ℕ) :
    ∫ v, ⟪w, v⟫ ^ k ∂(stdGaussian E).map (fun g => (Real.sqrt s)⁻¹ • g) =
      ((Real.sqrt s)⁻¹ * ‖w‖) ^ k * ∫ y : ℝ, y ^ k ∂gaussianReal 0 1 := by
  rw [integral_map_inv_sqrt_smul_stdGaussian_comp s
    (by fun_prop : Continuous fun v : E => ⟪w, v⟫ ^ k)]
  simp_rw [inner_smul_right, mul_pow]
  rw [integral_const_mul, integral_inner_pow_stdGaussian]
  ring

/-- `⟪w, v⟫ ^ k` is `ν`-integrable. -/
theorem integrable_inner_pow_map_inv_sqrt_smul_stdGaussian (s : ℝ) (w : E) (k : ℕ) :
    Integrable (fun v => ⟪w, v⟫ ^ k) ((stdGaussian E).map (fun g => (Real.sqrt s)⁻¹ • g)) := by
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  exact integrable_inner_pow_smul_stdGaussian _ w k

/-- `‖v‖² = ∑ j, ⟪b j, v⟫²` for an orthonormal basis, so its `ν`-mean is `dim E / s`. -/
theorem integral_norm_sq_map_inv_sqrt_smul_stdGaussian {s : ℝ} (hs : 0 < s) :
    ∫ v, ‖v‖ ^ 2 ∂(stdGaussian E).map (fun g => (Real.sqrt s)⁻¹ • g) =
      (finrank ℝ E : ℝ) / s := by
  have hb : ∀ v : E, ‖v‖ ^ 2 = ∑ j, ⟪(stdOrthonormalBasis ℝ E) j, v⟫ ^ 2 := fun v => by
    rw [← (stdOrthonormalBasis ℝ E).sum_sq_norm_inner_right v]
    simp [Real.norm_eq_abs, sq_abs]
  simp_rw [hb]
  rw [integral_finsetSum _ fun j _ => integrable_inner_pow_map_inv_sqrt_smul_stdGaussian s _ 2]
  simp_rw [integral_inner_pow_map_inv_sqrt_smul_stdGaussian]
  simp only [integral_sq_gaussianReal_zero_one, (stdOrthonormalBasis ℝ E).norm_eq_one, mul_one,
    inv_pow, Real.sq_sqrt hs.le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [div_eq_mul_inv]

/-- `‖v‖²` is `ν`-integrable. -/
theorem integrable_norm_sq_map_inv_sqrt_smul_stdGaussian (s : ℝ) :
    Integrable (fun v : E => ‖v‖ ^ 2) ((stdGaussian E).map (fun g => (Real.sqrt s)⁻¹ • g)) := by
  have hb : ∀ v : E, ‖v‖ ^ 2 = ∑ j, ⟪(stdOrthonormalBasis ℝ E) j, v⟫ ^ 2 := fun v => by
    rw [← (stdOrthonormalBasis ℝ E).sum_sq_norm_inner_right v]
    simp [Real.norm_eq_abs, sq_abs]
  simp_rw [hb]
  exact integrable_finsetSum _ fun j _ => integrable_inner_pow_map_inv_sqrt_smul_stdGaussian s _ 2

end ProbabilityTheory
