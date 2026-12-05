/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianPiLinearForm
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianClassRecurrence

/-!
# Moments of the one-dimensional marginals of a standard Gaussian

For `g ∼ stdGaussian E` and `a : E`, the variable `⟪a, g⟫` is a centered real Gaussian of variance
`‖a‖²`. We record its first four moments (all integrable), together with the real moments
`E y² = 1`, `E y⁴ = 3` of the standard normal law and the second moment
`E (b + c y)² = (b + c m)² + c² v` for `y ∼ N(m, v)`.
-/

@[expose] public section

open MeasureTheory Module ProbabilityTheory
open scoped RealInnerProductSpace NNReal

namespace ProbabilityTheory

/-- `E y² = 1` for `y ∼ N(0, 1)`. -/
theorem integral_sq_gaussianReal_zero_one : ∫ y : ℝ, y ^ 2 ∂gaussianReal 0 1 = 1 := by
  simpa using integral_pow_add_two_gaussianReal 0

/-- `E y⁴ = 3` for `y ∼ N(0, 1)`. -/
theorem integral_pow_four_gaussianReal_zero_one : ∫ y : ℝ, y ^ 4 ∂gaussianReal 0 1 = 3 := by
  have := integral_pow_add_two_gaussianReal 2
  rw [integral_sq_gaussianReal_zero_one] at this
  norm_num at this
  exact this

/-- The second moment of an affine function of a Gaussian: for `z ∼ N(m, v)`,
`E (b + c z)² = (b + c m)² + c² v`. -/
theorem integral_add_mul_sq_gaussianReal (b c m : ℝ) (v : ℝ≥0) :
    ∫ z, (b + c * z) ^ 2 ∂(gaussianReal m v) = (b + c * m) ^ 2 + c ^ 2 * v := by
  have hz : Integrable (fun z : ℝ => z) (gaussianReal m v) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hz2 : Integrable (fun z : ℝ => z ^ 2) (gaussianReal m v) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hvar : ∫ z, z ^ 2 ∂(gaussianReal m v) = v + m ^ 2 := by
    have h := variance_eq_sub (memLp_id_gaussianReal (μ := m) (v := v) 2)
    rw [variance_id_gaussianReal] at h
    simp only [id, Pi.pow_apply, integral_id_gaussianReal] at h
    linarith
  have h1 : Integrable (fun z : ℝ => b ^ 2 + 2 * b * c * z) (gaussianReal m v) :=
    (integrable_const _).add (hz.const_mul _)
  have h2 : Integrable (fun z : ℝ => c ^ 2 * z ^ 2) (gaussianReal m v) := hz2.const_mul _
  have h3 : Integrable (fun z : ℝ => 2 * b * c * z) (gaussianReal m v) := hz.const_mul _
  have e : (fun z : ℝ => (b + c * z) ^ 2) = fun z => b ^ 2 + 2 * b * c * z + c ^ 2 * z ^ 2 := by
    funext z; ring
  rw [e, integral_add h1 h2, integral_add (integrable_const _) h3, integral_const_mul,
    integral_const_mul, integral_const, integral_id_gaussianReal, hvar]
  simp only [probReal_univ, one_smul]
  ring

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **One-dimensional marginals of a standard Gaussian, as a rescaled standard normal.** For
`g ∼ stdGaussian E`, `⟪a, g⟫` has the law of `‖a‖ * y` with `y ∼ N(0, 1)`. -/
theorem map_inner_stdGaussian_eq_map_mul (a : E) :
    (stdGaussian E).map (fun g => ⟪a, g⟫) = (gaussianReal 0 1).map (fun y => ‖a‖ * y) := by
  rw [map_inner_stdGaussian, gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext
    simp

/-- Integrals of functions of `⟪a, g⟫` under `stdGaussian E` reduce to the real law; the
function is valued in any real normed space. -/
theorem integral_comp_inner_stdGaussian {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : E) {f : ℝ → F} (hf : AEStronglyMeasurable f
    ((gaussianReal 0 1).map (fun y => ‖a‖ * y))) :
    ∫ g, f ⟪a, g⟫ ∂stdGaussian E = ∫ y, f (‖a‖ * y) ∂gaussianReal 0 1 := by
  rw [← integral_map (φ := fun y : ℝ => ‖a‖ * y) (by fun_prop) hf,
    ← map_inner_stdGaussian_eq_map_mul a,
    integral_map (by fun_prop) (map_inner_stdGaussian_eq_map_mul a ▸ hf)]

/-- Every power of `⟪a, g⟫` is integrable under `stdGaussian E`. -/
theorem integrable_inner_pow_stdGaussian (a : E) (k : ℕ) :
    Integrable (fun g => ⟪a, g⟫ ^ k) (stdGaussian E) := by
  have h : Integrable (fun y : ℝ => (‖a‖ * y) ^ k) (gaussianReal 0 1) := by
    simp_rw [mul_pow]
    exact (integrable_pow_gaussianReal 0 1 k).const_mul _
  have hm : Integrable (fun t : ℝ => t ^ k) ((stdGaussian E).map (fun g => ⟪a, g⟫)) := by
    rw [map_inner_stdGaussian_eq_map_mul,
      integrable_map_measure (by fun_prop) (by fun_prop : AEMeasurable (fun y : ℝ => ‖a‖ * y) _)]
    exact h
  exact (integrable_map_measure (by fun_prop : AEStronglyMeasurable (fun t : ℝ => t ^ k) _)
    (by fun_prop : AEMeasurable (fun g : E => ⟪a, g⟫) _)).1 hm

/-- `E ⟪a, g⟫ ^ k = ‖a‖ ^ k E y ^ k`. -/
theorem integral_inner_pow_stdGaussian (a : E) (k : ℕ) :
    ∫ g, ⟪a, g⟫ ^ k ∂stdGaussian E = ‖a‖ ^ k * ∫ y : ℝ, y ^ k ∂gaussianReal 0 1 := by
  rw [integral_comp_inner_stdGaussian a (f := fun t => t ^ k) (by fun_prop)]
  simp_rw [mul_pow]
  exact integral_const_mul _ _

end Inner

end ProbabilityTheory
