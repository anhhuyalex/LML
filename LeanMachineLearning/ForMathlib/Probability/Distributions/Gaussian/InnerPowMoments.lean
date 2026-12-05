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
`E y² = 1`, `E y⁴ = 3` of the standard normal law and the bound
`E (1 + |b + c y|)² ≤ 2 (1 + b² + c²)`.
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

/-- `E (1 + |b + c z|)² ≤ 2 (1 + b² + c²)` for a standard Gaussian `z`. -/
theorem integral_one_add_abs_add_mul_sq_gaussianReal_le (b c : ℝ) :
    ∫ z, (1 + |b + c * z|) ^ 2 ∂(gaussianReal 0 1) ≤ 2 * (1 + b ^ 2 + c ^ 2) := by
  have hz : Integrable (fun z : ℝ => z) (gaussianReal 0 1) := (memLp_id_gaussianReal 1).integrable
    le_rfl
  have hz2 : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hq : Integrable (fun z => 2 * (1 + (b + c * z) ^ 2)) (gaussianReal 0 1) := by
    have : (fun z : ℝ => 2 * (1 + (b + c * z) ^ 2)) =
        fun z => (2 + 2 * b ^ 2) + (4 * b * c) * z + (2 * c ^ 2) * z ^ 2 := by
      funext z; ring
    rw [this]
    exact ((integrable_const _).add (hz.const_mul _)).add (hz2.const_mul _)
  have hpt : ∀ z : ℝ, (1 + |b + c * z|) ^ 2 ≤ 2 * (1 + (b + c * z) ^ 2) := fun z => by
    nlinarith [sq_abs (b + c * z), sq_nonneg (1 - |b + c * z|)]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hq (ae_of_all _ hpt)).trans
    (le_of_eq ?_)
  have : (fun z : ℝ => 2 * (1 + (b + c * z) ^ 2)) =
      fun z => (2 + 2 * b ^ 2) + (4 * b * c) * z + (2 * c ^ 2) * z ^ 2 := by
    funext z; ring
  have h1 : Integrable (fun z : ℝ => (2 + 2 * b ^ 2) + 4 * b * c * z) (gaussianReal 0 1) :=
    (integrable_const _).add (hz.const_mul _)
  have h2 : Integrable (fun z : ℝ => 2 * c ^ 2 * z ^ 2) (gaussianReal 0 1) := hz2.const_mul _
  have h3 : Integrable (fun z : ℝ => 4 * b * c * z) (gaussianReal 0 1) := hz.const_mul _
  rw [this, integral_add h1 h2, integral_add (integrable_const _) h3, integral_const_mul,
    integral_const_mul, integral_const, integral_id_gaussianReal,
    integral_sq_gaussianReal_zero_one]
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

/-- Integrals of functions of `⟪a, g⟫` under `stdGaussian E` reduce to the real law. -/
theorem integral_comp_inner_stdGaussian (a : E) {f : ℝ → ℝ} (hf : AEStronglyMeasurable f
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
