/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.StdGaussianRadial

/-!
# Moments of the one-dimensional marginals of a standard Gaussian

For `g ∼ stdGaussian E` and `a : E`, the variable `⟪a, g⟫` is a centered real Gaussian of variance
`‖a‖²`. We record its first four moments (all integrable), together with the real moments
`E y² = 1`, `E y⁴ = 3` of the standard normal law.
-/

@[expose] public section

open MeasureTheory Module ProbabilityTheory
open scoped RealInnerProductSpace NNReal

namespace ProbabilityTheory

/-- The `χ²` moments of a one-dimensional standard Gaussian: `E (y²)^j = ∏_{i<j} (1 + 2 i)`. -/
theorem integral_sq_pow_gaussianReal_zero_one (j : ℕ) :
    ∫ y : ℝ, (y ^ 2) ^ j ∂gaussianReal 0 1 = ∏ i ∈ Finset.range j, (1 + 2 * (i : ℝ)) := by
  have h := integral_sumSq_pow_pi_gaussianReal (ι := Unit) j
  have e : ∫ g : Unit → ℝ, (∑ i, g i ^ 2) ^ j ∂(Measure.pi fun _ : Unit => gaussianReal 0 1) =
      ∫ y : ℝ, (y ^ 2) ^ j ∂gaussianReal 0 1 := by
    rw [← (measurePreserving_funUnique (gaussianReal 0 1) Unit).integral_comp'
      (f := MeasurableEquiv.funUnique Unit ℝ) (g := fun y : ℝ => (y ^ 2) ^ j)]
    simp
  rw [← e, h]
  simp

/-- `E y² = 1` for `y ∼ N(0, 1)`. -/
theorem integral_sq_gaussianReal_zero_one : ∫ y : ℝ, y ^ 2 ∂gaussianReal 0 1 = 1 := by
  simpa using integral_sq_pow_gaussianReal_zero_one 1

/-- `E y⁴ = 3` for `y ∼ N(0, 1)`. -/
theorem integral_pow_four_gaussianReal_zero_one : ∫ y : ℝ, y ^ 4 ∂gaussianReal 0 1 = 3 := by
  have := integral_sq_pow_gaussianReal_zero_one 2
  simp only [← pow_mul, Finset.prod_range_succ, Finset.prod_range_zero] at this
  norm_num at this
  exact this

/-- Odd moments of a centred real Gaussian vanish: `E y ^ (2 j + 1) = 0` for `y ∼ N(0, 1)`. -/
theorem integral_odd_pow_gaussianReal_zero_one {k : ℕ} (hk : Odd k) :
    ∫ y : ℝ, y ^ k ∂gaussianReal 0 1 = 0 := by
  have h : ∫ y : ℝ, (-y) ^ k ∂gaussianReal 0 1 = ∫ y : ℝ, y ^ k ∂gaussianReal 0 1 := by
    have := gaussianReal_map_neg (μ := 0) (v := 1)
    rw [neg_zero] at this
    conv_rhs => rw [← this]
    rw [integral_map (by fun_prop) (by fun_prop)]
  simp_rw [hk.neg_pow] at h
  rw [integral_neg] at h
  linarith

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **One-dimensional marginals of a standard Gaussian.** For `g ∼ stdGaussian E`,
`⟪a, g⟫` has the law `N(0, ‖a‖²)`, i.e. the law of `‖a‖ * y` with `y ∼ N(0, 1)`. -/
theorem map_inner_stdGaussian (a : E) :
    (stdGaussian E).map (fun g => ⟪a, g⟫) = (gaussianReal 0 1).map (fun y => ‖a‖ * y) := by
  have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) (innerSL ℝ a)
  have h0 : (stdGaussian E)[innerSL ℝ a] = 0 := integral_strongDual_stdGaussian _
  rw [h0, variance_dual_stdGaussian, innerSL_apply_norm] at h
  have h2 : (fun g => ⟪a, g⟫) = innerSL ℝ a := by ext g; simp
  rw [h2, h, gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext
    simp [Real.toNNReal_of_nonneg (sq_nonneg _)]

/-- Integrals of functions of `⟪a, g⟫` under `stdGaussian E` reduce to the real law. -/
theorem integral_comp_inner_stdGaussian (a : E) {f : ℝ → ℝ} (hf : AEStronglyMeasurable f
    ((gaussianReal 0 1).map (fun y => ‖a‖ * y))) :
    ∫ g, f ⟪a, g⟫ ∂stdGaussian E = ∫ y, f (‖a‖ * y) ∂gaussianReal 0 1 := by
  rw [← integral_map (φ := fun y : ℝ => ‖a‖ * y) (by fun_prop) hf,
    ← map_inner_stdGaussian a, integral_map (by fun_prop) (map_inner_stdGaussian a ▸ hf)]

/-- Every power of a real Gaussian variable is integrable. -/
theorem integrable_pow_gaussianReal (k : ℕ) :
    Integrable (fun y : ℝ => y ^ k) (gaussianReal 0 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have := (memLp_id_gaussianReal (μ := 0) (v := 1) (k : ℝ≥0)).integrable_norm_pow
      (by simpa using hk.ne')
    exact (integrable_norm_iff (by fun_prop)).1 (by simpa [norm_pow] using this)

/-- Every power of `⟪a, g⟫` is integrable under `stdGaussian E`. -/
theorem integrable_inner_pow_stdGaussian (a : E) (k : ℕ) :
    Integrable (fun g => ⟪a, g⟫ ^ k) (stdGaussian E) := by
  have h : Integrable (fun y : ℝ => (‖a‖ * y) ^ k) (gaussianReal 0 1) := by
    simp_rw [mul_pow]
    exact (integrable_pow_gaussianReal k).const_mul _
  have hm : Integrable (fun t : ℝ => t ^ k) ((stdGaussian E).map (fun g => ⟪a, g⟫)) := by
    rw [map_inner_stdGaussian,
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
