/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
import LeanMachineLearning.Optimization.NTK.ReLU.ArcCosine
import LeanMachineLearning.Optimization.NTK.Shallow.Kernel
public import LeanMachineLearning.Optimization.Renormalization.Activation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Two half-spaces and a Gaussian vector

Two linear classifiers with normal vectors `x` and `y` give a standard Gaussian vector the same
label with probability `1 - θ / π`, where `θ` is the angle between `x` and `y`.

## Main results

* `ProbabilityTheory.integral_threshold_mul_threshold_pi_gaussianReal`: the probability that both
  labels are positive.
* `ProbabilityTheory.measureReal_pi_gaussianReal_sign_iff`: the probability of the same label.
* `Real.two_mul_sqrt_le_arccos`: the angle with the cosine `1 - 2 u` is at least `2 √u`.

## References

* Y. Cho and L. K. Saul, *Kernel methods for deep learning*, NIPS (2009), for the probability that
  both labels are positive.
-/

public section

open MeasureTheory Real Set
open scoped Matrix
open NeuralNetwork (threshold)

/-- The angle whose cosine is `1 - 2 u` is at least `2 √u`. -/
theorem Real.two_mul_sqrt_le_arccos {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    2 * √u ≤ arccos (1 - 2 * u) := by
  have h := one_sub_sq_div_two_le_cos (x := arccos (1 - 2 * u))
  rw [cos_arccos (by linarith) (by linarith)] at h
  refine le_of_sq_le_sq ?_ (arccos_nonneg _)
  rw [mul_pow, sq_sqrt h0]
  linarith

namespace ProbabilityTheory

/-- **The mass of the intersection of two half-spaces** under the standard Gaussian law. The normal
vectors `x` and `y` are arbitrary nonzero vectors. -/
theorem integral_threshold_mul_threshold_pi_gaussianReal {ι : Type*} [Fintype ι] {x y : ι → ℝ}
    (hx : 0 < x ⬝ᵥ x) (hy : 0 < y ⬝ᵥ y) :
    ∫ u, threshold (x ⬝ᵥ u) * threshold (y ⬝ᵥ u) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
      1 / 4 + 1 / (2 * π) * arcsin (x ⬝ᵥ y / √((x ⬝ᵥ x) * (y ⬝ᵥ y))) := by
  have hm (a : ι → ℝ) : Measurable fun u : ι → ℝ => a ⬝ᵥ u := by
    simp only [dotProduct]
    fun_prop
  have hS : (Matrix.of fun r s : Fin 2 => ![x, y] r ⬝ᵥ ![x, y] s) =
      !![x ⬝ᵥ x, x ⬝ᵥ y; x ⬝ᵥ y, y ⬝ᵥ y] := by
    ext r s
    fin_cases r <;> fin_cases s <;> simp [dotProduct_comm y x]
  have hpos : (!![x ⬝ᵥ x, x ⬝ᵥ y; x ⬝ᵥ y, y ⬝ᵥ y] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
    rw [← hS]
    convert Matrix.posSemidef_self_mul_conjTranspose (Matrix.of ![x, y]) using 1
    ext r s
    simp [Matrix.mul_apply, dotProduct]
  rw [← NTK.expected_reluIndicator_mul_reluIndicator_bivariate _ _ _ hx hy hpos, ← hS,
    ← map_toLp_dotProduct_pi_gaussianReal, integral_map]
  · simp
  · exact ((PiLp.continuous_toLp 2 _).measurable.comp
      (Measurable.of_eval fun r => hm _)).aemeasurable
  · exact ((NeuralNetwork.measurable_threshold.comp (by fun_prop)).mul
      (NeuralNetwork.measurable_threshold.comp (by fun_prop))).aestronglyMeasurable

/-- **Two half-spaces agree on a Gaussian vector with probability `1 - θ / π`,** where `θ` is the
angle between their normal vectors `x` and `y`. -/
theorem measureReal_pi_gaussianReal_sign_iff {ι : Type*} [Fintype ι] {x y : ι → ℝ}
    (hx : 0 < x ⬝ᵥ x) (hy : 0 < y ⬝ᵥ y) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real {u | 0 ≤ x ⬝ᵥ u ↔ 0 ≤ y ⬝ᵥ u} =
      1 - arccos (x ⬝ᵥ y / √((x ⬝ᵥ x) * (y ⬝ᵥ y))) / π := by
  have hm (a : ι → ℝ) : Measurable fun u : ι → ℝ => a ⬝ᵥ u := by
    simp only [dotProduct]
    fun_prop
  have h1 {a : ι → ℝ} (ha : 0 < a ⬝ᵥ a) :
      ∫ u, threshold (a ⬝ᵥ u) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = 1 / 2 := by
    have h := integral_threshold_mul_threshold_pi_gaussianReal ha ha
    have e (s : ℝ) : threshold s * threshold s = threshold s := by
      rcases NeuralNetwork.threshold_eq_zero_or_one s with h | h <;> simp [h]
    simp only [e] at h
    rw [h, sqrt_mul_self ha.le, div_self ha.ne', arcsin_one]
    field_simp
    norm_num
  have hi (a : ι → ℝ) : Integrable (fun u => threshold (a ⬝ᵥ u))
      (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    .of_bound (NeuralNetwork.measurable_threshold.comp (hm a)).aestronglyMeasurable 1
      (.of_forall fun u => NTK.abs_reluIndicator_le _)
  have hi2 : Integrable (fun u => threshold (x ⬝ᵥ u) * threshold (y ⬝ᵥ u))
      (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    (hi x).mul_bdd (c := 1) (hi y).aestronglyMeasurable
      (.of_forall fun u => NTK.abs_reluIndicator_le _)
  have hE : MeasurableSet {u | 0 ≤ x ⬝ᵥ u ↔ 0 ≤ y ⬝ᵥ u} :=
    measurableSet_setOfPred.2 ((measurableSet_setOfPred.1 (measurableSet_le measurable_const
      (hm x))).iff (measurableSet_setOfPred.1 (measurableSet_le measurable_const (hm y))))
  calc (Measure.pi fun _ : ι => gaussianReal 0 1).real {u | 0 ≤ x ⬝ᵥ u ↔ 0 ≤ y ⬝ᵥ u}
      = ∫ u, (1 - threshold (x ⬝ᵥ u) - threshold (y ⬝ᵥ u) +
          2 * (threshold (x ⬝ᵥ u) * threshold (y ⬝ᵥ u)))
            ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
        rw [← integral_indicator_one hE]
        refine integral_congr_ae (.of_forall fun u => ?_)
        by_cases hu : 0 ≤ x ⬝ᵥ u <;> by_cases hv : 0 ≤ y ⬝ᵥ u <;>
          simp [hu, hv, NeuralNetwork.threshold_def, indicator]
        norm_num
    _ = 1 - arccos (x ⬝ᵥ y / √((x ⬝ᵥ x) * (y ⬝ᵥ y))) / π := by
        have i1 : Integrable (fun u => 1 - threshold (x ⬝ᵥ u))
            (Measure.pi fun _ : ι => gaussianReal 0 1) := (integrable_const _).sub (hi x)
        have i2 : Integrable (fun u => 1 - threshold (x ⬝ᵥ u) - threshold (y ⬝ᵥ u))
            (Measure.pi fun _ : ι => gaussianReal 0 1) := i1.sub (hi y)
        rw [integral_add i2 (hi2.const_mul 2), integral_sub i1 (hi y),
          integral_sub (integrable_const _) (hi x), integral_const_mul]
        simp only [h1 hx, h1 hy, integral_threshold_mul_threshold_pi_gaussianReal hx hy,
          integral_const, probReal_univ, arccos_eq_pi_div_two_sub_arcsin]
        field_simp
        ring

end ProbabilityTheory
