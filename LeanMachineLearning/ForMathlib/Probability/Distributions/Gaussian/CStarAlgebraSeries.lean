/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.LinearInequalities
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Real.Sqrt
import TauCeti.Analysis.CStarAlgebra.CauchySchwarz
import TauCeti.Probability.Concentration.Poincare.Gaussian.Basic
import TauCeti.Probability.Concentration.Poincare.Gaussian.LogSobolev.Multivariate
import TauCeti.Probability.Concentration.Poincare.Lipschitz

/-!
# The norm of a Gaussian series in a C⋆-algebra

Let `ξ i` be independent standard Gaussian variables and let `a i` be fixed elements of a unital
C⋆-algebra, for example matrices with the operator norm. The norm of `∑ i, ξ i a i` is a function
of `ξ` with the Lipschitz constant `σ = ‖∑ i, a i⋆ a i‖ ^ (1/2)`, by the Cauchy–Schwarz inequality.
So its variance is at most `σ²`, and it exceeds its mean by `t` with probability at most
`exp (-t² / (2 σ²))`. No dimension enters. For Hermitian matrices, the mean is bounded in
`ProbabilityTheory.integral_norm_sum_smul_le_sqrt`.

## Main results

* `CStarAlgebra.lipschitzWith_norm_sum_smul`: the Lipschitz constant.
* `CStarAlgebra.sum_sq_apply_le`: the bound `∑ i, g (a i) ^ 2 ≤ σ²` for functionals `g`.
* `ProbabilityTheory.variance_norm_sum_smul_le`: the variance.
* `ProbabilityTheory.measureReal_integral_add_le_norm_sum_smul_le`: the upper tail.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 13.8 and the remark after its proof.
-/

public section

open MeasureTheory
open scoped NNReal

variable {ι A : Type*} [Fintype ι] [CStarAlgebra A]

/-- For fixed elements `a i` of a unital C⋆-algebra, `‖∑ i, x i a i‖` is a Lipschitz function of the
vector `x` in the Euclidean space, with the constant `‖∑ i, a i⋆ a i‖ ^ (1/2)`. -/
theorem CStarAlgebra.lipschitzWith_norm_sum_smul (a : ι → A) :
    LipschitzWith (NNReal.sqrt ‖∑ i, star (a i) * a i‖₊)
      fun x : EuclideanSpace ℝ ι ↦ ‖∑ i, x i • a i‖ := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hsub : ∑ i, x i • a i - ∑ i, y i • a i = ∑ i, algebraMap ℝ A ((x - y) i) * a i := by
    simp only [← Finset.sum_sub_distrib, ← Algebra.smul_def, PiLp.sub_apply, sub_smul]
  have hscal : ‖∑ i, algebraMap ℝ A ((x - y) i) * star (algebraMap ℝ A ((x - y) i))‖ ≤
      ‖x - y‖ ^ 2 := by
    have hsum : ∑ i, algebraMap ℝ A ((x - y) i) * star (algebraMap ℝ A ((x - y) i)) =
        algebraMap ℝ A (‖x - y‖ ^ 2) := by
      simp only [← algebraMap_star_comm, star_trivial, EuclideanSpace.real_norm_sq_eq, map_sum,
        map_pow, ← sq]
    rw [hsum, norm_algebraMap, Real.norm_of_nonneg (by positivity)]
    rcases subsingleton_or_nontrivial A with hA | hA
    · simp [Subsingleton.elim (1 : A) 0]
    · rw [CStarRing.norm_one, mul_one]
  have h := Finset.norm_sum_mul_sq_le Finset.univ (fun i ↦ algebraMap ℝ A ((x - y) i)) a
  rw [Real.dist_eq, dist_eq_norm, Real.coe_sqrt, coe_nnNorm]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [hsub, ← Real.sqrt_sq (norm_nonneg (x - y)), ← Real.sqrt_mul (norm_nonneg _), mul_comm]
  exact Real.le_sqrt_of_sq_le (h.trans (by gcongr))

/-- For a linear functional `g` of norm at most `1` on a unital C⋆-algebra,
`∑ i, g (a i) ^ 2 ≤ ‖∑ i, a i⋆ a i‖`. -/
theorem CStarAlgebra.sum_sq_apply_le {g : StrongDual ℝ A} (hg : ‖g‖ ≤ 1) (a : ι → A) :
    ∑ i, g (a i) ^ 2 ≤ ‖∑ i, star (a i) * a i‖ := by
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ g (a i)
  have hx : ‖x‖ ^ 2 = ∑ i, g (a i) ^ 2 := EuclideanSpace.real_norm_sq_eq x
  have h1 : ‖∑ i, x i • a i‖ ≤ √‖∑ i, star (a i) * a i‖ * ‖x‖ := by
    simpa using (CStarAlgebra.lipschitzWith_norm_sum_smul a).dist_le_mul x 0
  have h2 : ‖x‖ ^ 2 ≤ ‖∑ i, x i • a i‖ := by
    calc ‖x‖ ^ 2 = g (∑ i, x i • a i) := by simp [hx, x, sq]
      _ ≤ ‖∑ i, x i • a i‖ :=
        (Real.le_norm_self _).trans (by simpa only [one_mul] using g.le_of_opNorm_le hg _)
  rw [← hx]
  rcases (norm_nonneg x).eq_or_lt with h0 | h0
  · rw [← h0]
    simp
  have h3 : ‖x‖ ≤ √‖∑ i, star (a i) * a i‖ :=
    le_of_mul_le_mul_right (by linarith only [h1, h2]) h0
  exact (pow_le_pow_left₀ h0.le h3 2).trans_eq (Real.sq_sqrt (norm_nonneg _))

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ξ : ι → Ω → ℝ}

/-- Independent standard Gaussian variables form a standard Gaussian vector. -/
private theorem hasLaw_toLp_stdGaussian (hind : iIndepFun ξ μ)
    (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) μ) :
    HasLaw (fun ω ↦ WithLp.toLp 2 fun i ↦ ξ i ω) (stdGaussian (EuclideanSpace ℝ ι)) μ :=
  (hind.hasLaw_pi hξ).toLp_stdGaussian

/-- **The variance of the norm of a Gaussian series.** For independent standard Gaussian variables
`ξ i` and fixed elements `a i` of a unital C⋆-algebra, `Var ‖∑ i, ξ i a i‖ ≤ ‖∑ i, a i⋆ a i‖`. -/
theorem variance_norm_sum_smul_le (hind : iIndepFun ξ μ)
    (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) μ) (a : ι → A) :
    Var[fun ω ↦ ‖∑ i, ξ i ω • a i‖; μ] ≤ ‖∑ i, star (a i) * a i‖ := by
  have hL := CStarAlgebra.lipschitzWith_norm_sum_smul a
  have hlaw := hasLaw_toLp_stdGaussian hind hξ
  have h := (TauCeti.Probability.poincareInequality_stdGaussian
    (EuclideanSpace ℝ ι)).variance_le_of_lipschitzWith zero_le_one hL
  rw [one_mul, Real.coe_sqrt, coe_nnNorm, Real.sq_sqrt (norm_nonneg _)] at h
  rwa [← hlaw.map_eq, variance_map hL.continuous.aemeasurable hlaw.aemeasurable] at h

/-- **The upper tail of the norm of a Gaussian series.** For independent standard Gaussian variables
`ξ i`, fixed elements `a i` of a unital C⋆-algebra and `t ≥ 0`, the norm `Z` of `∑ i, ξ i a i`
satisfies `ℙ(Z ≥ 𝔼 Z + t) ≤ exp (-t² / (2 ‖∑ i, a i⋆ a i‖))`. -/
theorem measureReal_integral_add_le_norm_sum_smul_le (hind : iIndepFun ξ μ)
    (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) μ) (a : ι → A) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | ∫ ω', ‖∑ i, ξ i ω' • a i‖ ∂μ + t ≤ ‖∑ i, ξ i ω • a i‖} ≤
      Real.exp (-t ^ 2 / (2 * ‖∑ i, star (a i) * a i‖)) := by
  have hL := CStarAlgebra.lipschitzWith_norm_sum_smul a
  have hlaw := hasLaw_toLp_stdGaussian hind hξ
  have h := TauCeti.Probability.measureReal_sub_integral_ge_le_of_lipschitzWith_stdGaussian _ hL ht
  rw [Real.coe_sqrt, coe_nnNorm, Real.sq_sqrt (norm_nonneg _)] at h
  refine Eq.trans_le ?_ h
  have hint := hlaw.integral_comp (f := fun x : EuclideanSpace ℝ ι ↦ ‖∑ i, x i • a i‖)
    hL.continuous.aestronglyMeasurable
  simp only [Function.comp_def] at hint
  simp only [hint, ← le_sub_iff_add_le']
  exact hlaw.measureReal_eq (measurableSet_le measurable_const
    (hL.continuous.measurable.sub_const _))

end ProbabilityTheory
