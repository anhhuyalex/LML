/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpNormInterpolation
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianCentralMoments
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.QuadraticFormMoments
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.QuadraticFormSubgamma
import LeanMachineLearning.ForMathlib.Probability.Moments.SubExponentialLpNorm
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# The moments of a Gaussian chaos of order two

Let `x` have independent standard normal coordinates and let `A` be a symmetric real matrix. The
`L^q` norm of `xᵀ A x - tr A` has the order `√q ‖A‖_HS + q ‖A‖` for all `q ≥ 2`, with the
Hilbert–Schmidt norm and the operator norm of `A`.

The upper bound holds because both tails are sub-gamma. The lower bound uses decoupling. If `x` and
`y` are independent, then so are `(x + y) / √2` and `(y - x) / √2`, and the difference of the
quadratic form at these two points is `-2 ⟪A x, y⟫` or `2 ⟪A x, y⟫`, according to the order. Given
`x`, the variable `⟪A x, y⟫` is normal with the standard deviation `‖A x‖`, so its `L^q` norm is
`‖g‖_q ‖A x‖_q` for a standard normal `g`. This step works in any Euclidean space.

## Main results

* `ProbabilityTheory.eLpNorm_inner_stdGaussian`,
  `ProbabilityTheory.eLpNorm_inner_apply_prod_stdGaussian`: the norms of a linear form and of a
  decoupled bilinear form.
* `ProbabilityTheory.eLpNorm_mul_eLpNorm_le_eLpNorm_inner_sub`: the decoupling inequality.
* `ProbabilityTheory.eLpNorm_dotProduct_mulVec_sub_trace_pi_gaussianReal_le`,
  `ProbabilityTheory.le_eLpNorm_dotProduct_mulVec_sub_pi_gaussianReal`: the two bounds.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 2.25, which refers to R. Latała (1999) for the lower bound.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal NNReal RealInnerProductSpace Matrix.Norms.L2Operator

namespace ProbabilityTheory

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- The norm of a linear form of a standard Gaussian vector: `‖⟪a, x⟫‖_p = ‖a‖ ‖g‖_p`. -/
theorem eLpNorm_inner_stdGaussian (a : E) (p : ℝ≥0∞) :
    eLpNorm (fun x ↦ ⟪a, x⟫) p (stdGaussian E) =
      ‖a‖ₑ * eLpNorm (fun x : ℝ ↦ x) p (gaussianReal 0 1) := by
  have h1 := eLpNorm_map_measure (p := p) (μ := stdGaussian E) (f := fun x ↦ ⟪a, x⟫)
    (g := fun y : ℝ ↦ y) (by fun_prop) (by fun_prop)
  have h2 := eLpNorm_map_measure (p := p) (μ := gaussianReal 0 1) (f := fun x ↦ ‖a‖ * x)
    (g := fun y : ℝ ↦ y) (by fun_prop) (by fun_prop)
  rw [map_inner_stdGaussian_eq_map_mul, h2] at h1
  refine h1.symm.trans ?_
  have h3 := eLpNorm_const_smul ‖a‖ (fun x : ℝ ↦ x) p (gaussianReal 0 1)
  rw [eNorm_norm] at h3
  exact h3

/-- The norm of a bilinear form of two independent standard Gaussian vectors:
`‖⟪B x, y⟫‖_p = ‖g‖_p ‖B x‖_p`. -/
theorem eLpNorm_inner_apply_prod_stdGaussian (B : E →L[ℝ] F) (p : ℝ≥0∞) :
    eLpNorm (fun z : E × F ↦ ⟪B z.1, z.2⟫) p ((stdGaussian E).prod (stdGaussian F)) =
      eLpNorm (fun x : ℝ ↦ x) p (gaussianReal 0 1) * eLpNorm B p (stdGaussian E) := by
  rw [TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm (by fun_prop)]
  simp only [eLpNorm_inner_stdGaussian]
  have hB : AEStronglyMeasurable (fun x ↦ ‖B x‖ₑ) (stdGaussian E) := by fun_prop
  simp only [mul_comm _ (eLpNorm (fun x : ℝ ↦ x) p (gaussianReal 0 1))]
  rw [eLpNorm_const_mul_ennreal hB, eLpNorm_eNorm _ (by fun_prop)]

/-- **Decoupling of a Gaussian chaos of order two:** for a symmetric operator `A`, a constant `c`
and `p ≥ 1`, `‖⟪A x, x⟫ - c‖_p ≥ ‖g‖_p ‖A x‖_p`, where `g` is a standard normal variable. -/
theorem eLpNorm_mul_eLpNorm_le_eLpNorm_inner_sub (A : E →L[ℝ] E)
    (hA : (A : E →ₗ[ℝ] E).IsSymmetric) (c : ℝ)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) :
    eLpNorm (fun x : ℝ ↦ x) p (gaussianReal 0 1) * eLpNorm A p (stdGaussian E) ≤
      eLpNorm (fun x ↦ ⟪A x, x⟫ - c) p (stdGaussian E) := by
  set f : E → ℝ := fun x ↦ ⟪A x, x⟫ - c with hf
  have hfm : AEStronglyMeasurable f (stdGaussian E) := by fun_prop
  have hs : √2⁻¹ * √2⁻¹ = (2⁻¹ : ℝ) := Real.mul_self_sqrt (by norm_num)
  have hR := IsGaussian.measurePreserving_rotation (μ := stdGaussian E) (ρ := √2⁻¹) (σ := √2⁻¹)
    (by simp) (by rw [sq, hs]; norm_num)
  have h1 : eLpNorm (fun z : E × E ↦ f z.1 - f z.2) p ((stdGaussian E).prod (stdGaussian E)) ≤
      2 * eLpNorm f p (stdGaussian E) := by
    refine (eLpNorm_sub_le hp1).trans_eq ?_
    rw [two_mul]
    congr 1
    · exact eLpNorm_comp_measurePreserving hfm measurePreserving_fst
    · exact eLpNorm_comp_measurePreserving hfm measurePreserving_snd
  have h2 := eLpNorm_comp_measurePreserving (p := p) (g := fun z : E × E ↦ f z.1 - f z.2)
    (by fun_prop) hR
  have h3 : (fun z : E × E ↦ f z.1 - f z.2) ∘
      (fun p : E × E ↦ (√2⁻¹ • p.1 + √2⁻¹ • p.2, -√2⁻¹ • p.1 + √2⁻¹ • p.2)) =
      fun z ↦ (2 : ℝ) • ⟪A z.1, z.2⟫ := by
    funext z
    have hsym : ⟪A z.2, z.1⟫ = ⟪A z.1, z.2⟫ := by
      rw [real_inner_comm]
      exact (hA z.1 z.2).symm
    simp only [hf, Function.comp_apply, map_add, map_smul, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, hsym, smul_eq_mul, RCLike.conj_to_real]
    linear_combination (4 * ⟪A z.1, z.2⟫) * hs
  have h5 := eLpNorm_const_smul (2 : ℝ) (fun z : E × E ↦ ⟪A z.1, z.2⟫) p
    ((stdGaussian E).prod (stdGaussian E))
  rw [eLpNorm_inner_apply_prod_stdGaussian A p] at h5
  rw [h3] at h2
  replace h2 := h5.symm.trans h2
  rw [← h2] at h1
  have h4 : ‖(2 : ℝ)‖ₑ = 2 := by rw [Real.eNorm_of_nonneg zero_le_two, ENNReal.ofReal_ofNat]
  rw [h4] at h1
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h1

omit [MeasurableSpace F] [BorelSpace F] in
/-- The norm of a linear image of a standard Gaussian vector is at least the operator norm times the
norm of a standard normal variable. -/
theorem eNorm_mul_eLpNorm_le_eLpNorm_stdGaussian (A : E →L[ℝ] F) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    ‖A‖ₑ * eLpNorm (fun x : ℝ ↦ x) p (gaussianReal 0 1) ≤ eLpNorm A p (stdGaussian E) := by
  have hg : MemLp (fun x : ℝ ↦ x) p (gaussianReal 0 1) := memLp_id_gaussianReal' _ hp
  have hA : MemLp A p (stdGaussian E) := A.comp_memLp' (IsGaussian.memLp_id _ p hp)
  set g := (eLpNorm (fun x : ℝ ↦ x) p (gaussianReal 0 1)).toReal
  have h : ‖g • ContinuousLinearMap.adjoint A‖ ≤ (eLpNorm A p (stdGaussian E)).toReal := by
    refine ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun y ↦ ?_
    have h1 : eLpNorm (fun x ↦ ⟪y, A x⟫) p (stdGaussian E) ≤
        ENNReal.ofReal ‖y‖ * eLpNorm A p (stdGaussian E) :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul (by fun_prop)
        (Filter.Eventually.of_forall fun x ↦ norm_inner_le_norm y (A x)) p
    simp only [← ContinuousLinearMap.adjoint_inner_left, eLpNorm_inner_stdGaussian] at h1
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA.eLpNorm_ne_top) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg y),
      toReal_eNorm] at h2
    rw [smul_apply, norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    linarith
  rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg, LinearIsometryEquiv.norm_map,
    mul_comm] at h
  rw [← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top eNorm_ne_top hg.eLpNorm_ne_top)
    hA.eLpNorm_ne_top, ENNReal.toReal_mul, toReal_eNorm]
  exact h

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The moments of a Gaussian chaos of order two, upper bound** (Boucheron, Lugosi and Massart,
Exercise 2.25): `‖xᵀ A x - tr A‖_q ≤ 2 √q ‖A‖_HS + 4 q ‖A‖` for every real matrix `A` and all real
`q ≥ 2`. -/
theorem eLpNorm_dotProduct_mulVec_sub_trace_pi_gaussianReal_le (A : Matrix ι ι ℝ) {q : ℝ}
    (hq : 2 ≤ q) :
    eLpNorm (fun x : ι → ℝ ↦ x ⬝ᵥ (A *ᵥ x) - A.trace) (ENNReal.ofReal q)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) ≤
      ENNReal.ofReal (2 * √q * √(∑ i, ∑ j, A i j ^ 2) + 4 * q * ‖A‖) := by
  have h := TauCeti.Probability.hasSubgammaMGF_dotProduct_mulVec_sub_trace_pi_gaussianReal A
  have h' := TauCeti.Probability.hasSubgammaMGF_dotProduct_mulVec_sub_trace_pi_gaussianReal (-A)
  simp only [neg_mulVec, dotProduct_neg, trace_neg, Matrix.neg_apply, nnNorm_neg,
    ← neg_sub'] at h'
  refine (h.eLpNorm_le h' hq).trans_eq ?_
  have h2 : 2 * q * (2 * ∑ i, ∑ j, A i j ^ 2) = 2 ^ 2 * (q * ∑ i, ∑ j, A i j ^ 2) := by ring
  congr 1
  push_cast
  simp only [Real.norm_eq_abs, sq_abs]
  rw [h2, Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two, Real.sqrt_mul (by linarith)]
  ring

/-- For `p ≥ 2` the `Lᵖ` norm of `A g` is at least the Hilbert–Schmidt norm of `A`. -/
private theorem ofReal_sqrt_sum_sq_le_eLpNorm (A : Matrix ι ι ℝ) {p : ℝ≥0∞} (hp : 2 ≤ p) :
    ENNReal.ofReal √(∑ i, ∑ j, A i j ^ 2) ≤
      eLpNorm (toEuclideanCLM (𝕜 := ℝ) A) p (stdGaussian (EuclideanSpace ℝ ι)) := by
  have hL : MemLp (toEuclideanCLM (𝕜 := ℝ) A) 2 (stdGaussian (EuclideanSpace ℝ ι)) :=
    (toEuclideanCLM (𝕜 := ℝ) A).comp_memLp' (IsGaussian.memLp_id _ 2 ENNReal.ofNat_ne_top)
  refine le_trans ?_ (eLpNorm_le_eLpNorm_of_exponent_le hp)
  rw [ENNReal.ofReal_le_iff_le_toReal hL.eLpNorm_ne_top, toReal_eLpNorm]
  refine Real.sqrt_le_iff.2 ⟨lpNorm_nonneg, ?_⟩
  rw [sq_lpNorm_two_eq_integral_norm_sq (by fun_prop),
    integral_norm_sq_toEuclideanCLM_stdGaussian, frobenius_norm_def]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp

/-- **The moments of a Gaussian chaos of order two, lower bound** (Latała; Boucheron, Lugosi and
Massart, Exercise 2.25): `‖xᵀ A x - c‖_q ≥ (√q ‖A‖_HS + q ‖A‖) / 16` for every symmetric matrix `A`,
every constant `c` and all real `q ≥ 2`. -/
theorem le_eLpNorm_dotProduct_mulVec_sub_pi_gaussianReal {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (c : ℝ)
    {q : ℝ} (hq : 2 ≤ q) :
    ENNReal.ofReal ((√q * √(∑ i, ∑ j, A i j ^ 2) + q * ‖A‖) / 16) ≤
      eLpNorm (fun x : ι → ℝ ↦ x ⬝ᵥ (A *ᵥ x) - c) (ENNReal.ofReal q)
        (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  set p := ENNReal.ofReal q
  have hp2 : 2 ≤ p := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hq
  set T := toEuclideanCLM (𝕜 := ℝ) A
  set g := eLpNorm (fun x : ℝ ↦ x) p (gaussianReal 0 1)
  have hg : ENNReal.ofReal √(q / 8) ≤ g := by
    have hL : MemLp (fun x : ℝ ↦ x) p (gaussianReal 0 1) :=
      memLp_id_gaussianReal' _ ENNReal.ofReal_ne_top
    rw [ENNReal.ofReal_le_iff_le_toReal hL.eLpNorm_ne_top, toReal_eLpNorm]
    exact sqrt_div_eight_le_lpNorm_gaussianReal hq
  have hT : (T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).IsSymmetric :=
    isSymmetric_toEuclideanLin_iff.2 hA
  have h := eLpNorm_mul_eLpNorm_le_eLpNorm_inner_sub T hT c (one_le_two.trans hp2)
  have hP := TauCeti.Probability.measurePreserving_ofLp_stdGaussian (ι := ι)
  have hZ : eLpNorm (fun x ↦ ⟪T x, x⟫ - c) p (stdGaussian (EuclideanSpace ℝ ι)) =
      eLpNorm (fun x : ι → ℝ ↦ x ⬝ᵥ (A *ᵥ x) - c) p (Measure.pi fun _ ↦ gaussianReal 0 1) := by
    rw [← eLpNorm_comp_measurePreserving (by fun_prop) hP]
    congr 1
  rw [hZ] at h
  have hN : ENNReal.ofReal ‖A‖ ≤ ‖T‖ₑ := (ofReal_norm _).le
  have h1 := eNorm_mul_eLpNorm_le_eLpNorm_stdGaussian T (p := p) ENNReal.ofReal_ne_top
  have hH := ofReal_sqrt_sum_sq_le_eLpNorm A hp2
  set a := √(q / 8) with ha
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have h2 : ENNReal.ofReal (a * √(∑ i, ∑ j, A i j ^ 2)) ≤
      eLpNorm (fun x : ι → ℝ ↦ x ⬝ᵥ (A *ᵥ x) - c) p (Measure.pi fun _ ↦ gaussianReal 0 1) := by
    rw [ENNReal.ofReal_mul ha0]
    exact (mul_le_mul' hg hH).trans h
  have h3 : ENNReal.ofReal (a * (‖A‖ * a)) ≤
      eLpNorm (fun x : ι → ℝ ↦ x ⬝ᵥ (A *ᵥ x) - c) p (Measure.pi fun _ ↦ gaussianReal 0 1) := by
    rw [ENNReal.ofReal_mul ha0, ENNReal.ofReal_mul (norm_nonneg A)]
    exact (mul_le_mul' hg ((mul_le_mul' hN hg).trans h1)).trans h
  refine le_trans ?_ (max_le h2 h3)
  rw [← ENNReal.ofReal_max]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : √q / 8 ≤ a := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, Real.sq_sqrt (by linarith)]
    linarith
  have h5 : a * a = q / 8 := Real.mul_self_sqrt (by linarith)
  have h6 := mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg (∑ i, ∑ j, A i j ^ 2))
  have h7 : a * (‖A‖ * a) = q / 8 * ‖A‖ := by rw [← h5]; ring
  rw [h7]
  linarith [le_max_left (a * √(∑ i, ∑ j, A i j ^ 2)) (q / 8 * ‖A‖),
    le_max_right (a * √(∑ i, ∑ j, A i j ^ 2)) (q / 8 * ‖A‖)]

end ProbabilityTheory
