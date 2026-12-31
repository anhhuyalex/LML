/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.QuadraticFormMoments
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.TraceNormalApproximation
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.Permutation
import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Data.Matrix.PEquiv
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

/-!
# Normal approximation of Gaussian quadratic forms

Let `g` be a vector of independent standard Gaussian variables, `C` a matrix, and `S = C + Cᵀ`. The
quadratic form `gᵀ C g` has gradient `S g` and constant Hessian `S`, mean `tr C` and variance
`‖S‖_F² / 2`. The second-order Poincaré inequality shows that its standardized law is at Wasserstein
distance at most `4 ‖S‖ / ‖S‖_F` from `N(0, 1)`: the quadratic form is close to Gaussian when no
eigenvalue of `S` dominates the others.

## Main results

* `ContinuousLinearMap.hasFDerivAt_inner_self_apply`: the derivative of `x ↦ ⟪x, T x⟫`.
* `ProbabilityTheory.wassersteinEDist_map_standardize_inner_self_apply_le`: the normal
  approximation of `⟪Z, T Z⟫`, for a standard Gaussian vector `Z` of any Euclidean space.
* `ProbabilityTheory.wassersteinEDist_map_quadForm_pi_gaussianReal_le`: the normal approximation
  of `gᵀ C g`.
* `ProbabilityTheory.wassersteinEDist_map_sum_mul_comp_perm_pi_gaussianReal_le`: the case of
  `n^{-1/2} ∑ gᵢ g_{σ i}` for a permutation `σ`, for example a cyclic shift.

## References

* S. Chatterjee, *Fluctuations of eigenvalues and second order Poincaré inequalities*, Probability
  Theory and Related Fields 143 (2009), 1–40.
* R. van Handel, *Probability in High Dimension*, Theorem 9.20 and Problem 9.11.
-/

public section

open MeasureTheory ProbabilityTheory Matrix TauCeti
open scoped ENNReal NNReal RealInnerProductSpace

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The derivative of the quadratic form `x ↦ ⟪x, T x⟫` is `h ↦ ⟪(T + T†) x, h⟫`. -/
theorem hasFDerivAt_inner_self_apply (T : E →L[ℝ] E) (x : E) :
    HasFDerivAt (fun x => ⟪x, T x⟫) (innerSL ℝ ((T + adjoint T) x)) x := by
  refine ((hasFDerivAt_id x).inner ℝ T.hasFDerivAt).congr_fderiv ?_
  ext h
  simp [adjoint_inner_left, real_inner_comm, add_comm]

/-- The norm of the derivative of the quadratic form `x ↦ ⟪x, T x⟫`. -/
theorem norm_fderiv_inner_self_apply (T : E →L[ℝ] E) (x : E) :
    ‖fderiv ℝ (fun x => ⟪x, T x⟫) x‖ = ‖(T + adjoint T) x‖ := by
  rw [(hasFDerivAt_inner_self_apply T x).fderiv, innerSL_apply_norm]

/-- The second derivative of the quadratic form `x ↦ ⟪x, T x⟫` has norm at most `‖T + T†‖`. -/
theorem norm_iteratedFDeriv_two_inner_self_apply_le (T : E →L[ℝ] E) (x : E) :
    ‖iteratedFDeriv ℝ 2 (fun x => ⟪x, T x⟫) x‖ ≤ ‖T + adjoint T‖ := by
  have h : fderiv ℝ (fun x => ⟪x, T x⟫) = (innerSL ℝ).comp (T + adjoint T) := by
    ext1 x
    exact (hasFDerivAt_inner_self_apply T x).fderiv
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m => ?_
  have hm : iteratedFDeriv ℝ 2 (fun x => ⟪x, T x⟫) x m = ⟪(T + adjoint T) (m 0), m 1⟫ := by
    rw [iteratedFDeriv_two_apply, h, ContinuousLinearMap.fderiv]
    rfl
  rw [hm, Fin.prod_univ_two, ← mul_assoc]
  exact (norm_inner_le_norm ((T + adjoint T) (m 0)) (m 1)).trans
    (mul_le_mul_of_nonneg_right (le_opNorm _ _) (norm_nonneg _))

end ContinuousLinearMap

namespace ProbabilityTheory

/-- If `‖g‖ ^ 4` has mean at most `B ^ 4`, the fourth moment norm of `g` is at most `B`. -/
private lemma integral_norm_pow_four_rpow_le {Ω G : Type*} {_ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup G] {g : Ω → G} {B : ℝ} (hB : 0 ≤ B) (h : ∫ x, ‖g x‖ ^ 4 ∂P ≤ B ^ 4) :
    (∫ x, ‖g x‖ ^ 4 ∂P) ^ (1 / 4 : ℝ) ≤ B := by
  refine (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) h (by norm_num)).trans_eq ?_
  rw [one_div]
  exact Real.pow_rpow_inv_natCast hB four_ne_zero

/-- **Normal approximation of a quadratic form of a Gaussian vector.** Let `Z` be a standard
Gaussian vector and `S = T + T†`. If the variance `V` of `⟪Z, T Z⟫` is not zero, its standardized
law is at Wasserstein distance at most `4 / √(2π) V⁻¹ ‖S‖ (E ‖S Z‖²)^{1/2}` from `N(0, 1)`. -/
theorem wassersteinEDist_map_standardize_inner_self_apply_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {T : E →L[ℝ] E} (hv : Var[fun z => ⟪z, T z⟫; stdGaussian E] ≠ 0) :
    wassersteinEDist 1 ((stdGaussian E).map fun z => (√Var[fun z => ⟪z, T z⟫; stdGaussian E])⁻¹ *
        (⟪z, T z⟫ - ∫ y, ⟪y, T y⟫ ∂stdGaussian E)) (gaussianReal 0 1) ≤
      ENNReal.ofReal (4 / √(2 * Real.pi) * (Var[fun z => ⟪z, T z⟫; stdGaussian E])⁻¹ *
        ‖T + ContinuousLinearMap.adjoint T‖ *
          √(∫ z, ‖(T + ContinuousLinearMap.adjoint T) z‖ ^ 2 ∂stdGaussian E)) := by
  set S := T + ContinuousLinearMap.adjoint T
  set V := Var[fun z => ⟪z, T z⟫; stdGaussian E]
  set M := ∫ z, ‖S z‖ ^ 2 ∂stdGaussian E
  have hV : 0 ≤ V := variance_nonneg _ _
  have hM : 0 ≤ M := integral_nonneg fun _ => sq_nonneg _
  have h2 (z : E) := T.norm_iteratedFDeriv_two_inner_self_apply_le z
  have hf : ContDiff ℝ 2 fun z => ⟪z, T z⟫ := contDiff_id.inner ℝ T.contDiff
  have h := hf.wassersteinEDist_map_standardize_stdGaussian_le
    ⟨‖S‖, 0, fun z => by simpa only [pow_zero, mul_one] using h2 z⟩ hv
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hB2 := integral_norm_pow_four_rpow_le (P := stdGaussian E)
    (g := iteratedFDeriv ℝ 2 fun z => ⟪z, T z⟫) (norm_nonneg S)
    ((integral_mono_of_nonneg (.of_forall fun _ => by positivity) (integrable_const _)
      (.of_forall fun z => pow_le_pow_left₀ (norm_nonneg _) (h2 z) 4)).trans_eq (by simp [S]))
  have hB1 : (∫ z, ‖fderiv ℝ (fun z => ⟪z, T z⟫) z‖ ^ 4 ∂stdGaussian E) ^ (1 / 4 : ℝ) ≤
      4 / 3 * √M := by
    refine integral_norm_pow_four_rpow_le (by positivity) ?_
    simp only [T.norm_fderiv_inner_self_apply]
    refine (integral_norm_pow_four_apply_stdGaussian_le S).trans ?_
    rw [mul_pow, show √M ^ 4 = (√M ^ 2) ^ 2 by ring, Real.sq_sqrt hM]
    gcongr
    norm_num
  calc _ ≤ 3 / √(2 * Real.pi) * V⁻¹ * ‖S‖ * (4 / 3 * √M) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hB2 (by positivity)) hB1 (by positivity)
          (by positivity)
    _ = _ := by ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Normal approximation of Gaussian quadratic forms.** Let `g` have independent standard Gaussian
coordinates, let `C` be a matrix and `S = C + Cᵀ ≠ 0`. The variable
`(gᵀ C g - tr C) √2 / ‖S‖_F` has mean `0` and variance `1`, and its law is at Wasserstein distance
at most `4 ‖S‖ / ‖S‖_F` from `N(0, 1)`. -/
theorem wassersteinEDist_map_quadForm_pi_gaussianReal_le {C : Matrix ι ι ℝ} (hC : C + Cᵀ ≠ 0) :
    wassersteinEDist 1 ((Measure.pi fun _ => gaussianReal 0 1).map fun x : ι → ℝ =>
        √2 / (open scoped Norms.Frobenius in ‖C + Cᵀ‖) * (x ⬝ᵥ C *ᵥ x - C.trace))
        (gaussianReal 0 1) ≤
      ENNReal.ofReal (4 * (open scoped Norms.L2Operator in ‖C + Cᵀ‖) /
        (open scoped Norms.Frobenius in ‖C + Cᵀ‖)) := by
  set F : ℝ := open scoped Norms.Frobenius in ‖C + Cᵀ‖ with hF
  have hF0 : 0 < F := by
    open scoped Norms.Frobenius in exact norm_pos_iff.2 hC
  let T := toEuclideanCLM (𝕜 := ℝ) C
  let f : EuclideanSpace ℝ ι → ℝ := fun z => ⟪z, T z⟫
  let q : (ι → ℝ) → ℝ := fun x => x ⬝ᵥ C *ᵥ x
  have hq : Continuous q := by fun_prop
  have hf (z : EuclideanSpace ℝ ι) : f z = q z.ofLp := by
    simp [f, q, T, inner_toEuclideanCLM]
  have hT : T + ContinuousLinearMap.adjoint T = toEuclideanCLM (𝕜 := ℝ) (C + Cᵀ) := by
    rw [map_add, ← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose, map_star]
    rfl
  have hP := TauCeti.Probability.measurePreserving_ofLp_stdGaussian (ι := ι)
  have hint : ∫ z, f z ∂stdGaussian (EuclideanSpace ℝ ι) = C.trace := by
    rw [← integral_quadForm_pi_gaussianReal, ← hP.map_eq,
      integral_map hP.aemeasurable hq.aestronglyMeasurable]
    simp only [hf, q]
  have hV : Var[f; stdGaussian (EuclideanSpace ℝ ι)] = F ^ 2 / 2 := by
    rw [hF, ← variance_quadForm_pi_gaussianReal, ← hP.map_eq, variance_map hq.aemeasurable
      hP.aemeasurable]
    exact congrArg (Var[·; _]) (funext hf)
  have hop : ‖T + ContinuousLinearMap.adjoint T‖ = open scoped Norms.L2Operator in ‖C + Cᵀ‖ :=
    congrArg _ hT
  have hM : √(∫ z, ‖(T + ContinuousLinearMap.adjoint T) z‖ ^ 2
      ∂stdGaussian (EuclideanSpace ℝ ι)) = F := by
    rw [hT, integral_norm_sq_toEuclideanCLM_stdGaussian, Real.sqrt_sq hF0.le]
  have hc : (√(F ^ 2 / 2))⁻¹ = √2 / F := by
    rw [Real.sqrt_div (sq_nonneg F), Real.sqrt_sq hF0.le, inv_div]
  have h := wassersteinEDist_map_standardize_inner_self_apply_le (T := T)
    (by rw [hV]; positivity)
  simp only [hop, hM] at h
  rw [hV, hint, hc] at h
  have hmap : (stdGaussian (EuclideanSpace ℝ ι)).map (fun z => √2 / F * (f z - C.trace)) =
      (Measure.pi fun _ => gaussianReal 0 1).map fun x : ι → ℝ => √2 / F * (q x - C.trace) := by
    rw [← hP.map_eq, Measure.map_map (by fun_prop) hP.measurable]
    exact congrArg (Measure.map · _) (funext fun z => by simp only [Function.comp_apply, hf])
  rw [hmap] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hpi : 2 ≤ √(2 * Real.pi) :=
    Real.le_sqrt_of_sq_le (by linarith only [Real.pi_gt_three])
  open scoped Norms.L2Operator in
  calc 4 / √(2 * Real.pi) * (F ^ 2 / 2)⁻¹ * ‖C + Cᵀ‖ * F
      ≤ 4 / 2 * (F ^ 2 / 2)⁻¹ * ‖C + Cᵀ‖ * F := by gcongr
    _ = 4 * ‖C + Cᵀ‖ / F := by field_simp

/-- **Normal approximation of a sum of dependent products.** Let `σ` be a permutation of `n` points
without cycles of length `1` or `2`, and let `g` have independent standard Gaussian coordinates. The
law of `n^{-1/2} ∑ gᵢ g_{σ i}` is at Wasserstein distance at most `4 √2 / √n` from `N(0, 1)`. For
the cyclic shift this is a sum of products of neighbours. -/
theorem wassersteinEDist_map_sum_mul_comp_perm_pi_gaussianReal_le {ι : Type*} [Fintype ι]
    [Nonempty ι] {σ : Equiv.Perm ι} (hσ : ∀ i, σ (σ i) ≠ i) :
    wassersteinEDist 1 ((Measure.pi fun _ => gaussianReal 0 1).map fun x : ι → ℝ =>
        (√(Fintype.card ι))⁻¹ * ∑ i, x i * x (σ i)) (gaussianReal 0 1) ≤
      ENNReal.ofReal (4 * √2 / √(Fintype.card ι)) := by
  classical
  have hσ1 (i : ι) : σ i ≠ i := fun h => hσ i (by rw [h, h])
  set C : Matrix ι ι ℝ := Equiv.Perm.permMatrix ℝ σ
  have hCa (i j : ι) : C i j = if σ i = j then 1 else 0 := by
    simp [C, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]
  have hq (x : ι → ℝ) : x ⬝ᵥ C *ᵥ x = ∑ i, x i * x (σ i) := by
    simp [dotProduct, mulVec, hCa]
  have htr : C.trace = 0 := by simp [trace, hCa, hσ1]
  have hF : (open scoped Norms.Frobenius in ‖C + Cᵀ‖) = √2 * √(Fintype.card ι) := by
    have he (i j : ι) : ‖(C + Cᵀ) i j‖ ^ (2 : ℝ) = C i j + C j i := by
      rw [show (C + Cᵀ) i j = C i j + C j i from rfl, hCa, hCa]
      split_ifs with h1 h2
      · exact absurd (h1 ▸ h2) (hσ i)
      all_goals norm_num
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul zero_le_two]
    simp only [he, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => C j i)]
    simp [hCa, two_mul]
  have hop : (open scoped Norms.L2Operator in ‖C + Cᵀ‖) ≤ 2 := by
    open scoped Norms.L2Operator in
    refine (norm_add_le _ _).trans ?_
    rw [transpose_permMatrix, ← one_add_one_eq_two]
    exact add_le_add (permMatrix_l2_opNorm_le _) (permMatrix_l2_opNorm_le _)
  have hn : 0 < √(Fintype.card ι : ℝ) := by positivity
  have h2 : 0 < √(2 : ℝ) := by positivity
  have hC : C + Cᵀ ≠ 0 := fun h0 => (mul_pos h2 hn).ne' <| by
    open scoped Norms.Frobenius in rw [← hF, h0, norm_zero]
  have h := wassersteinEDist_map_quadForm_pi_gaussianReal_le hC
  rw [hF, htr] at h
  simp only [hq, sub_zero, div_mul_cancel_left₀ h2.ne'] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_le_div_iff₀ (mul_pos h2 hn) hn]
  calc _ ≤ 4 * 2 * √(Fintype.card ι : ℝ) := by gcongr
    _ = 4 * (√2 * √2) * √(Fintype.card ι : ℝ) := by rw [Real.mul_self_sqrt zero_le_two]
    _ = _ := by ring

end ProbabilityTheory
