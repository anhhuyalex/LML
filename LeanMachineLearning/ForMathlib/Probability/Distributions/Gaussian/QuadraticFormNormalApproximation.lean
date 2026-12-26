/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.TraceNormalApproximation
public import Mathlib.Analysis.CStarAlgebra.Matrix
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.QuadraticFormVariance
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.Permutation
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Normal approximation of Gaussian quadratic forms

Let `g` be a vector of independent standard Gaussian variables, `C` a matrix, and `S = C + Cᵀ`. The
quadratic form `gᵀ C g` has gradient `S g` and constant Hessian `S`, mean `tr C` and variance
`‖S‖_F² / 2`. The second-order Poincaré inequality shows that its standardized law is at Wasserstein
distance at most `4 ‖S‖ / ‖S‖_F` from `N(0, 1)`: the quadratic form is close to Gaussian when no
eigenvalue of `S` dominates the others.

## Main results

* `ContinuousLinearMap.hasFDerivAt_inner_self_apply`: the derivative of `x ↦ ⟪x, T x⟫`.
* `MeasureTheory.integral_sq_sum_sq_le`: a comparison of the fourth and second moments of real
  variables passes to the Euclidean norm of a vector of such variables, without independence.
* `ProbabilityTheory.integral_norm_pow_four_apply_stdGaussian_le`: `E ‖A Z‖⁴ ≤ 3 (E ‖A Z‖²)²`.
* `ProbabilityTheory.wassersteinEDist_map_standardize_inner_self_apply_le`: the normal
  approximation of `⟪Z, T Z⟫`, for a standard Gaussian vector `Z` of any Euclidean space.
* `ProbabilityTheory.variance_quadForm_pi_gaussianReal`: `Var (gᵀ C g) = ‖C + Cᵀ‖_F² / 2`.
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

/-- **Fourth moments of Euclidean norms.** If `E Yᵢ⁴ ≤ c (E Yᵢ²)²` for every `i`, then
`E (∑ Yᵢ²)² ≤ c (∑ E Yᵢ²)²`. The variables `Yᵢ` need not be independent. -/
theorem MeasureTheory.integral_sq_sum_sq_le {Ω ι : Type*} {_ : MeasurableSpace Ω} {P : Measure Ω}
    {s : Finset ι} {Y : ι → Ω → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hY : ∀ i ∈ s, MemLp (fun ω => Y i ω ^ 2) 2 P)
    (h : ∀ i ∈ s, ∫ ω, Y i ω ^ 4 ∂P ≤ c * (∫ ω, Y i ω ^ 2 ∂P) ^ 2) :
    ∫ ω, (∑ i ∈ s, Y i ω ^ 2) ^ 2 ∂P ≤ c * (∑ i ∈ s, ∫ ω, Y i ω ^ 2 ∂P) ^ 2 := by
  have h0 (i : ι) : 0 ≤ ∫ ω, Y i ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have h4 (i : ι) (hi : i ∈ s) : ∫ ω, (Y i ω ^ 2) ^ 2 ∂P ≤ (√c * ∫ ω, Y i ω ^ 2 ∂P) ^ 2 := by
    simpa only [mul_pow, Real.sq_sqrt hc, ← pow_mul] using h i hi
  have hint (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      Integrable (fun ω => Y i ω ^ 2 * Y j ω ^ 2) P := (hY i hi).integrable_mul (hY j hj)
  simp only [sq (∑ i ∈ s, _), Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun i hi => integrable_finsetSum _ (hint i hi)]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [integral_finsetSum _ (hint i hi)]
  refine Finset.sum_le_sum fun j hj => ?_
  refine (le_abs_self _).trans ((abs_integral_mul_le_of_integral_sq_le (hY i hi) (hY j hj)
    (by have := h0 i; positivity) (by have := h0 j; positivity) (h4 i hi) (h4 j hj)).trans_eq ?_)
  rw [mul_mul_mul_comm, Real.mul_self_sqrt hc]

namespace ProbabilityTheory

/-- **The fourth moment of the norm of a Gaussian vector** is at most three times the square of its
second moment. -/
theorem integral_norm_pow_four_apply_stdGaussian_le {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (A : E →L[ℝ] F) :
    ∫ z, ‖A z‖ ^ 4 ∂stdGaussian E ≤ 3 * (∫ z, ‖A z‖ ^ 2 ∂stdGaussian E) ^ 2 := by
  let b := stdOrthonormalBasis ℝ F
  have hA (z : E) : ‖A z‖ ^ 2 = ∑ i, ⟪ContinuousLinearMap.adjoint A (b i), z⟫ ^ 2 := by
    simp only [ContinuousLinearMap.adjoint_inner_left, b.sum_sq_inner_right]
  have hm (a : E) : ∫ z, ⟪a, z⟫ ^ 4 ∂stdGaussian E = 3 * (∫ z, ⟪a, z⟫ ^ 2 ∂stdGaussian E) ^ 2 := by
    rw [integral_inner_pow_stdGaussian, integral_inner_pow_stdGaussian,
      integral_pow_four_gaussianReal_zero_one, integral_sq_gaussianReal_zero_one]
    ring
  have hL (a : E) : MemLp (fun z => ⟪a, z⟫ ^ 2) 2 (stdGaussian E) := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
    simpa only [← pow_mul] using integrable_inner_pow_stdGaussian a 4
  have h := integral_sq_sum_sq_le (s := Finset.univ) zero_le_three (fun i _ => hL _)
    fun i _ => (hm (ContinuousLinearMap.adjoint A (b i))).le
  rw [← integral_finsetSum _ fun i _ => integrable_inner_pow_stdGaussian _ 2] at h
  simpa only [← hA, ← pow_mul] using h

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

variable {ι : Type*} [Fintype ι]

/-- The mean of a Gaussian quadratic form is the trace of its matrix. -/
theorem integral_quadForm_pi_gaussianReal (C : Matrix ι ι ℝ) :
    ∫ x : ι → ℝ, x ⬝ᵥ C *ᵥ x ∂(Measure.pi fun _ => gaussianReal 0 1) = C.trace := by
  rw [← integral_quadForm_eq_trace_pi (ν := fun _ => gaussianReal 0 1)
    (fun _ => integral_id_gaussianReal) (fun _ => integral_sq_gaussianReal_zero_one)
    (fun _ => memLp_id_gaussianReal 2) C]
  simp only [dotProduct, mulVec, Finset.mul_sum, mul_left_comm]

variable [DecidableEq ι]

/-- The mean square of the norm of `S Z` is the square of the Frobenius norm of `S`. -/
theorem integral_norm_sq_toEuclideanCLM_stdGaussian (S : Matrix ι ι ℝ) :
    ∫ z, ‖toEuclideanCLM (𝕜 := ℝ) S z‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) =
      (open scoped Norms.Frobenius in ‖S‖) ^ 2 := by
  have h (z : EuclideanSpace ℝ ι) : ‖toEuclideanCLM (𝕜 := ℝ) S z‖ ^ 2 =
      ∑ i, ⟪WithLp.toLp 2 (S i), z⟫ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, mulVec, dotProduct, PiLp.inner_apply, mul_comm]
  simp only [h]
  rw [integral_finsetSum _ fun i _ => integrable_inner_pow_stdGaussian _ 2]
  simp only [integral_inner_pow_stdGaussian, integral_sq_gaussianReal_zero_one, mul_one]
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp [EuclideanSpace.norm_sq_eq]

/-- **The variance of a Gaussian quadratic form** with matrix `C` is half the square of the
Frobenius norm of `C + Cᵀ`. -/
theorem variance_quadForm_pi_gaussianReal (C : Matrix ι ι ℝ) :
    Var[fun x : ι → ℝ => x ⬝ᵥ C *ᵥ x; Measure.pi fun _ => gaussianReal 0 1] =
      (open scoped Norms.Frobenius in ‖C + Cᵀ‖) ^ 2 / 2 := by
  have h1 (i : ι) : ∫ y, y ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
  have hf (x : ι → ℝ) : x ⬝ᵥ C *ᵥ x = ∑ i, ∑ j, C i j * (x i * x j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hsub (x : ι → ℝ) : x ⬝ᵥ C *ᵥ x - C.trace =
      ∑ p : ι × ι, C p.1 p.2 * (x p.1 * x p.2 - if p.1 = p.2 then 1 else 0) := by
    simp [hf, Fintype.sum_prod_type, mul_sub, Finset.sum_sub_distrib, trace]
  rw [variance_eq_integral (by simp only [hf]; fun_prop), integral_quadForm_pi_gaussianReal]
  simp only [hsub]
  rw [integral_sq_quadForm_sub_trace_eq_pi h1 (fun _ => integral_sq_gaussianReal_zero_one)
    (fun _ => memLp_id_gaussianReal 4)]
  simp only [integral_pow_four_gaussianReal_zero_one, sub_self, zero_mul, Finset.sum_const_zero,
    add_zero]
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity), eq_div_iff two_ne_zero]
  have hswap : ∑ i, ∑ j, C j i * (C i j + C j i) = ∑ i, ∑ j, C i j * (C i j + C j i) := by
    rw [Finset.sum_comm]
    simp only [add_comm]
  rw [mul_two]
  nth_rewrite 2 [← hswap]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp
  ring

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
