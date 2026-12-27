/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.BoundedC2
public import LeanMachineLearning.ForMathlib.Probability.PositiveAssociation
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.ForMathlib.Analysis.Calculus.SecondDerivativeMul
import LeanMachineLearning.ForMathlib.Probability.PositiveAssociationCriteria
import LeanMachineLearning.ForMathlib.Probability.PositiveAssociationMarginals
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.HeatKernel
import TauCeti.Probability.Distributions.Gaussian.Independence
import TauCeti.Probability.Distributions.Gaussian.Interpolation

/-!
# Positive association of Gaussian vectors

The coordinates of a Gaussian vector are positively associated if and only if their covariances are
nonnegative (Pitt's theorem). The proof first treats smooth functions `F` and `G`: the difference
between `E F(X) G(X)` and `E F(X) E G(X)` is the difference between the expectations of
`F(x) G(y)` under the laws of `(X, X)` and of `(X, X')`, with an independent copy `X'`. By Kahane's
comparison inequality it is nonnegative if `∑ᵢⱼ Cov(Xᵢ, Xⱼ) ∂ᵢF(x) ∂ⱼG(y) ≥ 0`. Continuous
increasing functions are limits of their Gaussian averages, which are smooth and increasing, and
continuous increasing functions suffice.

## Main results

* `ProbabilityTheory.integral_mul_integral_le_multivariateGaussian_of_sum_nonneg`: smooth functions
  whose gradients satisfy `∑ᵢⱼ Sᵢⱼ ∂ᵢF(x) ∂ⱼG(y) ≥ 0` are nonnegatively correlated.
* `ProbabilityTheory.isPositivelyAssociated_map_ofLp_multivariateGaussian`: the law `N(m, S)`, with
  `S` possibly singular, is positively associated if the entries of `S` are nonnegative.
* `ProbabilityTheory.HasGaussianLaw.isPositivelyAssociated_map_iff`: a Gaussian vector is positively
  associated if and only if its covariances are nonnegative.
* `ProbabilityTheory.IsGaussianProcess.isPositivelyAssociated_map`: the same for Gaussian processes
  over any index set.

## References

* L. D. Pitt, *Positively correlated normal variables are associated*, Ann. Probab. 10 (1982).
* R. van Handel, *Probability in High Dimension*, Problem 2.11 (c).
-/

open Filter MeasureTheory Set
open scoped Convolution Topology Matrix

public section

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The covariance matrix of the pair `(X, X)`. -/
private theorem fromRows_one_mul_mul_transpose (S : Matrix ι ι ℝ) :
    (Matrix.fromRows 1 1 : Matrix (ι ⊕ ι) ι ℝ) * S * (Matrix.fromRows 1 1).transpose =
      Matrix.fromBlocks S S S S := by
  rw [Matrix.fromRows_mul, Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols]
  simp

/-- Expectations of products under the law of a pair `(X, X')` of independent copies. -/
private theorem integral_comp_mul_comp_multivariateGaussian_fromBlocks_zero {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {F G : EuclideanSpace ℝ ι → ℝ} (hF : Continuous F) (hG : Continuous G) :
    ∫ z, F ((Matrix.fromCols 1 0 : Matrix ι (ι ⊕ ι) ℝ).toEuclideanLin z) *
        G ((Matrix.fromCols 0 1 : Matrix ι (ι ⊕ ι) ℝ).toEuclideanLin z)
        ∂multivariateGaussian 0 (Matrix.fromBlocks S 0 0 S) =
      (∫ x, F x ∂multivariateGaussian 0 S) * ∫ x, G x ∂multivariateGaussian 0 S := by
  have hT : (Matrix.fromBlocks S 0 0 S).PosSemidef := hS.fromBlocks_zero_zero hS
  have h1 := TauCeti.Probability.map_affine_multivariateGaussian 0 hT
    (Matrix.fromCols 1 0 : Matrix ι (ι ⊕ ι) ℝ) 0
  have h2 := TauCeti.Probability.map_affine_multivariateGaussian 0 hT
    (Matrix.fromCols 0 1 : Matrix ι (ι ⊕ ι) ℝ) 0
  have hind := (TauCeti.Probability.indepFun_matrix_multivariateGaussian_iff 0 hT
    (Matrix.fromCols 1 0 : Matrix ι (ι ⊕ ι) ℝ) (Matrix.fromCols 0 1 : Matrix ι (ι ⊕ ι) ℝ)).2
    (by simp [Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
      Matrix.fromCols_mul_fromRows])
  simp only [map_zero, add_zero, Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
    Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero,
    Matrix.transpose_one, Matrix.transpose_zero, Matrix.mul_one, zero_add] at h1 h2
  have hm1 := (LinearMap.continuous_of_finiteDimensional
    (Matrix.fromCols 1 0 : Matrix ι (ι ⊕ ι) ℝ).toEuclideanLin).aemeasurable
    (μ := multivariateGaussian 0 (Matrix.fromBlocks S 0 0 S))
  have hm2 := (LinearMap.continuous_of_finiteDimensional
    (Matrix.fromCols 0 1 : Matrix ι (ι ⊕ ι) ℝ).toEuclideanLin).aemeasurable
    (μ := multivariateGaussian 0 (Matrix.fromBlocks S 0 0 S))
  refine (hind.integral_fun_comp_mul_comp hm1 hm2 hF.aestronglyMeasurable
    hG.aestronglyMeasurable).trans ?_
  rw [← integral_map hm1 hF.aestronglyMeasurable, ← integral_map hm2 hG.aestronglyMeasurable,
    h1, h2]

/-- Expectations of products under the law of the pair `(X, X)`. -/
private theorem integral_comp_mul_comp_multivariateGaussian_fromBlocks_self {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {F G : EuclideanSpace ℝ ι → ℝ} (hF : Continuous F) (hG : Continuous G) :
    ∫ z, F ((Matrix.fromCols 1 0 : Matrix ι (ι ⊕ ι) ℝ).toEuclideanLin z) *
        G ((Matrix.fromCols 0 1 : Matrix ι (ι ⊕ ι) ℝ).toEuclideanLin z)
        ∂multivariateGaussian 0 (Matrix.fromBlocks S S S S) =
      ∫ x, F x * G x ∂multivariateGaussian 0 S := by
  have h := TauCeti.Probability.map_affine_multivariateGaussian 0 hS
    (Matrix.fromRows 1 1 : Matrix (ι ⊕ ι) ι ℝ) 0
  simp only [map_zero, add_zero, fromRows_one_mul_mul_transpose] at h
  have hP := LinearMap.continuous_of_finiteDimensional
    (Matrix.fromCols 1 0 : Matrix ι (ι ⊕ ι) ℝ).toEuclideanLin
  have hQ := LinearMap.continuous_of_finiteDimensional
    (Matrix.fromCols 0 1 : Matrix ι (ι ⊕ ι) ℝ).toEuclideanLin
  rw [← h, integral_map (LinearMap.continuous_of_finiteDimensional
    (Matrix.fromRows 1 1 : Matrix (ι ⊕ ι) ι ℝ).toEuclideanLin).aemeasurable
    ((hF.comp' hP).fun_mul (hG.comp' hQ)).aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have hx : (Matrix.fromCols 1 0 : Matrix ι (ι ⊕ ι) ℝ).toEuclideanLin
      ((Matrix.fromRows 1 1 : Matrix (ι ⊕ ι) ι ℝ).toEuclideanLin x) = x := by
    ext i
    simp [Matrix.toLpLin_apply, Matrix.fromCols_mulVec, Matrix.fromRows_mulVec]
  have hy : (Matrix.fromCols 0 1 : Matrix ι (ι ⊕ ι) ℝ).toEuclideanLin
      ((Matrix.fromRows 1 1 : Matrix (ι ⊕ ι) ι ℝ).toEuclideanLin x) = x := by
    ext i
    simp [Matrix.toLpLin_apply, Matrix.fromCols_mulVec, Matrix.fromRows_mulVec]
  simp only [hx, hy]

/-- **Covariances of smooth functions of a Gaussian vector.** Let `F` and `G` be bounded with
bounded derivatives up to the order two. If `∑ᵢⱼ Sᵢⱼ ∂ᵢF(x) ∂ⱼG(y) ≥ 0` for all `x` and `y`, then
`F` and `G` are nonnegatively correlated under `N(0, S)`. The covariance matrix may be singular. -/
theorem integral_mul_integral_le_multivariateGaussian_of_sum_nonneg {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {F G : EuclideanSpace ℝ ι → ℝ} (hF : BoundedC2 F) (hG : BoundedC2 G)
    (hsum : ∀ x y, 0 ≤ ∑ i, ∑ j, S i j * (fderiv ℝ F x (EuclideanSpace.single i 1) *
      fderiv ℝ G y (EuclideanSpace.single j 1))) :
    (∫ x, F x ∂multivariateGaussian 0 S) * ∫ x, G x ∂multivariateGaussian 0 S ≤
      ∫ x, F x * G x ∂multivariateGaussian 0 S := by
  -- Compare `(X, X')`, with an independent copy `X'`, and `(X, X)`.
  let P : Matrix ι (ι ⊕ ι) ℝ := Matrix.fromCols 1 0
  let Q : Matrix ι (ι ⊕ ι) ℝ := Matrix.fromCols 0 1
  let p := LinearMap.toContinuousLinearMap P.toEuclideanLin
  let q := LinearMap.toContinuousLinearMap Q.toEuclideanLin
  have hT : (Matrix.fromBlocks S 0 0 S).PosSemidef := hS.fromBlocks_zero_zero hS
  have hU : (Matrix.fromBlocks S S S S).PosSemidef := by
    rw [← fromRows_one_mul_mul_transpose, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hS.mul_mul_conjTranspose_same _
  have hps (i : ι) : p (EuclideanSpace.single (Sum.inl i) 1) = EuclideanSpace.single i 1 ∧
      p (EuclideanSpace.single (Sum.inr i) 1) = 0 ∧
      q (EuclideanSpace.single (Sum.inl i) 1) = 0 ∧
      q (EuclideanSpace.single (Sum.inr i) 1) = EuclideanSpace.single i 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext j <;>
      simp [p, q, P, Q, Matrix.toLpLin_apply, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
        Matrix.one_apply]
  have hFp := hF.comp_continuousLinearMap p
  have hGq := hG.comp_continuousLinearMap q
  have key := TauCeti.Probability.integral_le_integral_multivariateGaussian_of_sum_nonneg hU hT
    (hFp.mul hGq).contDiff (hFp.mul hGq).exists_norm_iteratedFDeriv_two_le fun z ↦ ?_
  · exact (integral_comp_mul_comp_multivariateGaussian_fromBlocks_zero hS
      hF.contDiff.continuous hG.contDiff.continuous).symm.trans_le (key.trans_eq
        (integral_comp_mul_comp_multivariateGaussian_fromBlocks_self hS
          hF.contDiff.continuous hG.contDiff.continuous))
  · have hdF (a) : fderiv ℝ (fun z ↦ F (p z)) z a = fderiv ℝ F (p z) (p a) :=
      congrArg (· a) ((hF.differentiable _).hasFDerivAt.comp z p.hasFDerivAt).fderiv
    have hdG (a) : fderiv ℝ (fun z ↦ G (q z)) z a = fderiv ℝ G (q z) (q a) :=
      congrArg (· a) ((hG.differentiable _).hasFDerivAt.comp z q.hasFDerivAt).fderiv
    simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, sub_self, zero_mul, zero_add, add_zero,
      Matrix.zero_apply, sub_zero, Finset.sum_const_zero,
      iteratedFDeriv_two_mul_apply hFp.contDiff hGq.contDiff, hdF, hdG, hps, map_zero, mul_zero]
    have h0 (H : EuclideanSpace ℝ ι → ℝ) (x v) : iteratedFDeriv ℝ 2 H x ![v, 0] = 0 ∧
        iteratedFDeriv ℝ 2 H x ![0, v] = 0 := by simp [iteratedFDeriv_two_apply]
    simp only [iteratedFDeriv_two_comp_continuousLinearMap_apply hF.contDiff,
      iteratedFDeriv_two_comp_continuousLinearMap_apply hG.contDiff, hps, h0, mul_zero, zero_add,
      add_zero]
    refine add_nonneg (hsum _ _) ?_
    rw [Finset.sum_comm]
    refine (hsum (p z) (q z)).trans_eq
      (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [mul_comm (fderiv ℝ G _ _), ← hS.isHermitian.apply j i, star_trivial]

/-- A continuous increasing function with values in `[0, 1]` is the limit of its Gaussian averages
`x ↦ E f(x + c X)`, which are smooth and increasing. -/
private theorem exists_boundedC2_tendsto {f : EuclideanSpace ℝ ι → ℝ} (hf : Continuous f)
    (hf1 : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hm : ∀ x y, (∀ i, x i ≤ y i) → f x ≤ f y) :
    ∃ u : ℕ → EuclideanSpace ℝ ι → ℝ, (∀ n, BoundedC2 (u n)) ∧ (∀ n x, |u n x| ≤ 1) ∧
      (∀ n x i, 0 ≤ fderiv ℝ (u n) x (EuclideanSpace.single i 1)) ∧
      ∀ x, Tendsto (fun n ↦ u n x) atTop (𝓝 (f x)) := by
  let c (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hc (n : ℕ) : 0 < c n := Nat.one_div_pos_of_nat
  let u (n : ℕ) (x : EuclideanSpace ℝ ι) : ℝ := ∫ y, f (x + c n • y) ∂multivariateGaussian 0 1
  have hb (x) : ‖f x‖ ≤ 1 := (Real.norm_of_nonneg (hf1 x).1).trans_le (hf1 x).2
  have hi (n : ℕ) (x) : Integrable (fun y ↦ f (x + c n • y)) (multivariateGaussian 0 1) :=
    .of_bound (by fun_prop) 1 (ae_of_all _ fun y ↦ hb _)
  have hu (n : ℕ) : u n = (TauCeti.heatKernel (c n ^ 2 / 2) ⋆ f) := by
    ext x
    have h := TauCeti.Probability.map_affine_multivariateGaussian 0
      (Matrix.PosSemidef.one (n := ι) (R := ℝ)) (c n • 1) x
    rw [← TauCeti.Probability.integral_multivariateGaussian_smul_one_eq_heatKernel_convolution
      (pow_pos (hc n) 2)]
    have hS : (c n • (1 : Matrix ι ι ℝ)) * 1 * (c n • (1 : Matrix ι ι ℝ)).transpose =
        c n ^ 2 • 1 := by simp [smul_smul, sq]
    rw [map_zero, zero_add, hS] at h
    rw [← h, integral_map (by fun_prop) hf.aestronglyMeasurable]
    simp [u, add_comm x]
  have hC2 (n : ℕ) : BoundedC2 (u n) := by
    rw [hu]
    have ht : 0 < c n ^ 2 / 2 := half_pos (pow_pos (hc n) 2)
    have hd : ContDiff ℝ 2 (TauCeti.heatKernel (c n ^ 2 / 2) ⋆ f) :=
      contDiff_infty.1 (TauCeti.contDiff_heatKernel_convolution ht (ae_of_all _ hb)) 2
    exact .of_norm_iteratedFDeriv_le hd
      fun m _ ↦ ⟨_, TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le ht (ae_of_all _ hb) m⟩
  refine ⟨u, hC2, fun n x ↦ ?_, fun n x i ↦ ?_, fun x ↦ ?_⟩
  · refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun y ↦ hb (x + c n • y))).trans_eq ?_
    rw [probReal_univ, one_mul]
  · rw [← ((hC2 n).differentiable x).lineDeriv_eq_fderiv]
    refine Monotone.deriv_nonneg fun s t hst ↦ integral_mono (hi n _) (hi n _) fun y ↦
      hm _ _ fun j ↦ ?_
    by_cases hj : j = i <;> simp [hj, hst]
  · have h0 : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have := tendsto_integral_of_dominated_convergence
      (μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) 1) (F := fun n y ↦ f (x + c n • y))
      (f := fun _ ↦ f x) (fun _ ↦ 1)
      (fun n ↦ (hi n x).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ ae_of_all _ fun y ↦ hb _)
      (ae_of_all _ fun y ↦ ?_)
    · simpa only [integral_const, probReal_univ, one_smul] using this
    · have h2 : Tendsto (fun n ↦ x + c n • y) atTop (𝓝 x) := by
        simpa using (h0.smul_const y).const_add x
      exact (hf.tendsto x).comp h2

/-- **Gaussian vectors with nonnegative covariances are positively associated** (Pitt's theorem).
The covariance matrix may be singular. -/
theorem isPositivelyAssociated_map_ofLp_multivariateGaussian (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (h0 : ∀ i j, 0 ≤ S i j) :
    IsPositivelyAssociated ((multivariateGaussian m S).map (WithLp.ofLp (p := 2))) := by
  have hcont : Continuous (WithLp.ofLp (p := 2) : EuclideanSpace ℝ ι → ι → ℝ) := by fun_prop
  -- The centered case.
  have key : IsPositivelyAssociated
      ((multivariateGaussian 0 S).map (WithLp.ofLp (p := 2))) := by
    refine .of_forall_continuous fun f g hf hg hfc hgc hf1 hg1 ↦ ?_
    obtain ⟨u, hu, hu1, hud, hul⟩ := exists_boundedC2_tendsto (hfc.comp hcont) (fun x ↦ hf1 _)
      fun x y hxy ↦ hf hxy
    obtain ⟨v, hv, hv1, hvd, hvl⟩ := exists_boundedC2_tendsto (hgc.comp hcont) (fun x ↦ hg1 _)
      fun x y hxy ↦ hg hxy
    rw [integral_map hcont.aemeasurable hfc.aestronglyMeasurable,
      integral_map hcont.aemeasurable hgc.aestronglyMeasurable,
      integral_map hcont.aemeasurable (hfc.fun_mul hgc).aestronglyMeasurable]
    exact integral_mul_integral_le_of_tendsto
      (fun n ↦ (hu n).contDiff.continuous.aestronglyMeasurable)
      (fun n ↦ (hv n).contDiff.continuous.aestronglyMeasurable) (fun n ↦ ae_of_all _ (hu1 n))
      (fun n ↦ ae_of_all _ (hv1 n)) (ae_of_all _ hul) (ae_of_all _ hvl) fun n ↦
      integral_mul_integral_le_multivariateGaussian_of_sum_nonneg hS (hu n) (hv n) fun x y ↦
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
          mul_nonneg (h0 i j) (mul_nonneg (hud n x i) (hvd n y j))
  -- The mean is a translation.
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian 0 hS 1 m
  simp only [map_zero, zero_add, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at hmap
  have := key.map (X := fun x ↦ x + m.ofLp) (fun x y hxy ↦ add_le_add_left hxy _) (by fun_prop)
  rw [Measure.map_map (by fun_prop) hcont.measurable] at this
  rw [← hmap, Measure.map_map hcont.measurable (by fun_prop)]
  convert this using 2
  ext x i
  simp

/-- **Pitt's theorem for a Gaussian random vector.** If the covariances of its coordinates are
nonnegative, then the law of the vector is positively associated. -/
theorem HasGaussianLaw.isPositivelyAssociated_map {ι Ω : Type*} [Finite ι] [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ι → ℝ} (hX : HasGaussianLaw X P)
    (h0 : ∀ i j, 0 ≤ cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P]) :
    IsPositivelyAssociated (P.map X) := by
  classical
  have := Fintype.ofFinite ι
  have hY := hX.toLp_pi 2
  have := hY.isGaussian_map
  have key := isPositivelyAssociated_map_ofLp_multivariateGaussian
    (∫ x, x ∂P.map fun ω ↦ WithLp.toLp 2 (X ω))
    (TauCeti.posSemidef_covMatrix (P.map fun ω ↦ WithLp.toLp 2 (X ω))
      IsGaussian.memLp_two_id) fun i j ↦ by
    rw [TauCeti.covMatrix_apply,
      covariance_map_fun (by fun_prop) (by fun_prop) hY.aemeasurable]
    exact h0 i j
  rwa [← TauCeti.Probability.eq_multivariateGaussian_covMatrix,
    AEMeasurable.map_map_of_aemeasurable (by fun_prop) hY.aemeasurable] at key

/-- For a Gaussian vector, positive association is equivalent to nonnegative covariances. -/
theorem HasGaussianLaw.isPositivelyAssociated_map_iff {ι Ω : Type*} [Finite ι] [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ι → ℝ} (hX : HasGaussianLaw X P) :
    IsPositivelyAssociated (P.map X) ↔ ∀ i j, 0 ≤ cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] := by
  have := Fintype.ofFinite ι
  refine ⟨fun h i j ↦ ?_, hX.isPositivelyAssociated_map⟩
  have hP := hX.isProbabilityMeasure
  have hm (i : ι) : MemLp (fun ω ↦ X ω i) 2 P := (hX.eval i).memLp_two
  have hX' := hX.aemeasurable
  have hc (i : ι) : AEStronglyMeasurable (fun x : ι → ℝ ↦ x i) (P.map X) :=
    (measurable_pi_apply i).aestronglyMeasurable
  have hi (i : ι) : Integrable (fun x : ι → ℝ ↦ x i) (P.map X) :=
    (integrable_map_measure (hc i) hX').2 ((hm i).integrable one_le_two)
  have := h.integral_mul_integral_le (f := fun x ↦ x i) (g := fun x ↦ x j) (fun x y hxy ↦ hxy i)
    (fun x y hxy ↦ hxy j) (measurable_pi_apply i) (measurable_pi_apply j) (hi i) (hi j)
    ((integrable_map_measure ((hc i).mul (hc j)) hX').2 ((hm i).integrable_mul (hm j)))
  rw [integral_map hX' (hc i), integral_map hX' (hc j),
    integral_map hX' ((hc i).fun_mul (hc j))] at this
  rw [covariance_eq_sub (hm i) (hm j)]
  exact sub_nonneg.2 this

/-- **Pitt's theorem for Gaussian processes** over any index set: if all covariances are
nonnegative, then the law of the process is positively associated. -/
theorem IsGaussianProcess.isPositivelyAssociated_map {T Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : T → Ω → ℝ} (hX : IsGaussianProcess X P)
    (hXm : AEMeasurable (fun ω t ↦ X t ω) P) (h0 : ∀ s t, 0 ≤ cov[X s, X t; P]) :
    IsPositivelyAssociated (P.map fun ω t ↦ X t ω) := by
  have := (hX.hasGaussianLaw ∅).isProbabilityMeasure
  have : IsProbabilityMeasure (P.map fun ω t ↦ X t ω) :=
    (Measure.isProbabilityMeasure_map_iff hXm).2 this
  refine .of_forall_map_restrict fun I ↦ ?_
  rw [AEMeasurable.map_map_of_aemeasurable (Finset.measurable_restrict I).aemeasurable hXm]
  exact (hX.hasGaussianLaw I).isPositivelyAssociated_map fun i j ↦ h0 i j

end ProbabilityTheory
