/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Trace
public import TauCeti.Analysis.BoundedVariation.Weighted.Basic

/-!
# The "complete recipe" for diffusions with a given invariant measure

Let `U` be a potential on a finite dimensional real inner product space, `D` and `S` two `C¹`
fields of operators with `S x` skew adjoint, and consider the diffusion
`dz = (Γ z - (D z + S z) ∇U z) dt + noise of covariance 2 D`, where `Γ = div (D + S)` is
`∑ i, ∂ᵢ (D + S) eᵢ`. Its generator is `L φ = tr (D ∇²φ) + ⟪∇φ, Γ - (D + S) ∇U⟫`, and
`∫ L φ e^{-U} = 0` for every compactly supported `C²` function `φ`: the measure with density
`e^{-U}` is infinitesimally invariant.

This is the "complete recipe" of Y.-A. Ma, T. Chen and E. B. Fox, *A complete recipe for stochastic
gradient MCMC*, NeurIPS 2015, Theorem 1 (their `Q` is our `S`). No positivity or symmetry of `D`,
and no integrability of `e^{-U}`, is needed for this identity. Existence of the diffusion and
invariance of the measure under its semigroup are not treated here.

## Main results

* `MeasureTheory.integral_completeRecipe_generator_mul_exp_neg_eq_zero`
-/

public section

open InnerProductSpace
open scoped RealInnerProductSpace

namespace MeasureTheory

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ι]

omit [FiniteDimensional ℝ E] in
/-- The trace of a skew adjoint operator times a symmetric one vanishes. -/
private lemma sum_inner_apply_skew_symm_eq_zero (b : OrthonormalBasis ι ℝ E) {S H : E →L[ℝ] E}
    (hS : ∀ v w, ⟪S v, w⟫ = -⟪v, S w⟫) (hH : ∀ v w, ⟪H v, w⟫ = ⟪v, H w⟫) :
    ∑ i, ⟪H (b i), S (b i)⟫ = 0 := by
  have h1 : LinearMap.trace ℝ E ((S : E →ₗ[ℝ] E) * (H : E →ₗ[ℝ] E))
      = -∑ i, ⟪H (b i), S (b i)⟫ := by
    rw [LinearMap.trace_eq_sum_inner _ b, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ⟪b i, S (H (b i))⟫ = _
    rw [real_inner_comm]
    exact hS (H (b i)) (b i)
  have h2 : LinearMap.trace ℝ E ((H : E →ₗ[ℝ] E) * (S : E →ₗ[ℝ] E))
      = ∑ i, ⟪H (b i), S (b i)⟫ := by
    rw [LinearMap.trace_eq_sum_inner _ b]
    exact Finset.sum_congr rfl fun i _ => (hH (b i) (S (b i))).symm
  rw [LinearMap.trace_mul_comm, h2] at h1
  linarith

/-- The gradient in an orthonormal basis. -/
private lemma gradient_eq_sum_fderiv_smul (b : OrthonormalBasis ι ℝ E) (φ : E → ℝ) :
    gradient φ = fun x => ∑ i, fderiv ℝ φ x (b i) • b i := by
  ext1 x
  conv_lhs => rw [← b.sum_repr' (gradient φ x)]
  simp only [inner_gradient_right]
  simp

/-- The derivative of the gradient of a `C²` function, paired with a vector, is its second
derivative, hence symmetric. -/
private lemma inner_fderiv_gradient_symm (b : OrthonormalBasis ι ℝ E) {φ : E → ℝ}
    (hφ : ContDiff ℝ 2 φ) (x v w : E) :
    ⟪fderiv ℝ (gradient φ) x v, w⟫ = ⟪v, fderiv ℝ (gradient φ) x w⟫ := by
  have hd := ((hφ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x).hasFDerivAt
  have key : ∀ u z, ⟪fderiv ℝ (gradient φ) x u, z⟫ = fderiv ℝ (fderiv ℝ φ) x u z := by
    intro u z
    have h := HasFDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
      (hd.clm_apply (hasFDerivAt_const (b i) x)).smul_const (b i)
    rw [gradient_eq_sum_fderiv_smul b, h.fderiv]
    conv_rhs => rw [← b.sum_repr' z]
    simp [sum_inner, real_inner_smul_left, mul_comm]
  rw [key, real_inner_comm, key]
  exact hφ.contDiffAt.isSymmSndFDerivAt (by simp) v w

/-- The gradient of a `C²` function is `C¹`. -/
private lemma contDiff_gradient {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) : ContDiff ℝ 1 (gradient φ) := by
  rw [gradient_eq_sum_fderiv_smul (stdOrthonormalBasis ℝ E)]
  exact ContDiff.sum fun i _ =>
    ((hφ.fderiv_right le_rfl).clm_apply contDiff_const).smul contDiff_const

/-- The divergence of the vector field `(A x)† (∇φ x)`, written in an orthonormal basis. -/
private lemma trace_fderiv_sum_inner_smul (b : OrthonormalBasis ι ℝ E) {A : E → E →L[ℝ] E}
    (hA : ContDiff ℝ 1 A) {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (x : E) :
    LinearMap.trace ℝ E
        (fderiv ℝ (fun y => ∑ j, ⟪gradient φ y, A y (b j)⟫ • b j) x : E →ₗ[ℝ] E)
      = ∑ i, ⟪fderiv ℝ (gradient φ) x (b i), A x (b i)⟫
        + ⟪gradient φ x, ∑ i, fderiv ℝ A x (b i) (b i)⟫ := by
  have hg := ((contDiff_gradient hφ).differentiable one_ne_zero x).hasFDerivAt
  have hAx := (hA.differentiable one_ne_zero x).hasFDerivAt
  have h := HasFDerivAt.fun_sum (u := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
    (hg.inner ℝ (hAx.clm_apply (hasFDerivAt_const (b j) x))).smul_const (b j)
  rw [h.fderiv, LinearMap.trace_eq_sum_inner _ b, inner_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ContinuousLinearMap.coe_coe, _root_.sum_apply, ContinuousLinearMap.smulRight_apply]
  rw [b.orthonormal.inner_right_fintype]
  simp [add_comm]

/-- **The complete recipe** (Ma, Chen and Fox 2015, Theorem 1). The generator of the diffusion with
diffusion matrix `D`, skew part `S` and drift `div (D + S) - (D + S) ∇U` integrates to zero against
`e^{-U}`. -/
theorem integral_completeRecipe_generator_mul_exp_neg_eq_zero [MeasurableSpace E] [BorelSpace E]
    (b : OrthonormalBasis ι ℝ E) {U φ : E → ℝ} {D S : E → E →L[ℝ] E} (hU : ContDiff ℝ 1 U)
    (hD : ContDiff ℝ 1 D) (hS : ContDiff ℝ 1 S) (hSskew : ∀ x v w, ⟪S x v, w⟫ = -⟪v, S x w⟫)
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∫ x, (∑ i, ⟪fderiv ℝ (gradient φ) x (b i), D x (b i)⟫
        + ⟪gradient φ x, ∑ i, fderiv ℝ (fun y => D y + S y) x (b i) (b i)
            - (D x + S x) (gradient U x)⟫) * Real.exp (-U x) = 0 := by
  obtain ⟨X, hXdef⟩ : ∃ X : E → E,
      X = fun y => ∑ j, ⟪gradient φ y, (D y + S y) (b j)⟫ • b j := ⟨_, rfl⟩
  have hX : ContDiff ℝ 1 X := hXdef ▸ ContDiff.sum fun j _ =>
    ((contDiff_gradient hφ).inner ℝ ((hD.add hS).clm_apply contDiff_const)).smul contDiff_const
  have hXc : HasCompactSupport X := by
    refine HasCompactSupport.intro hφc fun x hx => ?_
    have h0 : gradient φ x = 0 := by
      rw [gradient, fderiv_of_notMem_tsupport ℝ hx, map_zero]
    simp only [hXdef, h0, inner_zero_left, zero_smul, Finset.sum_const_zero]
  rw [← TauCeti.integral_trace_fderiv_sub_fderiv_mul_exp_neg_eq_zero hU hX hXc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hUX : fderiv ℝ U x (X x) = ⟪gradient φ x, (D x + S x) (gradient U x)⟫ := by
    conv_rhs => rw [← b.sum_repr' (gradient U x)]
    simp only [hXdef, map_sum, map_smul, inner_sum, real_inner_smul_right, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_gradient_right, conj_trivial, mul_comm]
  have hskew := sum_inner_apply_skew_symm_eq_zero b (hSskew x) (inner_fderiv_gradient_symm b hφ x)
  have htr := trace_fderiv_sum_inner_smul b (hD.add hS) hφ x
  have hsum : ∑ i, ⟪fderiv ℝ (gradient φ) x (b i), (D x + S x) (b i)⟫
      = ∑ i, ⟪fderiv ℝ (gradient φ) x (b i), D x (b i)⟫ := by
    simp only [add_apply, inner_add_right, Finset.sum_add_distrib, hskew, add_zero]
  rw [hsum] at htr
  rw [← hXdef] at htr
  dsimp only
  rw [htr, hUX, inner_sub_right]
  ring

end MeasureTheory
