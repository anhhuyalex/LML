/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Empirical
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.StieltjesInversion
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The Stieltjes transform of a Hermitian matrix

For a Hermitian matrix `A : Matrix n n ℂ` with eigenvalues `λ₁, …, λ_N`, the *spectral measure*
`ν_A = N⁻¹ ∑ᵢ δ_{λᵢ}` is `MeasureTheory.empiricalMeasure` of the eigenvalues.  It has Stieltjes
transform
`S_A (z) = ∫ (x - z)⁻¹ dν_A (x) = N⁻¹ ∑ᵢ (λᵢ - z)⁻¹`, and since `det (A - z) = ∏ᵢ (λᵢ - z)`,
`S_A (z) = N⁻¹ tr (A - z)⁻¹ = -N⁻¹ ∂_z log det (A - z)`.  Together with the inversion formula
(`tendsto_integral_mul_im_resolventTransform`) this reduces the spectrum to the logarithm of a
determinant.  Krzakala--Zdeborová, Section 3.1.

* `Matrix.IsHermitian.det_sub_smul_one_eq_prod`: `det (A - z) = ∏ᵢ (λᵢ - z)`;
  `Matrix.IsHermitian.det_map_ofReal_sub_smul_one_eq_prod` is the version for a real symmetric
  matrix at a complex shift.
* `Matrix.IsHermitian.resolventTransform_eigenvalues`:
  `S_A (z) = N⁻¹ ∑ᵢ (λᵢ - z)⁻¹`.
* `Matrix.IsHermitian.inv_sub_smul_one_eq`: `(A - z)⁻¹ = U diag ((λᵢ - z)⁻¹) U*`.
* `Matrix.IsHermitian.resolventTransform_eigenvalues_eq_trace_inv`: `S_A (z) = N⁻¹ tr (A - z)⁻¹`.
* `Matrix.IsHermitian.resolventTransform_eigenvalues_eq_neg_logDeriv`:
  `S_A (z) = -N⁻¹ ∂_z log det (A - z)`.
* `Matrix.IsHermitian.tendsto_integral_mul_im_resolventTransform_eigenvalues`: the inversion
  `ν_A = π⁻¹ lim Im S_A (· + i ε)` against bounded continuous test functions.
-/

@[expose] public section

open MeasureTheory Complex Filter Topology Matrix
open scoped NNReal ENNReal

namespace Matrix.IsHermitian

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}

/-- **The determinant is the product of the eigenvalues.** For a Hermitian matrix and any
complex `z`, `det (A - z) = ∏ᵢ (λᵢ - z)`. -/
theorem det_sub_smul_one_eq_prod (hA : A.IsHermitian) (z : ℂ) :
    (A - z • 1).det = ∏ i, (((hA.eigenvalues i : ℝ) : ℂ) - z) := by
  have hU : (hA.eigenvectorUnitary : Matrix n n ℂ) * star (hA.eigenvectorUnitary : Matrix n n ℂ)
      = 1 := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
  have hU' : star (hA.eigenvectorUnitary : Matrix n n ℂ) *
      (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  have h : A - z • 1 = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      (diagonal fun i => ((hA.eigenvalues i : ℝ) : ℂ) - z) *
        star (hA.eigenvectorUnitary : Matrix n n ℂ) := by
    have hD : (diagonal fun i => ((hA.eigenvalues i : ℝ) : ℂ) - z) =
        diagonal (RCLike.ofReal ∘ hA.eigenvalues) - z • 1 := by
      rw [smul_one_eq_diagonal, ← diagonal_sub]
      rfl
    have hspec := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    rw [hD, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, hU, ← hspec]
  rw [h, det_conj_of_mul_eq_one hU hU', det_diagonal]

/-- **The determinant of a real symmetric matrix at a complex shift.** For a real symmetric (that
is, Hermitian) matrix `B` and a complex `z`, `det (B - z) = ∏ᵢ (λᵢ - z)` with the real eigenvalues
`λᵢ` of `B`. The eigenvalues of the complex matrix `B.map (↑)` are not definitionally those of `B`;
the proof goes through the characteristic polynomial. -/
theorem det_map_ofReal_sub_smul_one_eq_prod {B : Matrix n n ℝ} (hB : B.IsHermitian) (z : ℂ) :
    ((B.map ((↑) : ℝ → ℂ)) - z • 1).det = ∏ i, (((hB.eigenvalues i : ℝ) : ℂ) - z) := by
  have h1 : (B.map ((↑) : ℝ → ℂ)).charpoly = B.charpoly.map (algebraMap ℝ ℂ) :=
    Matrix.charpoly_map B (algebraMap ℝ ℂ)
  have h2 := Matrix.eval_charpoly (B.map ((↑) : ℝ → ℂ)) z
  rw [h1, hB.charpoly_eq] at h2
  simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h2
  have h3 : ((B.map ((↑) : ℝ → ℂ)) - z • 1) = -(Matrix.scalar n z - B.map ((↑) : ℝ → ℂ)) := by
    rw [neg_sub]; simp [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  rw [h3, Matrix.det_neg, ← h2]
  have : ∀ i, (((hB.eigenvalues i : ℝ) : ℂ) - z) = (-1) * (z - ((hB.eigenvalues i : ℝ) : ℂ)) :=
    fun i => by ring
  simp only [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  simp

/-- **The Stieltjes transform of a Hermitian matrix**: `S_A (z) = N⁻¹ ∑ᵢ (λᵢ - z)⁻¹`. -/
theorem resolventTransform_eigenvalues (hA : A.IsHermitian) (z : ℂ) :
    resolventTransform (A := ℂ) (empiricalMeasure hA.eigenvalues) z =
      (Fintype.card n : ℂ)⁻¹ * ∑ i, (((hA.eigenvalues i : ℝ) : ℂ) - z)⁻¹ := by
  rw [resolventTransform_apply, integral_empiricalMeasure]
  simp only [resolvent_ofReal, Complex.real_smul]
  simp

/-- **The resolvent of a Hermitian matrix is diagonalized by its eigenvectors**: for `z` outside
the spectrum, `(A - z)⁻¹ = U diag ((λᵢ - z)⁻¹) U*`. -/
theorem inv_sub_smul_one_eq (hA : A.IsHermitian) {z : ℂ}
    (hz : ∀ i, ((hA.eigenvalues i : ℝ) : ℂ) ≠ z) :
    (A - z • 1)⁻¹ = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i => (((hA.eigenvalues i : ℝ) : ℂ) - z)⁻¹) *
        star (hA.eigenvectorUnitary : Matrix n n ℂ) := by
  have hU : (hA.eigenvectorUnitary : Matrix n n ℂ) * star (hA.eigenvectorUnitary : Matrix n n ℂ)
      = 1 := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
  have hU' : star (hA.eigenvectorUnitary : Matrix n n ℂ) *
      (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  have hspec := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hD : A - z • 1 = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      (diagonal fun i => ((hA.eigenvalues i : ℝ) : ℂ) - z) *
        star (hA.eigenvectorUnitary : Matrix n n ℂ) := by
    rw [show (diagonal fun i => ((hA.eigenvalues i : ℝ) : ℂ) - z) =
        diagonal (RCLike.ofReal ∘ hA.eigenvalues) - z • 1 by
      rw [smul_one_eq_diagonal, ← diagonal_sub]; rfl]
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, hU, ← hspec]
  refine inv_eq_right_inv ?_
  set U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)
  set D : Matrix n n ℂ := diagonal fun i => ((hA.eigenvalues i : ℝ) : ℂ) - z
  set D' : Matrix n n ℂ := diagonal fun i => (((hA.eigenvalues i : ℝ) : ℂ) - z)⁻¹
  have hDD : D * D' = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => mul_inv_cancel₀ (sub_ne_zero.2 (hz i)))
  rw [hD]
  calc (U * D * star U) * (U * D' * star U) = U * D * (star U * U) * D' * star U := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hU', Matrix.mul_one, Matrix.mul_assoc U D D', hDD, Matrix.mul_one, hU]

/-- **`S_A (z) = N⁻¹ tr (A - z)⁻¹`**, the form of the Stieltjes transform used in random matrix
theory. -/
theorem resolventTransform_eigenvalues_eq_trace_inv (hA : A.IsHermitian) {z : ℂ}
    (hz : ∀ i, ((hA.eigenvalues i : ℝ) : ℂ) ≠ z) :
    resolventTransform (A := ℂ) (empiricalMeasure hA.eigenvalues) z =
      (Fintype.card n : ℂ)⁻¹ * (A - z • 1)⁻¹.trace := by
  have hU' : star (hA.eigenvectorUnitary : Matrix n n ℂ) *
      (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  rw [resolventTransform_eigenvalues, inv_sub_smul_one_eq hA hz, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, hU', Matrix.one_mul, trace_diagonal]

/-- **`S_A (z) = -N⁻¹ ∂_z log det (A - z)`** for `z` outside the spectrum. -/
theorem resolventTransform_eigenvalues_eq_neg_logDeriv (hA : A.IsHermitian) {z : ℂ}
    (hz : ∀ i, ((hA.eigenvalues i : ℝ) : ℂ) ≠ z) :
    resolventTransform (A := ℂ) (empiricalMeasure hA.eigenvalues) z =
      -(Fintype.card n : ℂ)⁻¹ * logDeriv (fun w : ℂ => (A - w • 1).det) z := by
  have hfun : (fun w : ℂ => (A - w • 1).det) =
      fun w => ∏ i ∈ Finset.univ, (((hA.eigenvalues i : ℝ) : ℂ) - w) :=
    funext fun w => hA.det_sub_smul_one_eq_prod w
  rw [resolventTransform_eigenvalues, hfun, logDeriv_fun_prod (s := Finset.univ)
    (f := fun i w => ((hA.eigenvalues i : ℝ) : ℂ) - w) (x := z)
    (fun i _ => sub_ne_zero.2 (hz i)) (fun i _ => by fun_prop)]
  have : ∀ i, logDeriv (fun w : ℂ => ((hA.eigenvalues i : ℝ) : ℂ) - w) z =
      -(((hA.eigenvalues i : ℝ) : ℂ) - z)⁻¹ := fun i => by
    rw [logDeriv_apply, deriv_const_sub]
    simp [div_eq_mul_inv]
  simp only [this, Finset.sum_neg_distrib, mul_neg, neg_mul, neg_neg]

/-- **Inversion of the Stieltjes transform for a matrix**, `ν_A = π⁻¹ lim_{ε → 0} Im S_A (· + i ε)`
against bounded continuous test functions `f` with values in a Banach space (for instance `ℝ` or
`ℂ`): the limit is the average of `f` over the eigenvalues. -/
theorem tendsto_integral_mul_im_resolventTransform_eigenvalues [Nonempty n]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hA : A.IsHermitian) {f : ℝ → E} (hf : Continuous f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    Tendsto (fun ε : ℝ≥0 => ∫ l : ℝ, (Real.pi⁻¹ *
        (resolventTransform (A := ℂ) (empiricalMeasure hA.eigenvalues) ((l : ℂ) + ε * I)).im) •
          f l)
      (𝓝[≠] 0) (𝓝 ((Fintype.card n : ℝ)⁻¹ • ∑ i, f (hA.eigenvalues i))) := by
  simpa [integral_empiricalMeasure] using
    tendsto_integral_mul_im_resolventTransform (ν := empiricalMeasure hA.eigenvalues) hf hC

end Matrix.IsHermitian
