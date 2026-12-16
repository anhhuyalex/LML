/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.StieltjesInversion
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The Stieltjes transform of a Hermitian matrix

For a Hermitian matrix `A : Matrix n n ℂ` with eigenvalues `λ₁, …, λ_N`, the *spectral measure*
`ν_A = N⁻¹ ∑ᵢ δ_{λᵢ}` has Stieltjes transform
`S_A (z) = ∫ (x - z)⁻¹ dν_A (x) = N⁻¹ ∑ᵢ (λᵢ - z)⁻¹`, and since `det (A - z) = ∏ᵢ (λᵢ - z)`,
`S_A (z) = -N⁻¹ ∂_z log det (A - z)`.  Together with the inversion formula
(`tendsto_integral_mul_im_resolventTransform`) this reduces the spectrum to the logarithm of a
determinant.  Krzakala--Zdeborová, Section 3.1.

* `Matrix.IsHermitian.spectralMeasure`: the empirical eigenvalue measure.
* `Matrix.IsHermitian.det_sub_smul_one_eq_prod`: `det (A - z) = ∏ᵢ (λᵢ - z)`.
* `Matrix.IsHermitian.resolventTransform_spectralMeasure`: `S_A (z) = N⁻¹ ∑ᵢ (λᵢ - z)⁻¹`.
* `Matrix.IsHermitian.resolventTransform_spectralMeasure_eq_neg_logDeriv`:
  `S_A (z) = -N⁻¹ ∂_z log det (A - z)`.
* `Matrix.IsHermitian.tendsto_integral_mul_im_resolventTransform_spectralMeasure`: the inversion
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

/-- **The spectral measure** `ν_A = N⁻¹ ∑ᵢ δ_{λᵢ}` of a Hermitian matrix: the uniform law on its
eigenvalues, counted with multiplicity. -/
noncomputable def spectralMeasure (hA : A.IsHermitian) : Measure ℝ :=
  (Fintype.card n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (hA.eigenvalues i)

/-- Integrating against the spectral measure averages over the eigenvalues. -/
theorem integral_spectralMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hA : A.IsHermitian) (f : ℝ → E) :
    ∫ x, f x ∂hA.spectralMeasure = (Fintype.card n : ℝ)⁻¹ • ∑ i, f (hA.eigenvalues i) := by
  rw [spectralMeasure, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    integral_finsetSum_measure]
  · exact congrArg _ (Finset.sum_congr rfl fun i _ => integral_dirac f _)
  · exact fun i _ => integrable_dirac enorm_lt_top

instance [Nonempty n] (hA : A.IsHermitian) : IsProbabilityMeasure hA.spectralMeasure := by
  refine ⟨?_⟩
  have hc : (Fintype.card n : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have key : (∑ i, Measure.dirac (hA.eigenvalues i)) Set.univ = (Fintype.card n : ℝ≥0∞) := by
    simp
  change (Fintype.card n : ℝ≥0∞)⁻¹ * (∑ i, Measure.dirac (hA.eigenvalues i)) Set.univ = 1
  rw [key]
  exact ENNReal.inv_mul_cancel hc (ENNReal.natCast_ne_top _)

/-- **The Stieltjes transform of a Hermitian matrix**: `S_A (z) = N⁻¹ ∑ᵢ (λᵢ - z)⁻¹`. -/
theorem resolventTransform_spectralMeasure (hA : A.IsHermitian) (z : ℂ) :
    resolventTransform (A := ℂ) hA.spectralMeasure z =
      (Fintype.card n : ℂ)⁻¹ * ∑ i, (((hA.eigenvalues i : ℝ) : ℂ) - z)⁻¹ := by
  rw [resolventTransform_apply, integral_spectralMeasure]
  simp only [resolvent_ofReal, Complex.real_smul]
  simp

/-- **`S_A (z) = -N⁻¹ ∂_z log det (A - z)`** for `z` outside the spectrum. -/
theorem resolventTransform_spectralMeasure_eq_neg_logDeriv (hA : A.IsHermitian) {z : ℂ}
    (hz : ∀ i, ((hA.eigenvalues i : ℝ) : ℂ) ≠ z) :
    resolventTransform (A := ℂ) hA.spectralMeasure z =
      -(Fintype.card n : ℂ)⁻¹ * logDeriv (fun w : ℂ => (A - w • 1).det) z := by
  have hfun : (fun w : ℂ => (A - w • 1).det) =
      fun w => ∏ i ∈ Finset.univ, (((hA.eigenvalues i : ℝ) : ℂ) - w) :=
    funext fun w => hA.det_sub_smul_one_eq_prod w
  rw [resolventTransform_spectralMeasure, hfun, logDeriv_fun_prod (s := Finset.univ)
    (f := fun i w => ((hA.eigenvalues i : ℝ) : ℂ) - w) (x := z)
    (fun i _ => sub_ne_zero.2 (hz i)) (fun i _ => by fun_prop)]
  have : ∀ i, logDeriv (fun w : ℂ => ((hA.eigenvalues i : ℝ) : ℂ) - w) z =
      -(((hA.eigenvalues i : ℝ) : ℂ) - z)⁻¹ := fun i => by
    rw [logDeriv_apply, deriv_const_sub]
    simp [div_eq_mul_inv]
  simp only [this, Finset.sum_neg_distrib, mul_neg, neg_mul, neg_neg]

/-- **Inversion of the Stieltjes transform for a matrix**, `ν_A = π⁻¹ lim_{ε → 0} Im S_A (· + i ε)`
against bounded continuous test functions `f`: the limit is the average of `f` over the
eigenvalues. -/
theorem tendsto_integral_mul_im_resolventTransform_spectralMeasure [Nonempty n]
    (hA : A.IsHermitian)
    {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Tendsto (fun ε : ℝ≥0 => ∫ l, f l *
        (Real.pi⁻¹ * (resolventTransform (A := ℂ) hA.spectralMeasure ((l : ℂ) + ε * I)).im))
      (𝓝[≠] 0) (𝓝 ((Fintype.card n : ℝ)⁻¹ * ∑ i, f (hA.eigenvalues i))) := by
  simpa [integral_spectralMeasure] using
    tendsto_integral_mul_im_resolventTransform (ν := hA.spectralMeasure) hf hC

end Matrix.IsHermitian
