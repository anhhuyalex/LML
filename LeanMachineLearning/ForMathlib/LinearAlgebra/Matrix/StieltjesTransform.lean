/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.LogDet
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Empirical
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.StieltjesInversion
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Measure.GiryMonad
import TauCeti.Analysis.Matrix.Resolvent.Basic
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
public import Mathlib.MeasureTheory.Measure.ResolventTransform
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# The Stieltjes transform of a Hermitian matrix

For a Hermitian matrix `A` over `ℝ` or `ℂ` with eigenvalues `λ₁, …, λ_N`, the *spectral measure*
`ν_A = N⁻¹ ∑ᵢ δ_{λᵢ}` is `empiricalFiniteMeasure` of the eigenvalues.  It has Stieltjes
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
* `Matrix.IsHermitian.resolventTransform_eigenvalues_eq_trace_inv`: `S_A (z) = N⁻¹ tr (A - z)⁻¹`,
  from `Matrix.IsHermitian.trace_inv_sub_smul_one` of Tau Ceti.
* `Matrix.IsHermitian.resolventTransform_eigenvalues_eq_neg_logDeriv`:
  `S_A (z) = -N⁻¹ ∂_z log det (A - z)`.
* `Matrix.IsHermitian.tendsto_integral_mul_im_resolventTransform_eigenvalues`: the inversion
  `ν_A = π⁻¹ lim Im S_A (· + i ε)` against bounded continuous test functions.
* `Matrix.IsHermitian.trace_aeval`: `tr p (A) = ∑ᵢ p (λᵢ)`.
* `Matrix.IsHermitian.measurable_eigenvalues`: **the eigenvalues of a random Hermitian matrix are
  measurable** functions of its entries.
-/

@[expose] public section

open TauCeti.Probability

open MeasureTheory Complex Filter Topology Matrix
open scoped NNReal ENNReal

namespace MeasureTheory

/-- **The resolvent transform of an empirical measure** is the average of `(x_i - z)⁻¹`. -/
theorem resolventTransform_empiricalFiniteMeasure {ι : Type*} [Fintype ι] (x : ι → ℝ) (z : ℂ) :
    resolventTransform (A := ℂ) (empiricalFiniteMeasure x : Measure ℝ) z =
      (Fintype.card ι : ℂ)⁻¹ * ∑ i, ((x i : ℂ) - z)⁻¹ := by
  rw [resolventTransform_apply, integral_empiricalFiniteMeasure_of_measurableSingletonClass]
  simp only [Complex.resolvent_real_eq_inv, Complex.real_smul]
  simp

end MeasureTheory

namespace Matrix.IsHermitian

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- **The determinant is the product of the eigenvalues.** For a Hermitian matrix over `𝕜 = ℝ` or
`ℂ` and any `z : 𝕜`, `det (A - z) = ∏ᵢ (λᵢ - z)`. -/
theorem det_sub_smul_one_eq_prod {A : Matrix n n 𝕜} (hA : A.IsHermitian) (z : 𝕜) :
    (A - z • 1).det = ∏ i, ((hA.eigenvalues i : 𝕜) - z) := by
  simpa only [neg_smul, ← sub_eq_add_neg] using hA.det_add_smul_one (-z)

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
theorem resolventTransform_eigenvalues {A : Matrix n n 𝕜} (hA : A.IsHermitian) (z : ℂ) :
    resolventTransform (A := ℂ) (empiricalFiniteMeasure hA.eigenvalues : Measure ℝ) z =
      (Fintype.card n : ℂ)⁻¹ * ∑ i, (((hA.eigenvalues i : ℝ) : ℂ) - z)⁻¹ :=
  resolventTransform_empiricalFiniteMeasure _ z

/-- **`S_A (z) = N⁻¹ tr (A - z)⁻¹`**, the form of the Stieltjes transform used in random matrix
theory. -/
theorem resolventTransform_eigenvalues_eq_trace_inv {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ}
    (hz : z ∉ spectrum ℂ A) :
    resolventTransform (A := ℂ) (empiricalFiniteMeasure hA.eigenvalues : Measure ℝ) z =
      (Fintype.card n : ℂ)⁻¹ * (A - z • 1)⁻¹.trace := by
  rw [resolventTransform_eigenvalues, hA.trace_inv_sub_smul_one hz]
  rfl

/-- **`S_A (z) = -N⁻¹ ∂_z log det (A - z)`** for `z` outside the spectrum. -/
theorem resolventTransform_eigenvalues_eq_neg_logDeriv {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : z ∉ spectrum ℂ A) :
    resolventTransform (A := ℂ) (empiricalFiniteMeasure hA.eigenvalues : Measure ℝ) z =
      -(Fintype.card n : ℂ)⁻¹ * logDeriv (fun w : ℂ => (A - w • 1).det) z := by
  have hne (i : n) : ((hA.eigenvalues i : ℝ) : ℂ) - z ≠ 0 := sub_ne_zero.2 fun h =>
    hz (h ▸ hA.spectrum_eq_image_range ▸ Set.mem_image_of_mem _ (Set.mem_range_self i))
  have hfun : (fun w : ℂ => (A - w • 1).det) =
      fun w => ∏ i ∈ Finset.univ, (((hA.eigenvalues i : ℝ) : ℂ) - w) :=
    funext fun w => hA.det_sub_smul_one_eq_prod w
  rw [resolventTransform_eigenvalues, hfun, logDeriv_fun_prod (s := Finset.univ)
    (f := fun i w => ((hA.eigenvalues i : ℝ) : ℂ) - w) (x := z)
    (fun i _ => hne i) (fun i _ => by fun_prop)]
  have : ∀ i, logDeriv (fun w : ℂ => ((hA.eigenvalues i : ℝ) : ℂ) - w) z =
      -(((hA.eigenvalues i : ℝ) : ℂ) - z)⁻¹ := fun i => by
    rw [logDeriv_apply, deriv_const_sub]
    simp [div_eq_mul_inv]
  simp only [this, Finset.sum_neg_distrib, mul_neg, neg_mul, neg_neg]

/-- **Inversion of the Stieltjes transform for a matrix**, `ν_A = π⁻¹ lim_{ε → 0} Im S_A (· + i ε)`
against bounded continuous test functions `f` with values in a Banach space (for instance `ℝ` or
`ℂ`): the limit is the average of `f` over the eigenvalues. -/
theorem tendsto_integral_mul_im_resolventTransform_eigenvalues
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) {f : ℝ → E} (hf : Continuous f)
    {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    Tendsto (fun ε : ℝ≥0 => ∫ l : ℝ, (Real.pi⁻¹ *
        (resolventTransform (A := ℂ) (empiricalFiniteMeasure hA.eigenvalues : Measure ℝ)
            ((l : ℂ) + ε * I)).im) •
          f l)
      (𝓝[≠] 0) (𝓝 ((Fintype.card n : ℝ)⁻¹ • ∑ i, f (hA.eigenvalues i))) := by
  simpa [-empiricalFiniteMeasure_toMeasure,
      integral_empiricalFiniteMeasure_of_measurableSingletonClass] using
    tendsto_integral_mul_im_resolventTransform (ν :=
        (empiricalFiniteMeasure hA.eigenvalues : Measure ℝ)) hf hC

/-- **The trace of a polynomial in a Hermitian matrix** is the sum of its values at the
eigenvalues. -/
theorem trace_aeval {A : Matrix n n 𝕜} (hA : A.IsHermitian) (p : Polynomial ℝ) :
    (Polynomial.aeval A p).trace = ∑ i, ((p.eval (hA.eigenvalues i) : ℝ) : 𝕜) := by
  have hU : star (hA.eigenvectorUnitary : Matrix n n 𝕜) *
      (hA.eigenvectorUnitary : Matrix n n 𝕜) = 1 :=
    Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.property
  have hpow : ∀ k : ℕ, (A ^ k).trace = ∑ i, ((hA.eigenvalues i : ℝ) : 𝕜) ^ k := fun k => by
    have h : A ^ k = Unitary.conjStarAlgAut 𝕜 _ hA.eigenvectorUnitary
        (diagonal (RCLike.ofReal ∘ hA.eigenvalues) ^ k) := by
      rw [map_pow, ← hA.spectral_theorem]
    rw [h, Unitary.conjStarAlgAut_apply, trace_mul_cycle]
    simp only [hU, one_mul, diagonal_pow, trace_diagonal]
    rfl
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, trace_add, hp, hq, Polynomial.eval_add, Finset.sum_add_distrib]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def, trace_smul, hpow]
    simp only [Polynomial.eval_monomial, map_mul, map_pow, ← Finset.mul_sum,
      RCLike.real_smul_eq_coe_mul]

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {A : Ω → Matrix n n 𝕜}

/-- **The sorted eigenvalues of a random Hermitian matrix are measurable**, because the sorted
eigenvalues are measurable on the set of Hermitian matrices (`Matrix.measurable_eigenvalues₀`). -/
theorem measurable_eigenvalues₀ (hA : ∀ ω, (A ω).IsHermitian)
    (hm : ∀ i j, Measurable fun ω => A ω i j) (k : Fin (Fintype.card n)) :
    Measurable fun ω => (hA ω).eigenvalues₀ k := by
  have hAm : Measurable fun ω => (⟨A ω, hA ω⟩ : {B : Matrix n n 𝕜 // B.IsHermitian}) :=
    Measurable.subtype_mk (measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => hm i j)
  have h := Matrix.measurable_eigenvalues₀.comp hAm
  exact measurable_pi_iff.1 h k

/-- **The eigenvalues of a random Hermitian matrix are measurable.** Consequently so are the
linear statistics `∑ᵢ f (λᵢ)` of every measurable `f`, and the spectral measure. -/
theorem measurable_eigenvalues (hA : ∀ ω, (A ω).IsHermitian)
    (hm : ∀ i j, Measurable fun ω => A ω i j) (i : n) :
    Measurable fun ω => (hA ω).eigenvalues i :=
  measurable_eigenvalues₀ hA hm _

end Measurability

end Matrix.IsHermitian
