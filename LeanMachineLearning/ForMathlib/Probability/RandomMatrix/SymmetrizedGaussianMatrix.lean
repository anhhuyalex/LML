/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.SemicircleConvergence
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.ExpSq
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Semicircle.LocationScale
public import TauCeti.Probability.Process.EmpiricalMeasure
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.StieltjesTransform
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Empirical
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# The semicircle law for a symmetrized Gaussian matrix

Let `G` be a square matrix of size `N` with independent standard Gaussian entries. The entries of
`(G + Gᵀ) / √2` on and above the diagonal are independent centered Gaussian variables, with variance
`1` off the diagonal and `2` on it. So the semicircle law for independent entries applies to
`(G + Gᵀ) / √(2 N)` (Zdeborová–Krzakala, Section 3.3).
-/

@[expose] public section

open TauCeti.Probability

open Complex Filter Matrix MeasureTheory Topology

/-- **The inner products of the vectors `e_(i, j) + e_(j, i)`:** two of them are orthogonal unless
the unordered pairs are equal, and the square of the norm is `2` for `i ≠ j` and `4` for `i = j`. -/
theorem Matrix.single_add_single_swap_dotProduct {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Semiring R] (i j k l : ι) :
    (Pi.single (i, j) 1 + Pi.single (j, i) 1 : ι × ι → R) ⬝ᵥ
        (Pi.single (k, l) 1 + Pi.single (l, k) 1) =
      if s(i, j) = s(k, l) then if i = j then 4 else 2 else 0 := by
  simp only [add_dotProduct, dotProduct_add, single_dotProduct, one_mul, Pi.single_apply,
    Prod.mk.injEq, Sym2.eq_iff]
  by_cases h1 : i = k ∧ j = l
  · obtain ⟨rfl, rfl⟩ := h1
    by_cases h2 : i = j
    · subst h2; norm_num
    · simp [h2, Ne.symm h2, one_add_one_eq_two]
  · by_cases h2 : i = l ∧ j = k
    · obtain ⟨rfl, rfl⟩ := h2
      have h3 : i ≠ j := fun h => h1 ⟨h, h.symm⟩
      simp [h3, h3.symm, one_add_one_eq_two]
    · simp [h1, h2, and_comm (a := j = _)]

namespace ProbabilityTheory

/-- The entries `(g i j + g j i) / √2`, `i ≤ j`, of the symmetrized Gaussian array are independent,
with variance `1` off the diagonal and `2` on it. -/
theorem map_symmetrize_pi_gaussianReal {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (Measure.pi fun _ : ι × ι => gaussianReal 0 1).map (fun g (e : Sym2 ι) =>
        e.lift ⟨fun i j => (√2)⁻¹ * (g (i, j) + g (j, i)), fun i j => by simp only [add_comm]⟩) =
      Measure.pi fun e : Sym2 ι => gaussianReal 0 (if e.IsDiag then 2 else 1) := by
  let a : Sym2 ι → ι × ι → ℝ := fun e => e.lift
    ⟨fun i j => (√2)⁻¹ • (Pi.single (i, j) 1 + Pi.single (j, i) 1),
      fun i j => by simp only [add_comm]⟩
  have hX : (fun (g : ι × ι → ℝ) (e : Sym2 ι) => e.lift
      ⟨fun i j => (√2)⁻¹ * (g (i, j) + g (j, i)), fun i j => by simp only [add_comm]⟩) =
      fun g e => a e ⬝ᵥ g := by
    ext g e
    induction e with | _ i j => simp [a, add_dotProduct, mul_add]
  have h2 : (√2)⁻¹ * (√2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hdot : ∀ e e', a e ⬝ᵥ a e' = if e = e' then (if e.IsDiag then 2 else 1) else 0 := by
    intro e e'
    induction e with | _ i j =>
    induction e' with | _ k l =>
    simp only [a, Sym2.lift_mk, smul_dotProduct, dotProduct_smul, single_add_single_swap_dotProduct,
      smul_smul, h2, Sym2.mk_isDiag_iff]
    split_ifs <;> norm_num
  have hG := hasGaussianLaw_dotProduct_family a
  have hcov : ∀ e e', cov[fun g => a e ⬝ᵥ g, fun g => a e' ⬝ᵥ g;
      Measure.pi fun _ : ι × ι => gaussianReal 0 1] = a e ⬝ᵥ a e' := fun e e' => by
    rw [covariance_eq_sub (memLp_dotProduct_pi_gaussianReal _) (memLp_dotProduct_pi_gaussianReal _),
      integral_dotProduct_pi_gaussianReal, zero_mul, sub_zero]
    exact integral_dotProduct_mul_dotProduct_pi_gaussianReal _ _
  have hind := hG.iIndepFun_of_covariance_eq_zero fun e e' h => by rw [hcov, hdot, ite_eq_right h]
  rw [hX, (iIndepFun_iff_map_fun_eq_pi_map fun e => by fun_prop).1 hind]
  congr 1
  ext1 e
  rw [map_dotProduct_pi_gaussianReal, hdot, ite_eq_left rfl]
  split_ifs <;> norm_num

/-- The matrix `c (G + Gᵀ)` is Hermitian, for real `c` and `G`. -/
theorem isHermitian_of_mul_add_swap {ι : Type*} (c : ℝ) (g : ι × ι → ℝ) :
    (Matrix.of fun i j => ((c * (g (i, j) + g (j, i)) : ℝ) : ℂ)).IsHermitian :=
  IsHermitian.ext fun i j => by simp [add_comm]

/-- Equal Hermitian matrices have the same spectral measure. -/
private theorem empiricalFiniteMeasure_eigenvalues_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    empiricalFiniteMeasure hA.eigenvalues = empiricalFiniteMeasure hB.eigenvalues := by
  subst h
  rfl

/-- **The semicircle law for the Wigner matrix of Gaussian type**, `A = (G + Gᵀ) / √(2N)` with
independent standard Gaussian entries of `G`. -/
theorem tendsto_integral_norm_integral_eigenvalues_symmetrize_sub_semicircle
    {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    Tendsto (fun N : ℕ => ∫ g : Fin N × Fin N → ℝ,
        ‖∫ t,
            f t ∂(empiricalFiniteMeasure (isHermitian_of_mul_add_swap
                (√(2 * N))⁻¹ g).eigenvalues : Measure ℝ) -
          ∫ t, f t ∂semicircleReal 0 1‖
      ∂(Measure.pi fun _ => gaussianReal 0 1)) atTop (𝓝 0) := by
  have h := tendsto_integral_norm_integral_eigenvalues_sub_semicircle (l := atTop)
    (n := fun N : ℕ => Fin N) (ν := fun N e => gaussianReal 0 (if e.IsDiag then 2 else 1))
    (by simp only [Fintype.card_fin]; exact tendsto_id)
    (fun N e he => by simp [integral_id_gaussianReal])
    (fun N e he => by simpa [he] using integral_sq_gaussianReal_zero_one)
    (fun N e _ => memLp_id_gaussianReal 4) le_rfl
    (fun N e he => by
      rw [ite_eq_right he, add_zero]
      exact (integral_pow_four_gaussianReal_zero_one).le)
    (fun N i => memLp_id_gaussianReal 2) (τ := 2)
    (fun N i => by
      have := variance_id_gaussianReal (μ := 0) (v := 2)
      rw [variance_eq_sub (memLp_id_gaussianReal 2)] at this
      simpa using this.le) hf hC
  refine h.congr fun N => ?_
  have hmeas : Measurable fun (g : Fin N × Fin N → ℝ) (e : Sym2 (Fin N)) =>
      e.lift ⟨fun i j => (√2)⁻¹ * (g (i, j) + g (j, i)), fun i j => by simp only [add_comm]⟩ :=
    Measurable.of_eval fun e => by
      induction e with | _ i j =>
      simp only [Sym2.lift_mk]
      fun_prop
  have hW : ∀ x : Sym2 (Fin N) → ℝ, (Matrix.of fun i j =>
      (((√(Fintype.card (Fin N)))⁻¹ * x s(i, j) : ℝ) : ℂ)).IsHermitian := fun x =>
    isHermitian_of_sym2 (fun e => (((√(Fintype.card (Fin N)))⁻¹ * x e : ℝ) : ℂ))
      fun _ => conj_ofReal _
  have hμ : Measurable fun x : Sym2 (Fin N) → ℝ => (empiricalFiniteMeasure
      (hW x).eigenvalues : Measure ℝ) :=
    measurable_coe_empiricalFiniteMeasure.comp (Measurable.of_eval <|
      Matrix.IsHermitian.measurable_eigenvalues hW fun i j => by
        simp only [Matrix.of_apply]
        fun_prop)
  have hs : StronglyMeasurable fun x : Sym2 (Fin N) → ℝ =>
      ‖∫ t, f t ∂(empiricalFiniteMeasure (hW x).eigenvalues : Measure ℝ) -
        ∫ t, f t ∂semicircleReal 0 1‖ :=
    ((hf.stronglyMeasurable.integral_kernel (κ := ⟨_, hμ⟩)).sub stronglyMeasurable_const).norm
  rw [← map_symmetrize_pi_gaussianReal]
  refine (integral_map hmeas.aemeasurable hs.aestronglyMeasurable).trans ?_
  refine integral_congr_ae (.of_forall fun g => ?_)
  have hM : (Matrix.of fun i j : Fin N => (((√(Fintype.card (Fin N)))⁻¹ *
      (s(i, j)).lift ⟨fun i j => (√2)⁻¹ * (g (i, j) + g (j, i)), fun i j => by
        simp only [add_comm]⟩ : ℝ) : ℂ)) =
      Matrix.of fun i j : Fin N => (((√(2 * N))⁻¹ * (g (i, j) + g (j, i)) : ℝ) : ℂ) := by
    ext i j
    simp only [Matrix.of_apply, Sym2.lift_mk, Fintype.card_fin, Real.sqrt_mul zero_le_two, mul_inv]
    congr 1
    ring
  exact congrArg (fun μ : FiniteMeasure ℝ => ‖∫ t, f t ∂(μ : Measure ℝ) -
    ∫ t, f t ∂semicircleReal 0 1‖) (empiricalFiniteMeasure_eigenvalues_congr hM _ _)

end ProbabilityTheory
