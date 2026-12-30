/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.Optimization.NTK.Initialization.GaussianMatrixAlgebra
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.QuadraticFormMoments
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.QuadraticFormVariance
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Matrix.GaussianMatrix
import LeanMachineLearning.Optimization.NTK.Foundations.MatrixUtil
import TauCeti.Data.ENNReal.Holder

/-!
# Second Moment of Gaussian Quadratic Forms

Variance of the Gaussian trace form `∑ᵢⱼ Bᵢⱼ (W A Wᵀ)ᵢⱼ` and of its rank-one case, the bilinear
quadratic form `u ⬝ᵥ (W A Wᵀ) v` (`B = u vᵀ`), under `W ~ 𝒩(0,1)^{n×p}`,
which is the fluctuation estimate behind the backward-concentration step of the deep NTK
(`G_k ≈ G_{k+1} · Φ'_k`).

1. **Transport** (`map_gaussianInit_toLp_uncurry`): the entries of `W ~ 𝒩(0,1)^{n×p}`, viewed
   as a vector indexed by `Fin n × Fin p`, are a standard Gaussian vector (`stdGaussian`).
2. **Isserlis for quadratic forms** (`integral_quadForm_sq_stdGaussian`): for `z ~ 𝒩(0, I)` and
   any matrix `C`, `E[(zᵀ C z)²] = (tr C)² + tr(C²) + ‖C‖_F²`. It is the
   variance `ProbabilityTheory.variance_quadForm_pi_gaussianReal` plus the square of the mean.
3. **Trace form** (`integral_traceForm_sq_gaussianInit`): with `C = B ⊗ A`,
   `E[(∑ᵢⱼ Bᵢⱼ (W A Wᵀ)ᵢⱼ)²] = (tr B tr A)² + tr(B²) tr(A²) + ‖B‖_F² ‖A‖_F²`, hence the Chebyshev
   bound `P(|∑ᵢⱼ Bᵢⱼ (W A Wᵀ)ᵢⱼ - tr B tr A| ≥ ε) ≤ 2 ‖B‖_F² ‖A‖_F² / ε²`
   (`gaussianInit_traceForm_chebyshev`). The weight `B = Gram matrix` gives `‖W K‖_F²`-type
   statistics, whose mean `tr B tr A` is a sum over `tr A` independent rows.
4. **Bilinear form** (`integral_quadForm_sq_gaussianInit`, `gaussianInit_quadForm_chebyshev`): the
   rank-one weight `B = u vᵀ` gives
   `E[(u ⬝ᵥ W A Wᵀ v)²] = ((u ⬝ᵥ v) tr A)² + (u ⬝ᵥ v)² tr(A²) + ‖u‖² ‖v‖² ‖A‖_F²` and
   `P(|u ⬝ᵥ W A Wᵀ v - (u ⬝ᵥ v) tr A| ≥ ε) ≤ 2 ‖u‖² ‖v‖² ‖A‖_F² / ε²`.
-/

@[expose]
public section

open scoped Matrix ENNReal
open MeasureTheory ProbabilityTheory Matrix

namespace NTK

/-! ### Transport of `𝒩(0,1)^{n×p}` to a standard Gaussian vector -/

/-- The entries of a matrix `W`, viewed as a Euclidean vector indexed by pairs `(i, k)`, are
`WithLp.toLp 2 (Function.uncurry W)`; this map is measurable. -/
lemma measurable_toLp_uncurry (n p : ℕ) :
    Measurable (fun W : Fin n → Fin p → ℝ =>
      (WithLp.toLp 2 (Function.uncurry W) : EuclideanSpace ℝ (Fin n × Fin p))) :=
  (PiLp.continuous_toLp 2 _).measurable.comp measurable_uncurry

/-- Currying the rows of a standard Gaussian matrix into one `Fin n × Fin p`-indexed family pushes
`𝒩(0,1)^{n×p}` forward to the product measure over index pairs. -/
lemma map_gaussianInit_pairIndex (n p : ℕ) :
    (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin p => gaussianReal 0 1).map (fun W : Fin n →
        Fin p → ℝ => Function.uncurry W) =
      Measure.pi (fun _ : Fin n × Fin p => gaussianReal 0 1) := by
  exact (measurePreserving_curry_symm (ι := Fin n) (κ := Fin p)
    (fun _ _ => gaussianReal 0 1)).map_eq

/-- The entries of `W ~ 𝒩(0,1)^{n×p}` form a standard Gaussian vector on `ℝ^{n × p}`. -/
lemma map_gaussianInit_toLp_uncurry (n p : ℕ) :
    (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin p => gaussianReal 0 1).map (fun W : Fin n →
        Fin p → ℝ =>
      (WithLp.toLp 2 (Function.uncurry W) : EuclideanSpace ℝ (Fin n × Fin p))) =
      stdGaussian (EuclideanSpace ℝ (Fin n × Fin p)) := by
  rw [← map_pi_eq_stdGaussian, ← map_gaussianInit_pairIndex, Measure.map_map (by fun_prop)
    (by fun_prop)]
  rfl

/-! ### Isserlis for quadratic forms of a standard Gaussian vector -/

section stdGaussian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A single coordinate of a standard Gaussian vector in `EuclideanSpace` has finite moments of
every finite order. -/
lemma memLp_coord_stdGaussian (a : ι) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (fun z : EuclideanSpace ℝ ι => z a) p (stdGaussian (EuclideanSpace ℝ ι)) :=
  IsGaussian.memLp_dual _ (EuclideanSpace.proj a) p hp

omit [DecidableEq ι] in
/-- A product of two Gaussian coordinates is square integrable. -/
lemma memLp_coord_mul_stdGaussian (a b : ι) :
    MemLp (fun z : EuclideanSpace ℝ ι => z a * z b) 2 (stdGaussian (EuclideanSpace ℝ ι)) := by
  have h4 : ∀ x : ι, MemLp (fun z : EuclideanSpace ℝ ι => z x) 4
      (stdGaussian (EuclideanSpace ℝ ι)) := fun x => memLp_coord_stdGaussian x 4 (by simp)
  exact MemLp.mul (r := 2) (h4 a) (h4 b)

omit [DecidableEq ι] in
/-- A product of four Gaussian coordinates is integrable. -/
lemma integrable_coord_four (a b c d : ι) :
    Integrable (fun z : EuclideanSpace ℝ ι => z a * z b * z c * z d)
      (stdGaussian (EuclideanSpace ℝ ι)) := by
  have := (memLp_coord_mul_stdGaussian a b).integrable_mul (memLp_coord_mul_stdGaussian c d)
  convert this using 1
  funext z; simp [mul_assoc]

/-- Fourth moment of four standard Gaussian coordinates (Isserlis with `K = 1`), from the
four-point function of independent centred unit-variance coordinates. -/
lemma integral_coord_four (a b c d : ι) :
    ∫ z : EuclideanSpace ℝ ι, z a * z b * z c * z d ∂(stdGaussian (EuclideanSpace ℝ ι)) =
      (if a = b then 1 else 0) * (if c = d then 1 else 0) +
        (if a = c then 1 else 0) * (if b = d then 1 else 0) +
          (if a = d then 1 else 0) * (if b = c then 1 else 0) := by
  rw [← map_pi_eq_stdGaussian, integral_map (by fun_prop) (by fun_prop)]
  have h := integral_mul_four_eval_pi (ν := fun _ : ι => gaussianReal 0 1)
    (fun _ => by simp) (fun _ => integral_sq_gaussianReal_zero_one) a b c d
  rw [integral_pow_four_gaussianReal_zero_one, sub_self, zero_mul, add_zero] at h
  simp only [ite_and] at h
  rw [h]
  split_ifs <;> norm_num

omit [DecidableEq ι] in
/-- **Second moment of a Gaussian quadratic form.** For `z ~ 𝒩(0, I)` and any matrix `C`,
`E[(zᵀ C z)²] = (tr C)² + tr(C²) + ∑_{ab} C_{ab}²`, so `Var(zᵀ C z) = tr(C²) + ‖C‖_F²`.
It is the square of the mean plus the variance, `variance_quadForm_pi_gaussianReal`. -/
theorem integral_quadForm_sq_stdGaussian (C : Matrix ι ι ℝ) :
    ∫ z : EuclideanSpace ℝ ι, (∑ a, ∑ b, C a b * (z a * z b)) ^ 2
        ∂(stdGaussian (EuclideanSpace ℝ ι)) =
      C.trace ^ 2 + ∑ a, ∑ b, C a b * C b a + ∑ a, ∑ b, C a b ^ 2 := by
  classical
  have hq (x : ι → ℝ) : ∑ a, ∑ b, C a b * (x a * x b) = x ⬝ᵥ C *ᵥ x := by
    simp only [dotProduct, mulVec, Finset.mul_sum, mul_left_comm]
  have hmem : MemLp (fun x : ι → ℝ => x ⬝ᵥ C *ᵥ x) 2 (Measure.pi fun _ => gaussianReal 0 1) := by
    have h4 (i : ι) : MemLp (fun x : ι → ℝ => x i) 4 (Measure.pi fun _ => gaussianReal 0 1) :=
      memLp_eval_pi i (memLp_id_gaussianReal 4)
    simp only [← hq]
    exact memLp_finsetSum _ fun a _ => memLp_finsetSum _ fun b _ =>
      ((h4 a).fun_mul (h4 b)).const_mul _
  have hV := variance_eq_sub hmem
  rw [variance_quadForm_pi_gaussianReal, integral_quadForm_pi_gaussianReal] at hV
  have hF : (open scoped Matrix.Norms.Frobenius in ‖C + Cᵀ‖) ^ 2 / 2 =
      ∑ a, ∑ b, C a b * C b a + ∑ a, ∑ b, C a b ^ 2 := by
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
    have hswap : ∑ a, ∑ b, C b a ^ 2 = ∑ a, ∑ b, C a b ^ 2 := Finset.sum_comm
    have he (a b : ι) : (C + Cᵀ) a b = C a b + C b a := rfl
    simp only [he, Real.norm_eq_abs, Real.rpow_two, sq_abs, add_sq, Finset.sum_add_distrib, hswap,
      mul_assoc, ← Finset.mul_sum]
    ring
  rw [hF] at hV
  rw [← map_pi_eq_stdGaussian, integral_map (by fun_prop) (by fun_prop)]
  simp only [hq]
  exact (eq_add_of_sub_eq' hV.symm).trans (add_assoc _ _ _).symm

end stdGaussian

/-! ### The matrix trace form `∑ᵢⱼ Bᵢⱼ (W A Wᵀ)ᵢⱼ` -/

/-- The trace form `∑ᵢⱼ Bᵢⱼ (W A Wᵀ)ᵢⱼ` as a quadratic form in the entries of `W`. -/
lemma traceForm_eq_sum_coord (n p : ℕ) (B : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) (W : Fin n → Fin p → ℝ) :
    ∑ i, ∑ j, B i j * ((Matrix.of W * A * (Matrix.of W)ᵀ) i j) =
      ∑ x : Fin n × Fin p, ∑ y : Fin n × Fin p,
        (B x.1 y.1 * A x.2 y.2) * (Function.uncurry W x * Function.uncurry W y) := by
  simp only [Function.uncurry, Fintype.sum_prod_type, Matrix.mul_apply, Matrix.of_apply,
    Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_comm), Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => ?_
  ring


/-- **Mean of the Gaussian trace form.** `E ∑ᵢⱼ Bᵢⱼ (W A Wᵀ)ᵢⱼ = tr B · tr A`. -/
theorem integral_traceForm_gaussianInit (n p : ℕ) (B : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) :
    ∫ W : Fin n → Fin p → ℝ, ∑ i, ∑ j, B i j * ((Matrix.of W * A * (Matrix.of W)ᵀ) i j)
        ∂(Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin p => gaussianReal 0 1) =
      B.trace * A.trace := by
  set C : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ :=
    Matrix.of fun x y => B x.1 y.1 * A x.2 y.2 with hC
  simp_rw [traceForm_eq_sum_coord]
  have h := integral_quadForm_eq_trace_pi (ν := fun _ : Fin n × Fin p => gaussianReal 0 1)
    (fun _ => by simp) (fun _ => integral_sq_gaussianReal_zero_one)
    (fun _ => memLp_id_gaussianReal' 2 (by simp)) C
  rw [← map_gaussianInit_pairIndex,
    integral_map measurable_uncurry.aemeasurable (by fun_prop)] at h
  refine h.trans ?_
  simp only [hC, Matrix.trace, Matrix.diag, Matrix.of_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum]

/-- **Second moment of the Gaussian trace form.**
`E[(∑ᵢⱼ Bᵢⱼ (W A Wᵀ)ᵢⱼ)²] = (tr B tr A)² + (∑ Bᵢⱼ Bⱼᵢ)(∑ Aₖₗ Aₗₖ) + ‖B‖_F² ‖A‖_F²`. -/
theorem integral_traceForm_sq_gaussianInit (n p : ℕ) (B : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) :
    ∫ W : Fin n → Fin p → ℝ, (∑ i, ∑ j, B i j * ((Matrix.of W * A * (Matrix.of W)ᵀ) i j)) ^ 2
        ∂(Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin p => gaussianReal 0 1) =
      (B.trace * A.trace) ^ 2 + (∑ i, ∑ j, B i j * B j i) * ∑ k, ∑ l, A k l * A l k +
        (∑ i, ∑ j, B i j ^ 2) * ∑ k, ∑ l, A k l ^ 2 := by
  set C : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ :=
    Matrix.of fun x y => B x.1 y.1 * A x.2 y.2 with hC
  have hq : ∀ W : Fin n → Fin p → ℝ,
      (∑ i, ∑ j, B i j * ((Matrix.of W * A * (Matrix.of W)ᵀ) i j)) ^ 2 =
      (fun z : EuclideanSpace ℝ (Fin n × Fin p) => (∑ a, ∑ b, C a b * (z a * z b)) ^ 2)
        (WithLp.toLp 2 (Function.uncurry W) : EuclideanSpace ℝ (Fin n × Fin p)) := by
    intro W
    rw [traceForm_eq_sum_coord]
    simp [hC]
  simp_rw [hq]
  rw [← integral_map (measurable_toLp_uncurry n p).aemeasurable
    (by fun_prop : Measurable fun z : EuclideanSpace ℝ (Fin n × Fin p) =>
      (∑ a, ∑ b, C a b * (z a * z b)) ^ 2).aestronglyMeasurable,
    map_gaussianInit_toLp_uncurry, integral_quadForm_sq_stdGaussian]
  have htr : C.trace = B.trace * A.trace := by
    simp only [hC, Matrix.trace, Matrix.diag, Matrix.of_apply, Fintype.sum_prod_type,
      Finset.sum_mul_sum]
  have hF : ∑ a, ∑ b, C a b ^ 2 = (∑ i, ∑ j, B i j ^ 2) * ∑ k, ∑ l, A k l ^ 2 := by
    have h1 := sum_prod_prod_mul (fun i j : Fin n => B i j ^ 2) (fun k l : Fin p => A k l ^ 2)
    simp only [hC, Matrix.of_apply, mul_pow]
    exact h1
  have hS : ∑ a, ∑ b, C a b * C b a = (∑ i, ∑ j, B i j * B j i) * ∑ k, ∑ l, A k l * A l k := by
    have h1 := sum_prod_prod_mul (fun i j : Fin n => B i j * B j i)
      (fun k l : Fin p => A k l * A l k)
    refine Eq.trans ?_ h1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [hC, Matrix.of_apply]
    ring
  rw [htr, hF, hS]

/-- The Gaussian trace form is square integrable. -/
theorem memLp_traceForm_gaussianInit (n p : ℕ) (B : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) :
    MemLp (fun W : Fin n → Fin p → ℝ =>
      ∑ i, ∑ j, B i j * ((Matrix.of W * A * (Matrix.of W)ᵀ) i j)) 2
      (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin p => gaussianReal 0 1) := by
  have hz : MemLp (fun z : EuclideanSpace ℝ (Fin n × Fin p) =>
      ∑ x : Fin n × Fin p, ∑ y : Fin n × Fin p,
        (B x.1 y.1 * A x.2 y.2) * (z x * z y)) 2
      (stdGaussian (EuclideanSpace ℝ (Fin n × Fin p))) := by
    refine memLp_finsetSum _ fun x _ => memLp_finsetSum _ fun y _ => ?_
    exact (memLp_coord_mul_stdGaussian x y).const_mul _
  rw [← map_gaussianInit_toLp_uncurry] at hz
  have := hz.comp_of_map (measurable_toLp_uncurry n p).aemeasurable
  convert this using 1
  funext W
  exact traceForm_eq_sum_coord n p B A W

/-- **Chebyshev bound for the Gaussian trace form.** For `W ~ 𝒩(0,1)^{n×p}`,
`P(|∑ᵢⱼ Bᵢⱼ (W A Wᵀ)ᵢⱼ - tr B tr A| ≥ ε) ≤ 2 ‖B‖_F² ‖A‖_F² / ε²`. -/
theorem gaussianInit_traceForm_chebyshev (n p : ℕ) (B : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin p => gaussianReal 0 1)
      {W | ε ≤ |∑ i, ∑ j, B i j * ((Matrix.of W * A * (Matrix.of W)ᵀ) i j) -
        B.trace * A.trace|} ≤
      ENNReal.ofReal (2 * (∑ i, ∑ j, B i j ^ 2) * (∑ k, ∑ l, A k l ^ 2) / ε ^ 2) := by
  have hmem := memLp_traceForm_gaussianInit n p B A
  have hmean := integral_traceForm_gaussianInit n p B A
  have h := meas_ge_le_variance_div_sq hmem hε
  simp only [hmean] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg ε)
  rw [variance_eq_sub hmem]
  simp only [Pi.pow_apply]
  rw [integral_traceForm_sq_gaussianInit, hmean]
  have hFA : 0 ≤ ∑ k, ∑ l, A k l ^ 2 :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg _
  have hFB : 0 ≤ ∑ i, ∑ j, B i j ^ 2 :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg _
  have hSA := abs_sum_mul_transpose_le_frobSq A
  have hSB := abs_sum_mul_transpose_le_frobSq B
  have hprod : (∑ i, ∑ j, B i j * B j i) * (∑ k, ∑ l, A k l * A l k) ≤
      (∑ i, ∑ j, B i j ^ 2) * ∑ k, ∑ l, A k l ^ 2 :=
    (le_abs_self _).trans (by
      exact abs_mul_le_mul_of_abs_le hSB hSA)
  nlinarith

/-! ### The bilinear quadratic form `u ⬝ᵥ (W A Wᵀ) v` -/

/-- The sums of squares and of transposed products of the rank-one weight `u vᵀ`. -/
lemma sum_sq_vecMulVec {n : ℕ} (u v : Fin n → ℝ) :
    ∑ i, ∑ j, Matrix.vecMulVec u v i j ^ 2 = (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  simp only [vecMulVec_apply, dotProduct, sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma sum_mul_transpose_vecMulVec {n : ℕ} (u v : Fin n → ℝ) :
    ∑ i, ∑ j, Matrix.vecMulVec u v i j * Matrix.vecMulVec u v j i = (u ⬝ᵥ v) ^ 2 := by
  simp only [vecMulVec_apply, dotProduct, sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Second moment of the bilinear Gaussian quadratic form.**
`E[(u ⬝ᵥ W A Wᵀ v)²] = ((u ⬝ᵥ v) tr A)² + (u ⬝ᵥ v)² tr(A²) + ‖u‖² ‖v‖² ‖A‖_F²`. -/
theorem integral_quadForm_sq_gaussianInit (n p : ℕ) (u v : Fin n → ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) :
    ∫ W : Fin n → Fin p → ℝ, (u ⬝ᵥ (((Matrix.of W) * A * (Matrix.of W)ᵀ) *ᵥ v)) ^ 2
        ∂(Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin p => gaussianReal 0 1) =
      ((u ⬝ᵥ v) * A.trace) ^ 2 + (u ⬝ᵥ v) ^ 2 * ∑ k, ∑ l, A k l * A l k +
        (u ⬝ᵥ u) * (v ⬝ᵥ v) * ∑ k, ∑ l, A k l ^ 2 := by
  have h := integral_traceForm_sq_gaussianInit n p (Matrix.vecMulVec u v) A
  simp only [sum_sq_vecMulVec, sum_mul_transpose_vecMulVec, trace_vecMulVec] at h
  simp only [dotProduct_mulVec_eq_sum_vecMulVec u v]
  convert h using 1

/-- The bilinear Gaussian quadratic form is square integrable. -/
theorem memLp_quadForm_gaussianInit (n p : ℕ) (u v : Fin n → ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) :
    MemLp (fun W : Fin n → Fin p → ℝ => u ⬝ᵥ (((Matrix.of W) * A * (Matrix.of W)ᵀ) *ᵥ v)) 2
      (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin p => gaussianReal 0 1) := by
  simpa only [dotProduct_mulVec_eq_sum_vecMulVec u v] using
    memLp_traceForm_gaussianInit n p (Matrix.vecMulVec u v) A

/-- **Chebyshev bound for the bilinear Gaussian quadratic form.** For `W ~ 𝒩(0,1)^{n×p}`,
`P(|u ⬝ᵥ W A Wᵀ v - (u ⬝ᵥ v) tr A| ≥ ε) ≤ 2 ‖u‖² ‖v‖² ‖A‖_F² / ε²`.
With `A = D` diagonal and the normalization `n⁻²`, the right side is `O(n⁻¹)` when `n⁻¹‖u‖²`,
`n⁻¹‖v‖²` and `n⁻¹ ‖D‖_F²` stay bounded. -/
theorem gaussianInit_quadForm_chebyshev (n p : ℕ) (u v : Fin n → ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin p => gaussianReal 0 1)
      {W | ε ≤ |u ⬝ᵥ (((Matrix.of W) * A * (Matrix.of W)ᵀ) *ᵥ v) - (u ⬝ᵥ v) * A.trace|} ≤
      ENNReal.ofReal (2 * (u ⬝ᵥ u) * (v ⬝ᵥ v) * (∑ k, ∑ l, A k l ^ 2) / ε ^ 2) := by
  have h := gaussianInit_traceForm_chebyshev n p (Matrix.vecMulVec u v) A hε
  simp only [sum_sq_vecMulVec, trace_vecMulVec] at h
  simp only [dotProduct_mulVec_eq_sum_vecMulVec u v]
  convert h using 3
  ring

end NTK

end
