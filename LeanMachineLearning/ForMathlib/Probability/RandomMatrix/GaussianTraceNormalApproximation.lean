/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.TraceNormalApproximation
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Matrix.GaussianMatrixNormMoment
public import Mathlib.Analysis.CStarAlgebra.Matrix
import LeanMachineLearning.ForMathlib.Analysis.Matrix.FrobeniusOperatorNorm
import TauCeti.Algebra.Polynomial.Eval.Sign
import TauCeti.Analysis.Matrix.Frobenius
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Normed.Module.RademacherSum.Kahane
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Normal approximation of eigenvalue statistics of Gaussian matrices

Let `X = A Z` be an `N × N` random matrix which is a linear function of a standard Gaussian vector
`Z`, with `‖A x‖_F ≤ K ‖x‖` for the Hilbert–Schmidt norm. For a real polynomial `p`, the law of the
standardized random variable `Re tr p(X)` is close to `N(0, 1)` in the Wasserstein distance.

If the entries of `X` have variances of order `1 / N`, then `K` is of order `1 / √N`, and the
distance is of order `1 / (N V)`, where `V` is the variance of `Re tr p(X)`. The entries may be
dependent. In particular the theorem applies to symmetric and to Hermitian matrices.

## Main results

* `ProbabilityTheory.integral_l2_opNorm_apply_stdGaussian_le`: `E ‖A Z‖ ≤ 36 K √N`.
* `ProbabilityTheory.wassersteinEDist_map_standardize_re_trace_aeval_le`: the normal approximation.
* `ProbabilityTheory.wassersteinEDist_map_standardize_re_trace_aeval_pi_le`: the same bound, of
  order `1 / (N V)`, for `‖A x‖_F ≤ S ‖x‖ / √N` and independent standard Gaussian coordinates.
* `ProbabilityTheory.exists_wassersteinEDist_map_standardize_re_trace_aeval_pi_le`: the bound
  `C / (c N)` for `V ≥ c`, where `C` depends only on `p` and `S`.

## References

* S. Chatterjee, *Fluctuations of eigenvalues and second order Poincaré inequalities*, Probability
  Theory and Related Fields 143 (2009), 1–40.
* R. van Handel, *Probability in High Dimension*, Lemma 9.26 and Proposition 9.25.
-/

public section

open MeasureTheory Polynomial TauCeti Module
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

open scoped Matrix.Norms.L2Operator in
/-- **The mean operator norm of a Gaussian matrix.** If `X = A Z` is a linear function of a standard
Gaussian vector and `‖A x‖ ≤ K ‖x‖` for the operator norm, then `E ‖X‖ ≤ 36 K √N` for matrices of
size `N`. No assumption on the dependence between the entries is made. -/
theorem integral_l2_opNorm_apply_stdGaussian_le {A : E →ₗ[ℝ] Matrix n n 𝕜} {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x, ‖A x‖ ≤ K * ‖x‖) :
    ∫ z, ‖A z‖ ∂stdGaussian E ≤ 36 * K * √(Fintype.card n) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [Matrix.subsingleton_of_empty_left.elim _ (0 : Matrix n n 𝕜)]
  have : FiniteDimensional ℝ (EuclideanSpace 𝕜 n) := FiniteDimensional.trans ℝ 𝕜 _
  let B : E →ₗ[ℝ] EuclideanSpace 𝕜 n →L[ℝ] EuclideanSpace 𝕜 n :=
    { toFun := fun x => (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) (A x)).restrictScalars ℝ
      map_add' := fun x y => by simp
      map_smul' := fun r x => by
        ext v i
        simpa using congrFun (Matrix.smul_mulVec r (A x) v.ofLp) i }
  have hB (x : E) : ‖B x‖ = ‖A x‖ :=
    (ContinuousLinearMap.norm_restrictScalars _).trans (Matrix.l2_opNorm_toEuclideanCLM _)
  obtain ⟨C, hC, hCK⟩ : ∃ C : E →L[ℝ] EuclideanSpace 𝕜 n →L[ℝ] EuclideanSpace 𝕜 n,
      (∀ x, ‖C x‖ = ‖A x‖) ∧ ‖C‖ ≤ K :=
    ⟨B.mkContinuous K fun x => (hB x).trans_le (hK x), hB, B.mkContinuous_norm_le hK0 _⟩
  have hd : finrank ℝ (EuclideanSpace 𝕜 n) ≤ 2 * Fintype.card n := by
    rw [← finrank_mul_finrank ℝ 𝕜 (EuclideanSpace 𝕜 n), finrank_euclideanSpace]
    exact Nat.mul_le_mul_right _ (RCLike.finrank_le_two 𝕜)
  have hN : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hd' : (finrank ℝ (EuclideanSpace 𝕜 n) : ℝ) ≤ 2 * Fintype.card n := by exact_mod_cast hd
  have hs : √(1 + finrank ℝ (EuclideanSpace 𝕜 n) + finrank ℝ (EuclideanSpace 𝕜 n)) ≤
      36 / 16 * √(Fintype.card n) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith
  simp only [← hC]
  refine (integral_opNorm_apply_stdGaussian_le C).trans ?_
  calc _ ≤ 16 * K * (36 / 16 * √(Fintype.card n)) := by gcongr
    _ = _ := by ring

private lemma exists_seminorm_eq_frobenius_norm (n 𝕜 : Type*) [Fintype n] [RCLike 𝕜] :
    ∃ F : Seminorm ℝ (Matrix n n 𝕜), ∀ M, F M = open scoped Matrix.Norms.Frobenius in ‖M‖ :=
  open scoped Matrix.Norms.Frobenius in ⟨normSeminorm ℝ _, fun _ => rfl⟩

open scoped Matrix.Norms.L2Operator in
/-- **Normal approximation of eigenvalue statistics of Gaussian matrices.** Let `X = A Z` be an
`N × N` matrix which is a linear function of a standard Gaussian vector `Z`, with
`‖A x‖ ≤ K ‖x‖` for the Frobenius norm. Let `p` be a real polynomial, let the coefficients of `q`
dominate the absolute values of those of `p`, and let `V > 0` be the variance of `Re tr p(X)`. The
Wasserstein distance from the standardized law of `Re tr p(X)` to `N(0, 1)` is at most
`3 / √(2π) √N K³ V⁻¹ q'' (L) q' (L)` with `L = 36 κ K √N`, where `κ` is the Kahane–Khintchine
constant for the moments of orders `1` and `4 deg q`. -/
theorem wassersteinEDist_map_standardize_re_trace_aeval_le [Nonempty n]
    {A : E →ₗ[ℝ] Matrix n n 𝕜} {K : ℝ≥0}
    (hK : ∀ x, (open scoped Matrix.Norms.Frobenius in ‖A x‖) ≤ K * ‖x‖) {p q : ℝ[X]}
    (hpq : ∀ k, ‖p.coeff k‖ ≤ q.coeff k)
    (hv : Var[fun x => RCLike.re (aeval (A x) p).trace; stdGaussian E] ≠ 0) :
    wassersteinEDist 1 ((stdGaussian E).map fun x =>
        (√Var[fun x => RCLike.re (aeval (A x) p).trace; stdGaussian E])⁻¹ *
          (RCLike.re (aeval (A x) p).trace -
            ∫ y, RCLike.re (aeval (A y) p).trace ∂stdGaussian E)) (gaussianReal 0 1) ≤
      ENNReal.ofReal (3 / √(2 * Real.pi) * √(Fintype.card n) * K ^ 3 *
        (Var[fun x => RCLike.re (aeval (A x) p).trace; stdGaussian E])⁻¹ *
        (derivative (derivative q)).eval
          (kahaneConst 1 (4 * q.natDegree) * (36 * K * √(Fintype.card n))) *
        (derivative q).eval
          (kahaneConst 1 (4 * q.natDegree) * (36 * K * √(Fintype.card n)))) := by
  let : NormedAlgebra ℝ (Matrix n n 𝕜) :=
    { (inferInstance : Algebra ℝ (Matrix n n 𝕜)) with
      norm_smul_le := fun r M => by
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) r M, norm_smul, RCLike.norm_ofReal,
          Real.norm_eq_abs] }
  obtain ⟨F, hF⟩ := exists_seminorm_eq_frobenius_norm n 𝕜
  let τ : Matrix n n 𝕜 →L[ℝ] ℝ :=
    (RCLike.reLm.comp (Matrix.traceLinearMap n ℝ 𝕜)).toContinuousLinearMap
  have hop (x : E) : ‖A x‖ ≤ K * ‖x‖ := (Matrix.l2_opNorm_le_frobenius_norm _).trans (hK x)
  have hM : ∫ x, ‖A.toContinuousLinearMap x‖ ∂stdGaussian E ≤
      (36 * K * NNReal.sqrt (Fintype.card n) : ℝ≥0) := by
    simpa using integral_l2_opNorm_apply_stdGaussian_le K.coe_nonneg hop
  have h := wassersteinEDist_map_standardize_map_aeval_le (F := F) (τ := τ)
    (A := A.toContinuousLinearMap) (p := p) (q := q) (K := K) (fun a b => ?_) (fun a b => ?_)
    (fun a b => ?_) (fun a b => ?_) K.coe_nonneg (fun x => ?_) hpq hM hv
  · refine h.trans_eq (congrArg _ ?_)
    have h1 : F 1 = √(Fintype.card n) := by
      rw [hF]
      simpa using congrArg NNReal.toReal (Matrix.frobenius_nnNorm_one (n := n) (α := 𝕜))
    have h2 : ((kahaneConst 1 (4 * q.natDegree) * (36 * K * NNReal.sqrt (Fintype.card n)) : ℝ≥0) :
        ℝ) = kahaneConst 1 (4 * q.natDegree) * (36 * K * √(Fintype.card n)) := by simp
    rw [h1, h2]
    rfl
  · exact congrArg RCLike.re (Matrix.trace_mul_comm a b)
  · rw [hF, hF]
    exact (RCLike.abs_re_le_norm _).trans (Matrix.norm_trace_mul_le_frobenius_norm_mul a b)
  · rw [hF, hF]
    exact Matrix.frobenius_norm_mul_le_l2_opNorm_mul a b
  · rw [hF, hF]
    exact Matrix.frobenius_norm_mul_le_mul_l2_opNorm a b
  · rw [hF]
    exact hK x

/-- **Normal approximation in the usual normalization.** Let `X = A g` be an `N × N` matrix which is
a linear function of a vector `g` of independent standard Gaussian variables, with
`‖A x‖ ≤ S ‖x‖ / √N` for the Frobenius norm of the matrix and the Euclidean norm of `x`. Let
`V > 0` be the variance of `Re tr p(X)`, and let the coefficients of `q` dominate the absolute
values of those of `p`. The Wasserstein distance from the standardized law of `Re tr p(X)` to
`N(0, 1)` is at most `3 / √(2π) S³ q'' (L) q' (L) / (N V)` with `L = 36 κ S`. -/
theorem wassersteinEDist_map_standardize_re_trace_aeval_pi_le [Nonempty n] {ι : Type*} [Fintype ι]
    {A : (ι → ℝ) →ₗ[ℝ] Matrix n n 𝕜} {S : ℝ≥0}
    (hA : ∀ x, (open scoped Matrix.Norms.Frobenius in ‖A x‖) ≤
      S / √(Fintype.card n) * √(∑ i, x i ^ 2)) {p q : ℝ[X]}
    (hpq : ∀ k, ‖p.coeff k‖ ≤ q.coeff k) :
    let Z := fun x => RCLike.re (aeval (A x) p).trace
    let P := Measure.pi fun _ : ι => gaussianReal 0 1
    Var[Z; P] ≠ 0 →
    wassersteinEDist 1 (P.map fun x => (√Var[Z; P])⁻¹ * (Z x - ∫ y, Z y ∂P)) (gaussianReal 0 1) ≤
      ENNReal.ofReal (3 / √(2 * Real.pi) * S ^ 3 *
        (derivative (derivative q)).eval ((kahaneConst 1 (4 * q.natDegree) : ℝ) * (36 * S)) *
        (derivative q).eval ((kahaneConst 1 (4 * q.natDegree) : ℝ) * (36 * S)) *
          (Fintype.card n * Var[Z; P])⁻¹) := by
  intro Z P hv
  let B := A ∘ₗ (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap
  have hB (x : EuclideanSpace ℝ ι) : (open scoped Matrix.Norms.Frobenius in ‖B x‖) ≤
      (S / NNReal.sqrt (Fintype.card n) : ℝ≥0) * ‖x‖ := by
    rw [EuclideanSpace.norm_eq]
    simpa [B] using hA x.ofLp
  let Z' := fun x => RCLike.re (aeval (B x) p).trace
  have hP : P.map (WithLp.toLp 2) = stdGaussian (EuclideanSpace ℝ ι) := map_pi_eq_stdGaussian
  have hm : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := by fun_prop
  have hZ' : Continuous Z' := RCLike.continuous_re.comp
    (p.continuous_aeval.comp B.continuous_of_finiteDimensional).matrix_trace
  have hV : Var[Z'; stdGaussian (EuclideanSpace ℝ ι)] = Var[Z; P] := by
    rw [← hP, variance_map hZ'.aemeasurable hm.aemeasurable]
    rfl
  have hE : ∫ x, Z' x ∂stdGaussian (EuclideanSpace ℝ ι) = ∫ x, Z x ∂P := by
    rw [← hP, integral_map hm.aemeasurable hZ'.aestronglyMeasurable]
    rfl
  have h := wassersteinEDist_map_standardize_re_trace_aeval_le hB hpq (hV.trans_ne hv)
  change wassersteinEDist 1 ((stdGaussian (EuclideanSpace ℝ ι)).map fun x =>
    (√Var[Z'; _])⁻¹ * (Z' x - ∫ y, Z' y ∂_)) _ ≤ ENNReal.ofReal (_ * (Var[Z'; _])⁻¹ * _ * _) at h
  rw [hV, hE, ← hP, Measure.map_map (by fun_prop) hm] at h
  refine h.trans_eq (congrArg _ ?_)
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hL : 36 * (S / √(Fintype.card n)) * √(Fintype.card n) = 36 * (S : ℝ) := by field_simp
  have h3 : √(Fintype.card n : ℝ) ^ 3 = Fintype.card n * √(Fintype.card n) := by
    rw [pow_succ, Real.sq_sqrt hN.le]
  simp only [NNReal.coe_div, Real.coe_sqrt, NNReal.coe_natCast, hL, div_pow, h3]
  field_simp

/-- **Normal approximation with a constant that depends only on the polynomial.** For a real
polynomial `p` and `S ≥ 0` there is a constant `C` with the following property. Let `X = A g` be an
`N × N` matrix which is a linear function of a vector `g` of independent standard Gaussian
variables, with `‖A x‖ ≤ S ‖x‖ / √N` for the Frobenius norm. If the variance `V` of `Re tr p(X)` is
at least `c > 0`, the Wasserstein distance from the standardized law of `Re tr p(X)` to `N(0, 1)` is
at most `C / (c N)`. -/
theorem exists_wassersteinEDist_map_standardize_re_trace_aeval_pi_le (𝕜 : Type*) [RCLike 𝕜]
    (p : ℝ[X]) (S : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n] (ι : Type*) [Fintype ι]
      (A : (ι → ℝ) →ₗ[ℝ] Matrix n n 𝕜) (c : ℝ≥0),
      (∀ x, (open scoped Matrix.Norms.Frobenius in ‖A x‖) ≤
        S / √(Fintype.card n) * √(∑ i, x i ^ 2)) →
      let Z := fun x => RCLike.re (aeval (A x) p).trace
      let P := Measure.pi fun _ : ι => gaussianReal 0 1
      c ≠ 0 → c ≤ Var[Z; P] →
      wassersteinEDist 1 (P.map fun x => (√Var[Z; P])⁻¹ * (Z x - ∫ y, Z y ∂P)) (gaussianReal 0 1) ≤
        C / c / Fintype.card n := by
  let q : ℝ[X] := ∑ k ∈ Finset.range (p.natDegree + 1), monomial k |p.coeff k|
  have hq (k : ℕ) : q.coeff k = |p.coeff k| := by
    simp only [q, finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq,
      Finset.mem_range]
    split_ifs with h
    · rfl
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), abs_zero]
  have hq1 (k : ℕ) : 0 ≤ (derivative q).coeff k := by
    rw [coeff_derivative, hq]
    positivity
  have hq2 (k : ℕ) : 0 ≤ (derivative (derivative q)).coeff k := by
    rw [coeff_derivative]
    exact mul_nonneg (hq1 _) (by positivity)
  set B : ℝ := 3 / √(2 * Real.pi) * S ^ 3 *
    (derivative (derivative q)).eval ((kahaneConst 1 (4 * q.natDegree) : ℝ) * (36 * S)) *
    (derivative q).eval ((kahaneConst 1 (4 * q.natDegree) : ℝ) * (36 * S))
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (by positivity)
    (eval_nonneg_of_coeff_nonneg hq2 (by positivity)))
    (eval_nonneg_of_coeff_nonneg hq1 (by positivity))
  refine ⟨B.toNNReal, ?_⟩
  intro n _ _ _ ι _ A c hA Z P hc hV
  have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  refine (wassersteinEDist_map_standardize_re_trace_aeval_pi_le hA (fun k => (hq k).ge)
    (hc'.trans_le hV).ne').trans ?_
  calc _ ≤ ENNReal.ofReal (B / c / Fintype.card n) := by
        rw [div_div, div_eq_mul_inv, mul_comm (c : ℝ)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by gcongr) hB)
    _ = _ := by
        rw [ENNReal.ofReal_div_of_pos hN, ENNReal.ofReal_div_of_pos hc', ENNReal.ofReal_natCast,
          ENNReal.ofReal_coe_nnreal]
        rfl

end ProbabilityTheory
