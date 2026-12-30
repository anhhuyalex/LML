/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.OperatorNormMoment
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Moments of the operator norm of a random matrix with sub-Gaussian entries

Let `A` be a real random matrix with `m` rows and `n` columns. If the bilinear forms `⟪y, A x⟫` with
`‖x‖, ‖y‖ ≤ 1` are sub-Gaussian with variance proxy `c`, then all moments of `‖A‖ ^ 2` are of the
order of the powers of `c (m + n)`. The entries may be dependent. The hypothesis holds if the
entries are independent and sub-Gaussian with variance proxy `c`; they may have different laws.

## Main results

* `ProbabilityTheory.integral_l2_opNorm_sq_div_pow_le_of_hasSubgaussianMGF`,
  `ProbabilityTheory.memLp_and_integral_l2_opNorm_le_of_hasSubgaussianMGF`: the moments and the mean
  of the norm if the bilinear forms are sub-Gaussian.
* `ProbabilityTheory.iIndepFun.hasSubgaussianMGF_inner_toEuclideanLin`: the bilinear forms of a
  matrix with independent sub-Gaussian entries are sub-Gaussian.
* `ProbabilityTheory.iIndepFun.integral_l2_opNorm_sq_div_pow_le`,
  `ProbabilityTheory.iIndepFun.memLp_and_integral_l2_opNorm_le`: the moments and the mean of the
  norm for independent sub-Gaussian entries.
* `ProbabilityTheory.integrable_and_integral_l2_opNorm_pow_four_le_of_abs_le`: the fourth moment for
  independent centered entries in `[-R, R]`.

## References

* [R. Vershynin, *High-Dimensional Probability*, 2018], Section 4.4, for the tail of the norm.
-/

public section

open MeasureTheory
open scoped NNReal RealInnerProductSpace Matrix.Norms.L2Operator

namespace ProbabilityTheory

variable {Ω κ ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [Fintype κ] [Fintype ι]
  [DecidableEq ι] {A : Ω → Matrix κ ι ℝ} {c : ℝ≥0}

/-- **Bilinear forms of a random matrix.** Let the entries of the random matrix `A` be independent
and sub-Gaussian with variance proxy `c`. Then `⟪y, A x⟫` is sub-Gaussian with variance proxy `c`
for all `x` and `y` of norm at most `1`. -/
theorem iIndepFun.hasSubgaussianMGF_inner_toEuclideanLin
    (hA : iIndepFun (fun (p : κ × ι) ω => A ω p.1 p.2) P)
    (hc : ∀ a i, HasSubgaussianMGF (fun ω => A ω a i) c P) {x : EuclideanSpace ℝ ι}
    {y : EuclideanSpace ℝ κ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    HasSubgaussianMGF (fun ω => ⟪y, Matrix.toEuclideanLin (A ω) x⟫) c P := by
  have hx2 : ∑ i, x i ^ 2 ≤ 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq]
    exact pow_le_one₀ (norm_nonneg _) hx
  have hy2 : ∑ a, y a ^ 2 ≤ 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq]
    exact pow_le_one₀ (norm_nonneg _) hy
  have h := HasSubgaussianMGF.sum_const_mul_of_iIndepFun hA (s := Finset.univ)
    (fun p => y p.1 * x p.2) (v := fun _ => c) fun p _ => hc p.1 p.2
  simp only [← Matrix.inner_toEuclideanLin_eq_sum_prod] at h
  refine h.mono ?_
  rw [← Finset.sum_mul, ← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_sum]
  refine mul_le_of_le_one_left c.coe_nonneg ?_
  have h1 (p : κ × ι) : (((y p.1 * x p.2) ^ 2).toNNReal : ℝ) = y p.1 ^ 2 * x p.2 ^ 2 := by
    rw [Real.coe_toNNReal _ (sq_nonneg _), mul_pow]
  simp only [h1, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
  exact (mul_le_of_le_one_right (Finset.sum_nonneg fun _ _ => sq_nonneg _) hx2).trans hy2

/-- The operator norm of a random matrix is measurable if the entries are. -/
theorem aestronglyMeasurable_l2_opNorm (h : ∀ a i, AEMeasurable (fun ω => A ω a i) P) :
    AEStronglyMeasurable (fun ω => ‖A ω‖) P :=
  have hn : Continuous fun g : κ → ι → ℝ => ‖Matrix.of g‖ :=
    continuous_norm.comp (continuous_matrix fun a i => (continuous_apply i).comp
      (continuous_apply a))
  hn.comp_aestronglyMeasurable (AEMeasurable.of_eval fun a =>
    AEMeasurable.of_eval fun i => h a i).aestronglyMeasurable

/-- The operators of a family of matrices, with the same norms and the same values. -/
private theorem exists_clm_norm_eq (A : Ω → Matrix κ ι ℝ) :
    ∃ G : Ω → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ,
      (∀ ω, ‖G ω‖ = ‖A ω‖) ∧ ∀ ω x, G ω x = Matrix.toEuclideanLin (A ω) x :=
  ⟨fun ω => LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (A ω)),
    fun ω => (Matrix.l2_opNorm_def (A ω)).symm, fun _ _ => rfl⟩

/-- **Moments of the norm of a random matrix with sub-Gaussian bilinear forms.** Let `A` have `m`
rows and `n` columns, and let `⟪y, A x⟫` be sub-Gaussian with variance proxy `c` for all `x` and `y`
of norm at most `1`. Then the mean of `(‖A‖ ^ 2 / (64 c)) ^ k` is at most
`2 ^ k (k ^ k + (1 + 2 (n + m)) ^ k)` for every `k`. The entries may be dependent. -/
theorem integral_l2_opNorm_sq_div_pow_le_of_hasSubgaussianMGF [IsProbabilityMeasure P]
    (hAm : ∀ a i, AEMeasurable (fun ω => A ω a i) P)
    (hA : ∀ (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ), ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      HasSubgaussianMGF (fun ω => ⟪y, Matrix.toEuclideanLin (A ω) x⟫) c P) (k : ℕ) :
    Integrable (fun ω => (‖A ω‖ ^ 2 / (64 * c)) ^ k) P ∧
      ∫ ω, (‖A ω‖ ^ 2 / (64 * c)) ^ k ∂P ≤
        2 ^ k * ((k : ℝ) ^ k + (1 + 2 * ((Fintype.card ι : ℝ) + Fintype.card κ)) ^ k) := by
  obtain ⟨G, hGn, hG⟩ := exists_clm_norm_eq A
  have h := integral_opNorm_sq_div_pow_le_of_hasSubgaussianMGF (P := P) (G := G) (c := c)
    (by simpa only [hGn] using aestronglyMeasurable_l2_opNorm hAm)
    (by simpa only [hG] using hA) k
  simpa only [hGn, finrank_euclideanSpace] using h

/-- **The mean norm of a random matrix with sub-Gaussian bilinear forms.** Let `A` have `m` rows and
`n` columns, and let `⟪y, A x⟫` be sub-Gaussian with variance proxy `c` for all `x` and `y` of norm
at most `1`. Then `‖A‖` is square integrable, the mean of `‖A‖ ^ 2` is at most `256 c (1 + n + m)`,
and the mean of `‖A‖` is at most the square root of this number. -/
theorem memLp_and_integral_l2_opNorm_le_of_hasSubgaussianMGF [IsProbabilityMeasure P]
    (hAm : ∀ a i, AEMeasurable (fun ω => A ω a i) P)
    (hA : ∀ (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ), ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      HasSubgaussianMGF (fun ω => ⟪y, Matrix.toEuclideanLin (A ω) x⟫) c P) :
    MemLp (fun ω => ‖A ω‖) 2 P ∧
      ∫ ω, ‖A ω‖ ^ 2 ∂P ≤ 256 * c * (1 + Fintype.card ι + Fintype.card κ) ∧
      ∫ ω, ‖A ω‖ ∂P ≤ 16 * √c * √(1 + Fintype.card ι + Fintype.card κ) := by
  obtain ⟨G, hGn, hG⟩ := exists_clm_norm_eq A
  have h := memLp_and_integral_opNorm_le_of_hasSubgaussianMGF (P := P) (G := G) (c := c)
    (by simpa only [hGn] using aestronglyMeasurable_l2_opNorm hAm) (by simpa only [hG] using hA)
  simpa only [hGn, finrank_euclideanSpace] using h

/-- **Moments of the norm of a random matrix with independent sub-Gaussian entries.** Let `A` have
`m` rows and `n` columns, and let its entries be independent and sub-Gaussian with variance proxy
`c`. Then the mean of `(‖A‖ ^ 2 / (64 c)) ^ k` is at most
`2 ^ k (k ^ k + (1 + 2 (n + m)) ^ k)` for every `k`. -/
theorem iIndepFun.integral_l2_opNorm_sq_div_pow_le
    (hA : iIndepFun (fun (p : κ × ι) ω => A ω p.1 p.2) P)
    (hc : ∀ a i, HasSubgaussianMGF (fun ω => A ω a i) c P) (k : ℕ) :
    Integrable (fun ω => (‖A ω‖ ^ 2 / (64 * c)) ^ k) P ∧
      ∫ ω, (‖A ω‖ ^ 2 / (64 * c)) ^ k ∂P ≤
        2 ^ k * ((k : ℝ) ^ k + (1 + 2 * ((Fintype.card ι : ℝ) + Fintype.card κ)) ^ k) :=
  have := hA.isProbabilityMeasure
  integral_l2_opNorm_sq_div_pow_le_of_hasSubgaussianMGF (fun a i => (hc a i).aemeasurable)
    (fun _ _ hx hy => hA.hasSubgaussianMGF_inner_toEuclideanLin hc hx hy) k

/-- **The mean norm of a random matrix with independent sub-Gaussian entries.** Let `A` have `m`
rows and `n` columns, and let its entries be independent and sub-Gaussian with variance proxy `c`.
Then the mean of `‖A‖ ^ 2` is at most `256 c (1 + n + m)`, and the mean of `‖A‖` is at most the
square root of this number. -/
theorem iIndepFun.memLp_and_integral_l2_opNorm_le
    (hA : iIndepFun (fun (p : κ × ι) ω => A ω p.1 p.2) P)
    (hc : ∀ a i, HasSubgaussianMGF (fun ω => A ω a i) c P) :
    MemLp (fun ω => ‖A ω‖) 2 P ∧
      ∫ ω, ‖A ω‖ ^ 2 ∂P ≤ 256 * c * (1 + Fintype.card ι + Fintype.card κ) ∧
      ∫ ω, ‖A ω‖ ∂P ≤ 16 * √c * √(1 + Fintype.card ι + Fintype.card κ) :=
  have := hA.isProbabilityMeasure
  memLp_and_integral_l2_opNorm_le_of_hasSubgaussianMGF (fun a i => (hc a i).aemeasurable)
    fun _ _ hx hy => hA.hasSubgaussianMGF_inner_toEuclideanLin hc hx hy

/-- Independent centered coordinates in `[-R, R]` are sub-Gaussian with variance proxy `R²`. -/
theorem exists_hasSubgaussianMGF_eval_pi_of_abs_le {K : Type*} [Fintype K] {ρ : K → Measure ℝ}
    [∀ k, IsProbabilityMeasure (ρ k)] {R : ℝ} (hR0 : 0 < R) (h0 : ∀ k, ∫ y, y ∂ρ k = 0)
    (hR : ∀ k, ∀ᵐ y ∂ρ k, |y| ≤ R) :
    ∃ c : ℝ≥0, (c : ℝ) = R ^ 2 ∧
      ∀ k, HasSubgaussianMGF (fun x : K → ℝ => x k) c (Measure.pi ρ) := by
  refine ⟨(‖R - -R‖₊ / 2) ^ 2, ?_, fun k => ?_⟩
  · have h : ‖R - -R‖ = 2 * R := by
      rw [sub_neg_eq_add, ← two_mul, Real.norm_of_nonneg (by positivity)]
    rw [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, h]
    simp
  · refine .of_map (X := id) (measurable_pi_apply k).aemeasurable ?_
    rw [(measurePreserving_eval ρ k).map_eq]
    exact hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (X := id) aemeasurable_id
      ((hR k).mono fun y hy => abs_le.1 hy) (h0 k)

/-- **The fourth moment of the norm of a random matrix with bounded entries.** The fourth moment of
the operator norm of a matrix with independent centered entries in `[-R, R]` is at most a constant
times `R⁴ (1 + n + m)²`, where `m` and `n` are the numbers of rows and columns. -/
theorem integrable_and_integral_l2_opNorm_pow_four_le_of_abs_le {ρ : κ × ι → Measure ℝ}
    [∀ k, IsProbabilityMeasure (ρ k)] {R : ℝ} (hR0 : 0 < R) (h0 : ∀ k, ∫ y, y ∂ρ k = 0)
    (hR : ∀ k, ∀ᵐ y ∂ρ k, |y| ≤ R) :
    Integrable (fun x : κ × ι → ℝ => (‖Matrix.of fun a i => x (a, i)‖ ^ 2) ^ 2) (Measure.pi ρ) ∧
      ∫ x : κ × ι → ℝ, (‖Matrix.of fun a i => x (a, i)‖ ^ 2) ^ 2 ∂Measure.pi ρ ≤
        (64 * R ^ 2) ^ 2 *
          (2 ^ 2 * (2 ^ 2 + (1 + 2 * ((Fintype.card ι : ℝ) + Fintype.card κ)) ^ 2)) := by
  obtain ⟨c, hc, hs⟩ := exists_hasSubgaussianMGF_eval_pi_of_abs_le (ρ := ρ) hR0 h0 hR
  obtain ⟨h1, h2⟩ := iIndepFun.integral_l2_opNorm_sq_div_pow_le
    (A := fun x : κ × ι → ℝ => Matrix.of fun a i => x (a, i))
    (iIndepFun_pi (μ := ρ) (X := fun _ => id) fun _ => aemeasurable_id) (fun a i => hs (a, i)) 2
  rw [hc] at h1 h2
  have he (y : ℝ) : (y ^ 2) ^ 2 = (64 * R ^ 2) ^ 2 * (y ^ 2 / (64 * R ^ 2)) ^ 2 := by
    field_simp
  simp only [he ‖_‖, integral_const_mul]
  exact ⟨h1.const_mul _, mul_le_mul_of_nonneg_left h2 (by positivity)⟩

end ProbabilityTheory
