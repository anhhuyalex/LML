/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Matrix.GaussianMatrixNormMoment
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Moments of the operator norm of a matrix with independent sub-Gaussian entries

If the entries of a real random matrix `A` are independent and sub-Gaussian with variance proxy `c`,
then every bilinear form `⟪y, A x⟫` with `‖x‖, ‖y‖ ≤ 1` is sub-Gaussian with the same variance
proxy. The bound for random operators with sub-Gaussian bilinear forms then gives all moments of the
operator norm: `‖A‖ ^ 2` is of the order `c (m + n)` for `m` rows and `n` columns. The entries may
have different laws.

## Main results

* `ProbabilityTheory.iIndepFun.hasSubgaussianMGF_inner_toEuclideanLin`: the bilinear forms.
* `ProbabilityTheory.iIndepFun.integral_l2_opNorm_sq_div_pow_le`: the moments of the norm.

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
and sub-Gaussian with variance proxy `c`. Then `⟪y, A x⟫` is sub-Gaussian with variance proxy `c` for
all `x` and `y` of norm at most `1`. -/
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

/-- **Moments of the norm of a random matrix with independent sub-Gaussian entries.** Let `A` have
`m` rows and `n` columns, and let its entries be independent and sub-Gaussian with variance proxy
`c`. Then the mean of `(‖A‖ ^ 2 / (64 c)) ^ k` is at most
`2 ^ k (k ^ k + (1 + 2 (n + m)) ^ k)` for every `k`. -/
theorem iIndepFun.integral_l2_opNorm_sq_div_pow_le
    (hA : iIndepFun (fun (p : κ × ι) ω => A ω p.1 p.2) P)
    (hc : ∀ a i, HasSubgaussianMGF (fun ω => A ω a i) c P) (k : ℕ) :
    Integrable (fun ω => (‖A ω‖ ^ 2 / (64 * c)) ^ k) P ∧
      ∫ ω, (‖A ω‖ ^ 2 / (64 * c)) ^ k ∂P ≤
        2 ^ k * ((k : ℝ) ^ k + (1 + 2 * ((Fintype.card ι : ℝ) + Fintype.card κ)) ^ k) := by
  have := hA.isProbabilityMeasure
  rcases eq_or_ne c 0 with rfl | hc0
  · have h1 : (0 : ℝ) ^ k ≤ 1 := pow_le_one₀ le_rfl zero_le_one
    have h2 : 1 ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
    have h3 : 1 ≤ (1 + 2 * ((Fintype.card ι : ℝ) + Fintype.card κ)) ^ k :=
      one_le_pow₀ (le_add_of_nonneg_right (by positivity))
    simpa using h1.trans (one_le_mul_of_one_le_of_one_le h2
      (h3.trans (le_add_of_nonneg_left (by positivity))))
  have hn : Continuous fun g : κ → ι → ℝ => ‖Matrix.of g‖ :=
    continuous_norm.comp (continuous_matrix fun a i => (continuous_apply i).comp
      (continuous_apply a))
  have hm : AEMeasurable (fun ω a i => A ω a i) P :=
    AEMeasurable.of_eval fun a => AEMeasurable.of_eval fun i => (hc a i).aemeasurable
  have hAn : AEStronglyMeasurable (fun ω => ‖A ω‖) P :=
    hn.comp_aestronglyMeasurable hm.aestronglyMeasurable
  -- the operators of the matrices, with the same norms and bilinear forms
  obtain ⟨G, hGn, hG⟩ : ∃ G : Ω → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ,
      (∀ ω, ‖G ω‖ = ‖A ω‖) ∧ ∀ ω x, G ω x = Matrix.toEuclideanLin (A ω) x :=
    ⟨fun ω => LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (A ω)),
      fun ω => (Matrix.l2_opNorm_def (A ω)).symm, fun ω x => rfl⟩
  have h := integral_opNorm_sq_div_pow_le_of_hasSubgaussianMGF (P := P) (G := G)
    (by simpa only [hGn] using hAn) hc0
    (fun x y hx hy => by
      simpa only [hG] using hA.hasSubgaussianMGF_inner_toEuclideanLin hc hx hy) k
  simpa only [hGn, finrank_euclideanSpace] using h

end ProbabilityTheory
