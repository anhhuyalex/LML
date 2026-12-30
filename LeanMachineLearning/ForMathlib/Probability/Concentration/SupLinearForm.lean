/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Sym.Sym2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Sym2Sum
import LeanMachineLearning.ForMathlib.Analysis.Convex.Legendre
import LeanMachineLearning.ForMathlib.Probability.Concentration.ConvexLipschitz
import Mathlib.Algebra.Order.Chebyshev

/-!
# Suprema of linear forms in independent bounded variables

A supremum of linear forms with coefficient vectors of norm at most `L` is convex and `L`-Lipschitz.
Hence it is sub-Gaussian about its mean when the variables are independent and bounded, with a
variance proxy that depends neither on the number of variables nor on the number of forms.

The largest eigenvalue of a symmetric matrix is such a supremum: it is the maximum of the quadratic
form over the unit sphere (`LinearMap.IsSymmetric.hasEigenvalue_iSup_of_finiteDimensional`). The
coefficient of the entry `s(i, j)` is `2 * v i * v j` off the diagonal, so `L ^ 2 = 2`. The entries
are indexed by unordered pairs.

## Main results

* `ProbabilityTheory.hasSubgaussianMGF_iSup_add_inner_sub_integral_pi`: suprema of affine forms.
* `ProbabilityTheory.hasSubgaussianMGF_iSup_inner_sub_integral_pi`: suprema of linear forms.
* `ProbabilityTheory.hasSubgaussianMGF_iSup_quadraticForm_sub_integral_pi`: the largest eigenvalue
  of a symmetric matrix with independent bounded entries.

## References

* R. van Handel, *Probability in High Dimension*, Problem 4.6 and Example 4.22.
-/

open MeasureTheory Set
open scoped NNReal

public section

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] {P : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (P i)]
  {a b : ι → ℝ} {w : ℝ≥0}

/-- **Suprema of affine forms**: for independent variables in intervals of length at most `w` and
coefficient vectors of norm at most `L`, the supremum of the affine forms is sub-Gaussian about its
mean with variance proxy `(w * L) ^ 2`. If the constants `r k` are unbounded, so are the affine
forms at every point, and the supremum is `0` by convention. -/
theorem hasSubgaussianMGF_iSup_add_inner_sub_integral_pi
    (hP : ∀ i, ∀ᵐ t ∂P i, t ∈ Icc (a i) (b i)) (hw : ∀ i, b i - a i ≤ w) {κ : Type*} (r : κ → ℝ)
    {t : κ → EuclideanSpace ℝ ι} {L : ℝ≥0} (ht : ∀ k, ‖t k‖ ≤ L) :
    HasSubgaussianMGF (fun x => (⨆ k, (r k + inner ℝ (t k) (WithLp.toLp 2 x))) -
      ∫ y, ⨆ k, (r k + inner ℝ (t k) (WithLp.toLp 2 y)) ∂Measure.pi P)
        ((w * L) ^ 2) (Measure.pi P) := by
  have hle (k : κ) (x y : EuclideanSpace ℝ ι) :
      r k + inner ℝ (t k) x ≤ r k + inner ℝ (t k) y + L * dist x y := by
    rw [add_assoc, add_le_add_iff_left, ← sub_le_iff_le_add', ← inner_sub_right, dist_eq_norm]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (ht k) (norm_nonneg _))
  have hbdd (x y : EuclideanSpace ℝ ι) (h : BddAbove (range fun k => r k + inner ℝ (t k) y)) :
      BddAbove (range fun k => r k + inner ℝ (t k) x) := by
    obtain ⟨C, hC⟩ := h
    refine ⟨C + L * dist x y, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (hle k x y).trans (add_le_add_left (hC ⟨k, rfl⟩) _)
  have key : ConvexOn ℝ univ (fun x : EuclideanSpace ℝ ι => ⨆ k, (r k + inner ℝ (t k) x)) ∧
      LipschitzWith L fun x : EuclideanSpace ℝ ι => ⨆ k, (r k + inner ℝ (t k) x) := by
    by_cases h0 : BddAbove (range fun k => r k + inner ℝ (t k) (0 : EuclideanSpace ℝ ι))
    · rcases isEmpty_or_nonempty κ with hκ | hκ
      · simp only [Real.iSup_of_isEmpty]
        exact ⟨convexOn_const 0 convex_univ, LipschitzWith.const' 0⟩
      · refine ⟨convexOn_ciSup (fun k => ?_) fun x _ => hbdd x 0 h0,
          LipschitzWith.of_le_add_mul L fun x y => ciSup_le fun k => (hle k x y).trans ?_⟩
        · exact (convexOn_const (r k) convex_univ).add ((innerₗ _ (t k)).convexOn convex_univ)
        · exact add_le_add_left (le_ciSup (hbdd y 0 h0) k) _
    · have h1 (x : EuclideanSpace ℝ ι) : ⨆ k, (r k + inner ℝ (t k) x) = 0 :=
        Real.iSup_of_not_bddAbove fun h => h0 (hbdd 0 x h)
      simp only [h1]
      exact ⟨convexOn_const 0 convex_univ, LipschitzWith.const' 0⟩
  exact key.1.hasSubgaussianMGF_sub_integral_pi_of_lipschitzWith hP hw key.2

/-- **Suprema of linear forms** (van Handel, Problem 4.6): for independent variables in intervals of
length at most `w` and coefficient vectors of norm at most `L`, the supremum of the linear forms is
sub-Gaussian about its mean with variance proxy `(w * L) ^ 2`. -/
theorem hasSubgaussianMGF_iSup_inner_sub_integral_pi
    (hP : ∀ i, ∀ᵐ t ∂P i, t ∈ Icc (a i) (b i)) (hw : ∀ i, b i - a i ≤ w) {κ : Type*}
    {t : κ → EuclideanSpace ℝ ι} {L : ℝ≥0} (ht : ∀ k, ‖t k‖ ≤ L) :
    HasSubgaussianMGF (fun x => (⨆ k, inner ℝ (t k) (WithLp.toLp 2 x)) -
      ∫ y, ⨆ k, inner ℝ (t k) (WithLp.toLp 2 y) ∂Measure.pi P) ((w * L) ^ 2) (Measure.pi P) := by
  simpa only [zero_add] using
    hasSubgaussianMGF_iSup_add_inner_sub_integral_pi hP hw (fun _ : κ => 0) ht

/-- The quadratic form of a symmetric matrix as a linear form in the entries. -/
private lemma quadraticForm_eq_sum_sym2 {n : Type*} [Fintype n] [DecidableEq n] (v : n → ℝ)
    (x : Sym2 n → ℝ) :
    v ⬝ᵥ (Matrix.of fun i j => x s(i, j)).mulVec v =
      ∑ e, (∑ p : n × n with s(p.1, p.2) = e, v p.1 * v p.2) * x e := by
  simp only [Finset.sum_mul, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
  rw [← Finset.sum_product', Finset.univ_product_univ,
    ← Finset.sum_fiberwise (g := fun p : n × n => s(p.1, p.2))]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun p hp => ?_
  rw [(Finset.mem_filter.1 hp).2]
  ring

/-- The coefficients of the quadratic form at a unit vector have square sum at most `2`. -/
private lemma sum_sq_sum_sym2_le {n : Type*} [Fintype n] [DecidableEq n] (v : n → ℝ) :
    ∑ e, (∑ p : n × n with s(p.1, p.2) = e, v p.1 * v p.2) ^ 2 ≤ 2 * (∑ i, v i ^ 2) ^ 2 := by
  calc ∑ e, (∑ p : n × n with s(p.1, p.2) = e, v p.1 * v p.2) ^ 2
      ≤ ∑ e, 2 * ∑ p : n × n with s(p.1, p.2) = e, (v p.1 * v p.2) ^ 2 := by
        refine Finset.sum_le_sum fun e _ => sq_sum_le_card_mul_sum_sq.trans ?_
        exact mul_le_mul_of_nonneg_right (mod_cast Sym2.card_filter_mk_eq_le_two e)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = 2 * (∑ i, v i ^ 2) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_fiberwise, sq (∑ i, v i ^ 2), Finset.sum_mul_sum]
        simp only [← Finset.univ_product_univ, Finset.sum_product, mul_pow]

/-- **The largest eigenvalue of a random symmetric matrix** (van Handel, Example 4.22): if the
entries on and above the diagonal are independent and take values in intervals of length at most
`w`, then the maximum of the quadratic form over the unit sphere is sub-Gaussian about its mean with
variance proxy `2 * w ^ 2`, in every dimension. For random signs this is `8`. -/
theorem hasSubgaussianMGF_iSup_quadraticForm_sub_integral_pi {n : Type*} [Fintype n]
    {P : Sym2 n → Measure ℝ} [∀ e, IsProbabilityMeasure (P e)] {a b : Sym2 n → ℝ}
    (hP : ∀ e, ∀ᵐ t ∂P e, t ∈ Icc (a e) (b e)) (hw : ∀ e, b e - a e ≤ w) :
    HasSubgaussianMGF (fun x => (⨆ v : Metric.sphere (0 : EuclideanSpace ℝ n) 1,
        (v : EuclideanSpace ℝ n) ⬝ᵥ (Matrix.of fun i j => x s(i, j)).mulVec v) -
      ∫ y, ⨆ v : Metric.sphere (0 : EuclideanSpace ℝ n) 1,
        (v : EuclideanSpace ℝ n) ⬝ᵥ (Matrix.of fun i j => y s(i, j)).mulVec v ∂Measure.pi P)
      (2 * w ^ 2) (Measure.pi P) := by
  classical
  let t (v : Metric.sphere (0 : EuclideanSpace ℝ n) 1) : EuclideanSpace ℝ (Sym2 n) :=
    WithLp.toLp 2 fun e => ∑ p : n × n with s(p.1, p.2) = e,
      (v : EuclideanSpace ℝ n) p.1 * (v : EuclideanSpace ℝ n) p.2
  have ht (v : Metric.sphere (0 : EuclideanSpace ℝ n) 1) : ‖t v‖ ≤ NNReal.sqrt 2 := by
    rw [Real.coe_sqrt, NNReal.coe_ofNat]
    refine Real.le_sqrt_of_sq_le ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    refine (sum_sq_sum_sym2_le _).trans_eq ?_
    rw [← EuclideanSpace.real_norm_sq_eq, norm_eq_of_mem_sphere]
    norm_num
  have h := hasSubgaussianMGF_iSup_inner_sub_integral_pi hP hw ht
  have hinner (v : Metric.sphere (0 : EuclideanSpace ℝ n) 1) (x : Sym2 n → ℝ) :
      inner ℝ (t v) (WithLp.toLp 2 x) =
        (v : EuclideanSpace ℝ n) ⬝ᵥ (Matrix.of fun i j => x s(i, j)).mulVec v := by
    rw [quadraticForm_eq_sum_sym2, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun e _ => mul_comm _ _
  simp only [hinner, mul_pow, NNReal.sq_sqrt] at h
  rwa [mul_comm] at h

end ProbabilityTheory

end
