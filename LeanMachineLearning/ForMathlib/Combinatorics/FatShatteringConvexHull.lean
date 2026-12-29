/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.FatShattering
import LeanMachineLearning.ForMathlib.Probability.Moments.CombinatorialExpectedSup
import LeanMachineLearning.ForMathlib.Probability.Moments.RademacherChaining
public import Mathlib.Analysis.Convex.Hull

/-!
# The combinatorial dimension of a convex hull

If a class of functions with values in `[-1, 1]` shatters at scale `ε` only sets of at most `d`
points, then its convex hull shatters at scale `352 ε` only sets of at most `d / ε ^ 2` points.
The convex hull of a class of finite dimension can have infinite dimension as `ε → 0`, so the bound
has to grow. The statement contains no probability, but the proof does: the expected supremum of a
sum with random signs is the same for a class and for its convex hull, and it is comparable with the
combinatorial dimension in both directions.

## Main results

* `FunctionClass.Shatters.card_le_div_sq_of_convexHull`: the bound.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.13(f).
-/

public section

open Finset MeasureTheory ProbabilityTheory TauCeti

namespace FunctionClass

variable {X : Type*} {F : Set (X → ℝ)}

/-- **The combinatorial dimension of a convex hull** (van Handel, Problem 7.13(f)): if the functions
of `F` have values in `[-1, 1]` and `F` shatters at scale `ε` only sets of at most `d` points, then
every set which the convex hull of `F` shatters at scale `352 ε` has at most `d / ε ^ 2`
points. -/
theorem Shatters.card_le_div_sq_of_convexHull {I : Finset X} {ε : ℝ} {d : ℕ} (hε : 0 < ε)
    (hI : Shatters (convexHull ℝ F) (352 * ε) I) (hb : ∀ f ∈ F, ∀ x, |f x| ≤ 1)
    (hd : ∀ J : Finset X, Shatters F ε J → #J ≤ d) : (#I : ℝ) ≤ d / ε ^ 2 := by
  set P := Measure.pi fun _ : I ↦ uniformOn (Set.univ : Set Bool) with hP
  set ξ : (I → Bool) → EuclideanSpace ℝ I := fun σ ↦ WithLp.toLp 2 fun i ↦ labelSign (σ i)
  have hξ : IsSubgaussianVector ξ 1 P := isSubgaussianVector_labelSign
  have hξi (x : I) : HasSubgaussianMGF (fun σ ↦ ξ σ x) 1 P := hξ.hasSubgaussianMGF_eval x
  have hint (f : X → ℝ) : Integrable (fun σ ↦ ∑ x : I, ξ σ x * f x) P :=
    integrable_finsetSum _ fun x _ ↦ (hξi x).integrable.mul_const _
  have hlow := hI.ofReal_sum_integral_abs_le_expectedSup (fun x ↦ (hξi x).integrable)
    fun x ↦ (hξi x).integral_eq_zero
  rw [expectedSup_convexHull (fun f _ ↦ hint f) (ae_of_all _ fun σ ↦ ?_)] at hlow
  · have hup := expectedSup_sum_mul_le_of_shatters hξ (Subtype.val : I → X)
      (fun f hf x ↦ hb f hf x) (δ := 34 * ε) (by positivity) (d := d) fun J hJ ↦
        hd J (hJ.anti (by linarith only))
    have h := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hlow.trans hup)
    have habs (σ : I → Bool) (x : I) : |ξ σ x| = 1 := abs_labelSign (σ x)
    simp only [habs, integral_const, probReal_univ, one_smul, sum_const, card_univ,
      Fintype.card_coe, nsmul_eq_mul, mul_one] at h
    have hn : (0 : ℝ) ≤ #I := Nat.cast_nonneg _
    have h1 : ε * #I ≤ √(#I * d) := by linarith only [h, mul_nonneg hε.le hn]
    have h2 := pow_le_pow_left₀ (mul_nonneg hε.le hn) h1 2
    rw [Real.sq_sqrt (by positivity)] at h2
    rcases hn.eq_or_lt with h0 | h0
    · rw [← h0]
      positivity
    rw [le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_left ?_ h0
    linarith only [h2]
  · refine ⟨convex_convexHull ℝ F, fun f _ g _ a b _ _ _ ↦ le_of_eq ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ ↦ by ring

end FunctionClass
