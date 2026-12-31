/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.Algebra.Order.BigOperators.BlockOscillation
import LeanMachineLearning.ForMathlib.Probability.Moments.VarianceDifferences
import Mathlib.Tactic.Linarith

/-!
# Covariance matrices from block sums

A family of random vectors is divided into blocks. If the sums over the blocks are concentrated and
the vectors in a common block are close to each other, then the single vectors are concentrated.

## Main results

* `ProbabilityTheory.posSemidef_sum_covariance_of_blocks`: a bound for the sum of the covariance
  matrices in the order of positive semidefinite matrices.

## References

* E. Marinari, J.-C. Mourrat, G. Parisi, *The Edwards–Anderson model in large dimension*,
  Equation (3.24).
-/

public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω ι J κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [Fintype ι]
  [Fintype J] [DecidableEq J]

/-- **Covariance matrices from block sums.** Let `X i` be random vectors with finitely many
coordinates, and let the map `g` divide the indices `i` into blocks. Let `k₀` be one block, and let
every other block have `q ≠ 0` elements. Assume that for these blocks the covariance matrix of the
sum of the `X i` over the block is at most the sum of the matrices `M i` over the block, tested on
vectors `w`. Then the sum of the covariance matrices of all `X i` is at most `q⁻¹` times the sum of
the matrices `M i` outside `k₀`, plus the sum of the covariance matrices over the block `k₀`, plus
`(2 * q)⁻¹` times the sum of the covariance matrices of all differences `X i - X j` inside the other
blocks. -/
theorem posSemidef_sum_covariance_of_blocks [Fintype κ] {X : ι → κ → Ω → ℝ}
    (hX : ∀ i l, MemLp (X i l) 2 μ) (g : ι → J) (k₀ : J) {q : ℕ} (hq : q ≠ 0)
    (hcard : ∀ k ≠ k₀, (Finset.univ.filter fun i => g i = k).card = q) {M : ι → Matrix κ κ ℝ}
    (hMs : ∀ i, (M i).IsHermitian)
    (hM : ∀ k ≠ k₀, ∀ w : κ → ℝ, Var[fun ω => ∑ i with g i = k, ∑ l, w l * X i l ω; μ] ≤
      ∑ i with g i = k, w ⬝ᵥ (M i).mulVec w) :
    ((q : ℝ)⁻¹ • ∑ k ∈ Finset.univ.erase k₀, ∑ i with g i = k, M i +
      (∑ i with g i = k₀, (Matrix.of fun l m => cov[X i l, X i m; μ]) +
        (2 * q : ℝ)⁻¹ • ∑ k ∈ Finset.univ.erase k₀, ∑ i with g i = k, ∑ j with g j = k,
          Matrix.of fun l m => cov[fun ω => X i l ω - X j l ω, fun ω => X i m ω - X j m ω; μ]) -
      ∑ i, Matrix.of fun l m => cov[X i l, X i m; μ]).PosSemidef := by
  have hC (i : ι) : (Matrix.of fun l m => cov[X i l, X i m; μ]).IsHermitian :=
    (posSemidef_covariance (hX i)).isHermitian
  have hd (i j : ι) (l : κ) : MemLp (fun ω => X i l ω - X j l ω) 2 μ := (hX i l).sub (hX j l)
  have hD (i j : ι) : (Matrix.of fun l m =>
      cov[fun ω => X i l ω - X j l ω, fun ω => X i m ω - X j m ω; μ]).IsHermitian :=
    (posSemidef_covariance (hd i j)).isHermitian
  refine .of_dotProduct_mulVec_nonneg ?_ fun w => ?_
  · have h1 : (∑ k ∈ Finset.univ.erase k₀, ∑ i with g i = k, M i).IsHermitian :=
      isSelfAdjoint_sum _ fun k _ => isSelfAdjoint_sum _ fun i _ => hMs i
    have h2 : (∑ k ∈ Finset.univ.erase k₀, ∑ i with g i = k, ∑ j with g j = k, Matrix.of fun l m =>
        cov[fun ω => X i l ω - X j l ω, fun ω => X i m ω - X j m ω; μ]).IsHermitian :=
      isSelfAdjoint_sum _ fun k _ => isSelfAdjoint_sum _ fun i _ => isSelfAdjoint_sum _ fun j _ =>
        hD i j
    exact ((h1.smul (star_trivial _)).add ((isSelfAdjoint_sum _ fun i _ => hC i).add
      (h2.smul (star_trivial _)))).sub (isSelfAdjoint_sum _ fun i _ => hC i)
  · have hY (i : ι) : MemLp (fun ω => ∑ l, w l * X i l ω) 2 μ :=
      memLp_finsetSum _ fun l _ => (hX i l).const_mul (w l)
    have key := sum_variance_le_of_blocks (μ := μ) (K := Finset.univ.erase k₀)
      (t := fun k => Finset.univ.filter fun i => g i = k) (X := fun i ω => ∑ l, w l * X i l ω)
      (fun _ _ i _ => hY i) hq (fun k hk => hcard k (Finset.ne_of_mem_erase hk))
      fun k hk => hM k (Finset.ne_of_mem_erase hk) w
    have h2 (i j : ι) : Var[fun ω => ∑ l, w l * X i l ω - ∑ l, w l * X j l ω; μ] =
        w ⬝ᵥ (Matrix.of fun l m =>
          cov[fun ω => X i l ω - X j l ω, fun ω => X i m ω - X j m ω; μ]).mulVec w := by
      rw [← variance_fun_sum_mul (hd i j)]
      simp only [mul_sub, Finset.sum_sub_distrib]
    simp only [h2, variance_fun_sum_mul (hX _)] at key
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.sum_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_sum,
      smul_eq_mul]
    rw [Fintype.sum_eq_sum_fiber_add_sum_erase g k₀ fun i =>
      w ⬝ᵥ (Matrix.of fun l m => cov[X i l, X i m; μ]).mulVec w]
    linarith

end ProbabilityTheory
