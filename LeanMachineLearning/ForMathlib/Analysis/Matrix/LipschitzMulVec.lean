/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
import LeanMachineLearning.ForMathlib.Analysis.Normed.PiLpLipschitz
import TauCeti.Algebra.BigOperators.Finset.WeightedCauchySchwarz

/-!
# Lipschitz functions of the coordinates of a matrix-vector product

Let `A` be a real matrix and let `φ k` be `D`-Lipschitz functions of one real variable. Then the map
`v ↦ (φ k ((A v) k))ₖ` between Euclidean spaces is Lipschitz with the constant `D ‖A‖`, where `‖A‖`
is the `ℓ²` operator norm. In models with random patterns, the rows of `A` are the patterns, `v` is
a configuration, and `φ k` is the energy of the pattern `k` or its derivative.

## Main results

* `Matrix.norm_toLp_comp_mulVec_sub_le`: the Lipschitz bound.
* `Matrix.abs_sum_comp_mulVec_sub_le`: the Lipschitz bound for the sum of the coordinates, with the
  additional factor `√m`, where `m` is the number of rows.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses, Volume I*, Springer 2011, Section 3.1, uses
  this bound in the proof of Lemma 3.1.14.
-/

public section

open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {φ : m → ℝ → ℝ} {D : ℝ}

/-- **Lipschitz functions of the coordinates of `A v`.** If every `φ k` is `D`-Lipschitz, then
`v ↦ (φ k ((A v) k))ₖ` is `D ‖A‖`-Lipschitz for the Euclidean norms. -/
theorem norm_toLp_comp_mulVec_sub_le (hφ : ∀ k a b, |φ k a - φ k b| ≤ D * |a - b|)
    (A : Matrix m n ℝ) (v w : EuclideanSpace ℝ n) :
    ‖WithLp.toLp 2 (fun k => φ k ((A *ᵥ v.ofLp) k)) - WithLp.toLp 2 fun k => φ k ((A *ᵥ w.ofLp) k)‖
      ≤ D * ‖A‖ * ‖v - w‖ := by
  rcases isEmpty_or_nonempty m with _ | ⟨⟨k₀⟩⟩
  · simp [Subsingleton.elim A 0]
  have hD0 : 0 ≤ D := by simpa using (abs_nonneg _).trans (hφ k₀ 1 0)
  have hlip (k : m) : LipschitzWith D.toNNReal (φ k) := LipschitzWith.of_dist_le_mul fun a b => by
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal D hD0]
    exact hφ k a b
  have h := (PiLp.lipschitzWith_toLp_comp (p := 2) hlip).dist_le_mul
    (WithLp.toLp 2 (A *ᵥ v.ofLp)) (WithLp.toLp 2 (A *ᵥ w.ofLp))
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal D hD0] at h
  have e : WithLp.toLp 2 (A *ᵥ v.ofLp) - WithLp.toLp 2 (A *ᵥ w.ofLp) =
      WithLp.toLp 2 (A *ᵥ (v - w).ofLp) := by
    rw [← WithLp.toLp_sub, WithLp.ofLp_sub, mulVec_sub]
  rw [e] at h
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (l2_opNorm_mulVec A (v - w)) hD0)

/-- **The sum of Lipschitz functions of the coordinates of `A v`** is Lipschitz with the constant
`D √m ‖A‖`, where `m` is the number of rows. -/
theorem abs_sum_comp_mulVec_sub_le (hφ : ∀ k a b, |φ k a - φ k b| ≤ D * |a - b|)
    (A : Matrix m n ℝ) (v w : EuclideanSpace ℝ n) :
    |∑ k, φ k ((A *ᵥ v.ofLp) k) - ∑ k, φ k ((A *ᵥ w.ofLp) k)| ≤
      √(Fintype.card m) * (D * ‖A‖ * ‖v - w‖) := by
  have h := norm_toLp_comp_mulVec_sub_le hφ A v w
  rw [← WithLp.toLp_sub, EuclideanSpace.norm_eq] at h
  simp only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] at h
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.univ.sum_abs_le_sqrt_card_mul_sqrt_sum_sq
    _).trans (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)))

end Matrix
