/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SingularValues.Least
public import TauCeti.Probability.RandomMatrices.Ginibre.OperatorNorm
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Probability.RandomMatrices.Ginibre.Gordon

/-!
# The extreme singular values of a Gaussian matrix

Let `G` be an `m × n` matrix with independent standard Gaussian entries, and let `h` and `g` be
standard Gaussian vectors of `ℝᵐ` and `ℝⁿ`. This file bounds the mean of the smallest and of the
largest singular value of `G` from below. Both bounds follow from Gordon's theorem in Tau Ceti,
`TauCeti.Probability.integral_norm_sub_gaussianWidth_le_integral_iInf`: the mean of
`min_{u ∈ K} ‖G u‖` is at least `𝔼 ‖h‖ - w(K)` for every nonempty set `K` of unit vectors with
Gaussian width `w(K)`.

* If `K` is the whole sphere, then `w(K) = 𝔼 ‖g‖`. This gives the lower bound
  `√m - √n ≤ 𝔼 σ_min(G)` of Davidson and Szarek.
* If `K` is a single vector, then `w(K) = 0`. This gives `𝔼 ‖h‖ ≤ 𝔼 ‖G‖`, and the transposed matrix
  gives `𝔼 ‖g‖ ≤ 𝔼 ‖G‖`. Hence `√((m + n) / π) ≤ 𝔼 ‖G‖`, which matches the upper bound
  `𝔼 ‖G‖ ≤ √m + √n` in `TauCeti.Probability.integral_l2_opNorm_toMatrix_le` up to a constant.

## Main results

* `TauCeti.Probability.integral_norm_sub_integral_norm_le_integral_minimalStretch`:
  `𝔼 ‖h‖ - 𝔼 ‖g‖ ≤ 𝔼 σ_min(G)`.
* `TauCeti.Probability.sqrt_card_sub_sqrt_card_le_integral_minimalStretch`:
  `√m - √n ≤ 𝔼 σ_min(G)` for `1 ≤ n ≤ m`.
* `ProbabilityTheory.sqrt_two_mul_finrank_div_pi_le_integral_norm_stdGaussian`:
  `√(2 d / π) ≤ 𝔼 ‖x‖` for a standard Gaussian vector in dimension `d`.
* `TauCeti.Probability.sqrt_card_add_card_div_pi_le_integral_l2_opNorm_toMatrix`:
  `√((m + n) / π) ≤ 𝔼 ‖G‖`.

## References

* Y. Gordon, *On Milman's inequality and random subspaces which escape through a mesh in `ℝⁿ`*,
  Lecture Notes in Math. 1317, 1988.
* K. R. Davidson and S. J. Szarek, *Local operator theory, random matrices and Banach spaces*,
  Handbook of the Geometry of Banach Spaces, vol. 1, 2001, Theorem II.13.
* R. van Handel, *Probability in High Dimension*, Problems 6.1 and 6.2.
* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press, 2018, Section 9.4.
* S. Mei, *Mean field asymptotics in high-dimensional statistics*, STAT 260 lecture notes,
  UC Berkeley, 2021, Lecture 14.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace ProbabilityTheory

/-- The mean norm of a standard Gaussian vector is at least `√(2 d / π)` in dimension `d`. There is
equality for `d = 1`. -/
theorem sqrt_two_mul_finrank_div_pi_le_integral_norm_stdGaussian (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] :
    √(2 * Module.finrank ℝ E / Real.pi) ≤ ∫ x, ‖x‖ ∂stdGaussian E := by
  let b := stdOrthonormalBasis ℝ E
  have hid := IsGaussian.integrable_id (μ := stdGaussian E)
  have habs (i) : ∫ x, |⟪x, b i⟫| ∂stdGaussian E = √(2 / Real.pi) := by
    have h := TauCeti.Probability.map_inner_stdGaussian_of_norm_eq_one (b.norm_eq_one i)
    rw [← integral_map (φ := fun x : E => ⟪x, b i⟫) (f := fun y => |y|) (by fun_prop)
      (by fun_prop), h, TauCeti.Probability.integral_abs_gaussianReal]
    simp
  have hsum (x : E) : ∑ i, |⟪x, b i⟫| ≤ √(Module.finrank ℝ E) * ‖x‖ := by
    refine (Real.le_sqrt_of_sq_le ?_).trans_eq (by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg x)])
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |⟪x, b i⟫|)
    simpa [b.sum_sq_inner_left] using h
  have hint : Module.finrank ℝ E * √(2 / Real.pi) ≤
      √(Module.finrank ℝ E) * ∫ x, ‖x‖ ∂stdGaussian E := by
    rw [← integral_const_mul]
    refine le_trans (le_of_eq ?_) (integral_mono (integrable_finsetSum _ fun i _ =>
      (hid.inner_const (b i)).abs) (hid.norm.const_mul _) hsum)
    rw [integral_finsetSum _ fun i _ => (hid.inner_const (b i)).abs]
    simp only [habs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with h0 | h0
  · simpa [h0] using integral_nonneg fun x : E => norm_nonneg x
  refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) hint)
    (Real.sqrt_pos.2 (Nat.cast_pos.2 h0))
  rw [mul_div_right_comm, mul_comm (2 / Real.pi), Real.sqrt_mul (Nat.cast_nonneg _)]
  simp only [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]

end ProbabilityTheory

namespace TauCeti.Probability

open EuclideanSpace

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **The expected smallest singular value of a Gaussian matrix**, sharper form:
`𝔼 ‖h‖ - 𝔼 ‖g‖ ≤ 𝔼 σ_min(G)`, where `h` and `g` are standard Gaussian vectors of `ℝᵐ` and
`ℝⁿ`.  This is Gordon's escape through a mesh with `K` the whole unit sphere. -/
theorem integral_norm_sub_integral_norm_le_integral_minimalStretch [DecidableEq n]
    [Nonempty n] :
    (∫ h, ‖h‖ ∂stdGaussian (EuclideanSpace ℝ m)) -
        ∫ g, ‖g‖ ∂stdGaussian (EuclideanSpace ℝ n) ≤
      ∫ x, (toMatrix x).toEuclideanLin.minimalStretch
        ∂stdGaussian (EuclideanSpace ℝ (m × n)) := by
  set S : Set (EuclideanSpace ℝ n) := sphere 0 1
  have hSne : S.Nonempty := ⟨EuclideanSpace.single (Classical.arbitrary n) 1, by simp [S]⟩
  have : Nonempty S := hSne.to_subtype
  have h := integral_norm_sub_gaussianWidth_le_integral_iInf (m := m) hSne le_rfl
  have hmin (x : EuclideanSpace ℝ (m × n)) :
      (⨅ u : S, ‖(toMatrix x).toEuclideanLin (u : EuclideanSpace ℝ n)‖) =
        (toMatrix x).toEuclideanLin.minimalStretch := by
    exact (sInf_image' (s := S) (f := fun u => ‖(toMatrix x).toEuclideanLin u‖)).symm.trans
      (toMatrix x).toEuclideanLin.isLeast_minimalStretch.csInf_eq
  simpa only [hmin, S, Set.gaussianWidth_sphere] using h

/-- **The expected smallest singular value of a Gaussian matrix** (Davidson and Szarek): for an
`m × n` matrix `G` with independent standard Gaussian entries and `1 ≤ n ≤ m`,
`√m - √n ≤ 𝔼 σ_min(G)`. -/
theorem sqrt_card_sub_sqrt_card_le_integral_minimalStretch [DecidableEq n] [Nonempty n]
    (hnm : Fintype.card n ≤ Fintype.card m) :
    √(Fintype.card m : ℝ) - √(Fintype.card n : ℝ) ≤
      ∫ x, (toMatrix x).toEuclideanLin.minimalStretch
        ∂stdGaussian (EuclideanSpace ℝ (m × n)) := by
  have h := sqrt_finrank_sub_sqrt_finrank_le_integral_norm_stdGaussian_sub
    (E := EuclideanSpace ℝ m) (F := EuclideanSpace ℝ n)
    (by rw [finrank_euclideanSpace]; exact Fintype.card_pos)
    (by rwa [finrank_euclideanSpace, finrank_euclideanSpace])
  rw [finrank_euclideanSpace, finrank_euclideanSpace] at h
  exact h.trans integral_norm_sub_integral_norm_le_integral_minimalStretch

/-- The mean operator norm of a Gaussian matrix is at least the mean norm of one of its columns. -/
theorem integral_norm_le_integral_l2_opNorm_toMatrix [DecidableEq n] [Nonempty n] :
    ∫ h, ‖h‖ ∂stdGaussian (EuclideanSpace ℝ m) ≤
      ∫ x, ‖toMatrix x‖ ∂stdGaussian (EuclideanSpace ℝ (m × n)) := by
  let e : EuclideanSpace ℝ n := EuclideanSpace.single (Classical.arbitrary n) 1
  have he : ‖e‖ = 1 := by simp [e]
  have h := integral_norm_sub_gaussianWidth_le_integral_iInf (m := m) (Set.singleton_nonempty e)
    (Set.singleton_subset_iff.2 (mem_sphere_zero_iff_norm.2 he))
  rw [Set.gaussianWidth_singleton, sub_zero] at h
  refine h.trans (integral_mono_of_nonneg (ae_of_all _ fun x => Real.iInf_nonneg fun u =>
    norm_nonneg _) integrable_l2_opNorm_toMatrix (ae_of_all _ fun x => ?_))
  simpa [he, Matrix.toLpLin_apply] using Matrix.l2_opNorm_mulVec (toMatrix x) e

/-- The mean operator norm of a Gaussian matrix does not change under transposition. -/
theorem integral_l2_opNorm_toMatrix_comm [DecidableEq m] [DecidableEq n] :
    ∫ x, ‖toMatrix x‖ ∂stdGaussian (EuclideanSpace ℝ (m × n)) =
      ∫ x, ‖toMatrix x‖ ∂stdGaussian (EuclideanSpace ℝ (n × m)) := by
  let e : EuclideanSpace ℝ (n × m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (m × n) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.prodComm n m)
  rw [← e.measurePreserving_stdGaussian.integral_comp e.toHomeomorph.measurableEmbedding
    fun x => ‖toMatrix x‖]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hx : toMatrix (e x) = (toMatrix x)ᴴ := by
    ext i j
    simp [e]
  exact (congrArg norm hx).trans (Matrix.l2_opNorm_conjTranspose _)

/-- **The mean operator norm of a Gaussian matrix is at least a multiple of `√(m + n)`**, the order
of the upper bound `TauCeti.Probability.integral_l2_opNorm_toMatrix_le`. -/
theorem sqrt_card_add_card_div_pi_le_integral_l2_opNorm_toMatrix [DecidableEq n] [Nonempty m]
    [Nonempty n] :
    √((Fintype.card m + Fintype.card n) / Real.pi) ≤
      ∫ x, ‖toMatrix x‖ ∂stdGaussian (EuclideanSpace ℝ (m × n)) := by
  classical
  have hm := (sqrt_two_mul_finrank_div_pi_le_integral_norm_stdGaussian
    (EuclideanSpace ℝ m)).trans (integral_norm_le_integral_l2_opNorm_toMatrix (n := n))
  have hn := (sqrt_two_mul_finrank_div_pi_le_integral_norm_stdGaussian
    (EuclideanSpace ℝ n)).trans (integral_norm_le_integral_l2_opNorm_toMatrix (n := m))
  rw [integral_l2_opNorm_toMatrix_comm (m := n)] at hn
  rw [finrank_euclideanSpace] at hm hn
  rcases le_total (Fintype.card m) (Fintype.card n) with h | h
  · refine (Real.sqrt_le_sqrt ?_).trans hn
    gcongr
    rw [two_mul]
    gcongr
  · refine (Real.sqrt_le_sqrt ?_).trans hm
    gcongr
    rw [two_mul]
    gcongr

end TauCeti.Probability
