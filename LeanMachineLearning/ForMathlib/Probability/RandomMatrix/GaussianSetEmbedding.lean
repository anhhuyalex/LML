/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import TauCeti.Analysis.Matrix.RowMajor
public import TauCeti.Probability.Distributions.Gaussian.Width
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.SquaredLipschitz
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.WidthConvexHull
import LeanMachineLearning.ForMathlib.Probability.Moments.EntropyChaining
import TauCeti.Analysis.Matrix.RowMajor.L2OpNorm
import TauCeti.Probability.RandomMatrices.Ginibre.RestrictedSingularValues

/-!
# Gaussian random projections of arbitrary sets

Let `Γ = d^{-1/2} G` for a matrix `G` with `d` rows and independent standard Gaussian entries, and
let `A` be a set of vectors. The Johnson–Lindenstrauss lemma says that `Γ` almost preserves the
distances of the points of a finite set `A` if `d` is large compared with `log |A|`. For an
arbitrary set the right quantity is the Gaussian width `w` of the set `T` of the normalized
differences of the points of `A`: it is enough that `d` is large compared with `w²`. By Dudley's
inequality, `w` is at most a constant times the entropy integral of `T`.

## Main results

* `ProbabilityTheory.measureReal_exists_lt_abs_norm_sq_sub_one_le`: with probability at least
  `1 - δ`, `|‖Γ u‖² - 1| ≤ ε` for all `u` in a set of unit vectors at once.
* `ProbabilityTheory.measureReal_exists_lt_abs_norm_sq_sub_one_le_of_integral_sq_le`: the same
  if the means of the largest and the smallest value of `‖Γ u‖²` are close to `1`.
* `ProbabilityTheory.measureReal_exists_lt_abs_norm_sq_sub_norm_sq_le`: with probability at least
  `1 - δ`, `Γ` multiplies the squares of all distances of a set by factors in `[1 - ε, 1 + ε]`.
* `ProbabilityTheory.ofReal_gaussianWidth_le_lintegral_sqrt_log`: the Gaussian width of a bounded
  set is at most `9` times its entropy integral.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorems 5.10 and 13.15.
* Y. Gordon, *On Milman's inequality and random subspaces which escape through a mesh in ℝⁿ*
  (1988).
* B. Klartag and S. Mendelson, *Empirical processes and random projections*, J. Funct. Anal. **225**
  (2005), 229–245.
-/

public section

open MeasureTheory Metric Set
open EuclideanSpace (toMatrix)
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Gaussian projections of a set of unit vectors.** Let `Γ = d^{-1/2} G` for a standard Gaussian
matrix `G` with `d` rows, and let `K` be a set of unit vectors with Gaussian width `w`. If
`3 (w + 1 + √(2 log (2 / δ))) ≤ ε √d` with `ε ≤ 1`, then with probability at least `1 - δ` all
`u ∈ K` satisfy `|‖Γ u‖² - 1| ≤ ε`. -/
theorem measureReal_exists_lt_abs_norm_sq_sub_one_le [DecidableEq n]
    {K : Set (EuclideanSpace ℝ n)} (hK : K ⊆ sphere 0 1) {ε δ : ℝ} (hε : ε ≤ 1) (hδ : 0 < δ)
    (h : 3 * (K.gaussianWidth + 1 + √(2 * Real.log (2 / δ))) ≤ ε * √(Fintype.card m : ℝ)) :
    (stdGaussian (EuclideanSpace ℝ (m × n))).real
        {x | ∃ u ∈ K, ε <
          |‖((√(Fintype.card m : ℝ))⁻¹ • toMatrix x).toEuclideanLin u‖ ^ 2 - 1|} ≤ δ := by
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · exact measureReal_le_one.trans hδ1
  have hlog : 0 ≤ 2 * Real.log (2 / δ) :=
    mul_nonneg zero_le_two (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
  have hw : 0 ≤ K.gaussianWidth := gaussianWidth_nonneg (isBounded_sphere.subset hK)
  set d : ℝ := (Fintype.card m : ℝ) with hd_def
  set s := √(2 * Real.log (2 / δ))
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hd : 0 < √d := (Real.sqrt_nonneg d).lt_of_ne fun h0 ↦ by
    rw [← h0, mul_zero] at h
    linarith
  have hr : (K.gaussianWidth + 1) / √d + s / √d ≤ ε / 3 := by
    rw [← add_div, div_le_iff₀ hd]
    linarith
  have hw1 : K.gaussianWidth / √d ≤ (K.gaussianWidth + 1) / √d := by gcongr; linarith
  refine (measureReal_mono fun x hx ↦ ?_).trans
    ((TauCeti.Probability.gordon_tail (m := m) hK (t := s / √d) (by positivity)).trans_eq ?_)
  · obtain ⟨u, hu, hxu⟩ := hx
    refine ⟨u, hu, fun hmem ↦ hxu.not_ge (abs_le.2 ?_)⟩
    set y := ‖((√d)⁻¹ • toMatrix x).toEuclideanLin u‖
    have h1 : 1 - ε / 3 ≤ y := by linarith [hmem.1]
    have h2 : y ≤ 1 + ε / 3 := by linarith [hmem.2]
    have hy : 0 ≤ y := norm_nonneg _
    constructor <;> nlinarith only [h1, h2, hy, hε]
  · have hsq : -d * (s / √d) ^ 2 / 2 = -Real.log (2 / δ) := by
      rw [div_pow, Real.sq_sqrt hlog, Real.sq_sqrt (Nat.cast_nonneg _)]
      have : d ≠ 0 := (Real.sqrt_pos.1 hd).ne'
      rw [← hd_def]
      field_simp
    rw [hsq, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp

/-- **Gaussian projections of a set of unit vectors, from the means.** Let `Γ = d^{-1/2} G` for a
standard Gaussian matrix `G` with `d` rows, and let `K` be a set of unit vectors. Suppose that the
mean of `sup_{u ∈ K} ‖Γ u‖²` is at most `1 + M` and the mean of `inf_{u ∈ K} ‖Γ u‖²` is at least
`1 - M`. If `20 (M² d + log (2 / δ)) ≤ ε² d` with `0 ≤ ε ≤ 1`, then with probability at least
`1 - δ` all `u ∈ K` satisfy `|‖Γ u‖² - 1| ≤ ε`. -/
theorem measureReal_exists_lt_abs_norm_sq_sub_one_le_of_integral_sq_le [DecidableEq n]
    {K : Set (EuclideanSpace ℝ n)} (hK : K ⊆ sphere 0 1) {ε δ M : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1)
    (hδ : 0 < δ)
    (hsup : ∫ x : EuclideanSpace ℝ (m × n), (⨆ u : K,
      ‖((√(Fintype.card m : ℝ))⁻¹ • toMatrix x).toEuclideanLin (u : EuclideanSpace ℝ n)‖) ^ 2
        ∂stdGaussian _ ≤ 1 + M)
    (hinf : 1 - M ≤ ∫ x : EuclideanSpace ℝ (m × n), (⨅ u : K,
      ‖((√(Fintype.card m : ℝ))⁻¹ • toMatrix x).toEuclideanLin (u : EuclideanSpace ℝ n)‖) ^ 2
        ∂stdGaussian _)
    (h : 20 * (M ^ 2 * Fintype.card m + Real.log (2 / δ)) ≤ ε ^ 2 * Fintype.card m) :
    (stdGaussian (EuclideanSpace ℝ (m × n))).real
        {x | ∃ u ∈ K, ε <
          |‖((√(Fintype.card m : ℝ))⁻¹ • toMatrix x).toEuclideanLin u‖ ^ 2 - 1|} ≤ δ := by
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · exact measureReal_le_one.trans hδ1
  have ht : 0 < Real.log (2 / δ) := Real.log_pos ((one_lt_div hδ).2 (by linarith))
  have hd : (0 : ℝ) < Fintype.card m := (Nat.cast_nonneg _).lt_of_ne fun h0 ↦ by
    rw [← h0] at h
    linarith
  have hK1 (u : K) : ‖(u : EuclideanSpace ℝ n)‖ = 1 := mem_sphere_zero_iff_norm.1 (hK u.property)
  have hc0 : 0 ≤ (√(Fintype.card m : ℝ))⁻¹ := by positivity
  have hL (u : K) : LipschitzWith (√(Fintype.card m : ℝ))⁻¹.toNNReal
      fun x : EuclideanSpace ℝ (m × n) ↦
      ‖((√(Fintype.card m : ℝ))⁻¹ • toMatrix x).toEuclideanLin (u : EuclideanSpace ℝ n)‖ := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.coe_toNNReal _ hc0, Real.dist_eq]
    simp only [map_smul, LinearMap.smul_apply, norm_smul, Real.norm_of_nonneg hc0]
    rw [← mul_sub, abs_mul, abs_of_nonneg hc0]
    gcongr
    have hu := EuclideanSpace.lipschitzWith_iSup_norm_toEuclideanLin_toMatrix (m := m)
      (K := {(u : EuclideanSpace ℝ n)}) (R := 1) (by simp [hK1 u])
    simpa [Real.dist_eq] using hu.dist_le_mul x y
  have hbdd (x : EuclideanSpace ℝ (m × n)) : BddAbove (range fun u : K ↦
      ‖((√(Fintype.card m : ℝ))⁻¹ • toMatrix x).toEuclideanLin (u : EuclideanSpace ℝ n)‖) := by
    set L := LinearMap.toContinuousLinearMap
      ((√(Fintype.card m : ℝ))⁻¹ • toMatrix x).toEuclideanLin
    refine ⟨‖L‖, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact (L.le_opNorm u).trans_eq (by rw [hK1 u, mul_one])
  have h20 : 20 * (M ^ 2 + (√(Fintype.card m : ℝ))⁻¹ ^ 2 * Real.log (2 / δ)) ≤ ε ^ 2 := by
    rw [inv_pow, Real.sq_sqrt hd.le]
    refine le_of_mul_le_mul_right ((le_of_eq ?_).trans h) hd
    field_simp
  rw [← Real.coe_toNNReal _ hc0] at h20
  simpa only [Subtype.exists, exists_prop] using
    LipschitzWith.measureReal_exists_lt_abs_sq_sub_one_le hL (fun _ _ ↦ norm_nonneg _) hbdd hε0 hε
      hδ hsup hinf h20

/-- If a linear map changes the square of the distance of two points of `A` by a factor outside
`[1 - ε, 1 + ε]`, then it does so for a normalized difference of two points of `A`. -/
theorem exists_mem_image_offDiag_lt_abs_norm_sq_sub_one {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →ₗ[ℝ] F) {A : Set E}
    {ε : ℝ} {a b : E} (ha : a ∈ A) (hb : b ∈ A)
    (h : ε * ‖a - b‖ ^ 2 < |‖L (a - b)‖ ^ 2 - ‖a - b‖ ^ 2|) :
    ∃ u ∈ (fun p : E × E ↦ ‖p.1 - p.2‖⁻¹ • (p.1 - p.2)) '' A.offDiag, ε < |‖L u‖ ^ 2 - 1| := by
  have hab : a ≠ b := by
    rintro rfl
    simp at h
  have hpos : 0 < ‖a - b‖ := norm_sub_pos_iff.2 hab
  refine ⟨_, ⟨(a, b), ⟨ha, hb, hab⟩, rfl⟩, ?_⟩
  have heq : ‖L (‖a - b‖⁻¹ • (a - b))‖ ^ 2 - 1 =
      (‖L (a - b)‖ ^ 2 - ‖a - b‖ ^ 2) / ‖a - b‖ ^ 2 := by
    rw [map_smul, norm_smul, norm_inv, norm_norm]
    field_simp
  rw [heq, abs_div, abs_of_pos (pow_pos hpos 2), lt_div_iff₀ (pow_pos hpos 2)]
  exact h

/-- **The Johnson–Lindenstrauss lemma for arbitrary sets.** Let `Γ = d^{-1/2} G` for a standard
Gaussian matrix `G` with `d` rows, let `A` be any set of vectors, and let `w` be the Gaussian width
of the set of the normalized differences of its points. If
`3 (w + 1 + √(2 log (2 / δ))) ≤ ε √d` with `ε ≤ 1`, then with probability at least `1 - δ` all
`a, b ∈ A` satisfy `|‖Γ (a - b)‖² - ‖a - b‖²| ≤ ε ‖a - b‖²`. -/
theorem measureReal_exists_lt_abs_norm_sq_sub_norm_sq_le [DecidableEq n]
    (A : Set (EuclideanSpace ℝ n)) {ε δ : ℝ} (hε : ε ≤ 1) (hδ : 0 < δ)
    (h : 3 * (((fun p : EuclideanSpace ℝ n × EuclideanSpace ℝ n ↦
        ‖p.1 - p.2‖⁻¹ • (p.1 - p.2)) '' A.offDiag).gaussianWidth + 1 +
          √(2 * Real.log (2 / δ))) ≤ ε * √(Fintype.card m : ℝ)) :
    (stdGaussian (EuclideanSpace ℝ (m × n))).real
        {x | ∃ a ∈ A, ∃ b ∈ A, ε * ‖a - b‖ ^ 2 <
          |‖((√(Fintype.card m : ℝ))⁻¹ • toMatrix x).toEuclideanLin (a - b)‖ ^ 2 -
            ‖a - b‖ ^ 2|} ≤ δ := by
  refine (measureReal_mono ?_).trans (measureReal_exists_lt_abs_norm_sq_sub_one_le ?_ hε hδ h)
  · rintro x ⟨a, ha, b, hb, hab⟩
    exact exists_mem_image_offDiag_lt_abs_norm_sq_sub_one _ ha hb hab
  · rintro _ ⟨p, hp, rfl⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_sub_pos_iff.2 hp.2.2).ne'

/-- **Dudley's inequality for the Gaussian width.** The Gaussian width of a bounded set `K` is at
most `9 ∫₀^∞ √(log N(K, ε)) dε` with the covering numbers `N(K, ε)` for the norm. -/
theorem ofReal_gaussianWidth_le_lintegral_sqrt_log {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK : Bornology.IsBounded K) :
    ENNReal.ofReal K.gaussianWidth ≤ 9 * ∫⁻ ε in Ioi (0 : ℝ),
      (ENNReal.log (externalCoveringNumber ε.toNNReal K : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ) := by
  rw [← expectedSup_inner_stdGaussian hK]
  exact expectedSup_le_lintegral_sqrt_log_externalCoveringNumber
    hasSubgaussianMGF_inner_sub_stdGaussian
    (fun u ↦ integral_strongDual_stdGaussian (innerSL ℝ u)) K

end ProbabilityTheory
