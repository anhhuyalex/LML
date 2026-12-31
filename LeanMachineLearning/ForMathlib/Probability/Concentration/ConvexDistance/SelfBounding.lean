/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Concentration.ConvexDistance.Basic
public import TauCeti.Probability.Concentration.EntropyMethod.WeaklySelfBounding
import TauCeti.Analysis.InnerProductSpace.Projection.MetricProj

/-!
# The squared convex distance is weakly self-bounding

Let `f x` be the square of Talagrand's convex distance from `x` to a set `A`. The convex distance is
the norm of the shortest vector `w` in the convex hull of the vectors `(𝟙 (x i ≠ y i))ᵢ`, `y ∈ A`.
If only the coordinate `i` of `x` changes, then `f` decreases by at most `2 w i - (w i)²`. Since
`0 ≤ w i ≤ 1`, this is at most `1`, and the sum of the squares of these bounds is at most `4 f x`.
So the entropy method for self-bounding functions applies to `f`.

## Main results

* `TauCeti.exists_convexDistance_sq_le_update_add`: the bounds for the change of one coordinate.
* `TauCeti.convexDistance_sq_le_update_add_one`: the squared distance changes by at most one.
* `TauCeti.isWeaklySelfBounding_convexDistance_sq`: the squared distance is weakly
  `(4, 0)`-self-bounding.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Lemma 7.10.
-/

public section

open Function Metric Set
open scoped NNReal RealInnerProductSpace

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}

omit [DecidableEq ι] in
/-- The convex distance is the norm of the shortest vector `w` in the convex hull of the vectors of
the disagreements, and `‖w‖² ≤ ⟪w, v⟫` for every vector `v` of the convex hull. -/
private theorem exists_mem_convexHull_convexDistance_eq_norm [∀ i, DecidableEq (α i)]
    {A : Set (∀ i, α i)} (hA : A.Nonempty) (x : ∀ i, α i) :
    ∃ w ∈ convexHull ℝ ((fun y ↦ (WithLp.toLp 2 fun i ↦ if x i = y i then 0 else 1 :
        EuclideanSpace ℝ ι)) '' A), (convexDistance A x).toReal = ‖w‖ ∧
      ∀ v ∈ convexHull ℝ ((fun y ↦ (WithLp.toLp 2 fun i ↦ if x i = y i then 0 else 1 :
        EuclideanSpace ℝ ι)) '' A), ‖w‖ ^ 2 ≤ ⟪w, v⟫ := by
  set D : (∀ i, α i) → EuclideanSpace ℝ ι := fun y ↦
    WithLp.toLp 2 fun i ↦ if x i = y i then 0 else 1 with hD
  have hfin : (D '' A).Finite := by
    refine (Set.finite_range fun s : ι → Bool ↦
      (WithLp.toLp 2 fun i ↦ if s i then (0 : ℝ) else 1 : EuclideanSpace ℝ ι)).subset ?_
    rintro _ ⟨y, -, rfl⟩
    exact ⟨fun i ↦ decide (x i = y i), by simp [D]⟩
  obtain ⟨w, hw, h⟩ := (hfin.isCompact_convexHull (𝕜 := ℝ)).exists_infDist_eq_dist
    (hA.image _).convexHull 0
  rw [dist_zero_left] at h
  refine ⟨w, hw, ?_, fun v hv ↦ ?_⟩
  · rw [convexDistance_eq_infDist_convexHull hA, ← h, ENNReal.toReal_ofReal infDist_nonneg]
  have h1 := inner_sub_sub_nonpos_of_norm_sub_eq_infDist (convex_convexHull ℝ _) hw
    (by rw [zero_sub, norm_neg, h]) v hv
  rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h1
  linarith

/-- **The change of the squared convex distance in one coordinate.** There are numbers
`0 ≤ w i ≤ 1` whose squares have the sum `f x`, the squared convex distance, such that a change of
the coordinate `i` decreases `f` by at most `2 w i - (w i)²`. -/
theorem exists_convexDistance_sq_le_update_add (A : Set (∀ i, α i)) (x : ∀ i, α i) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧ ∑ i, w i ^ 2 = (convexDistance A x).toReal ^ 2 ∧
      ∀ i z, (convexDistance A x).toReal ^ 2 ≤
        (convexDistance A (update x i z)).toReal ^ 2 + (2 * w i - w i ^ 2) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact ⟨0, by simp, by simp, by simp⟩
  -- the vectors of the disagreements, and the shortest vectors of their convex hulls
  let D (x y : ∀ i, α i) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ if x i = y i then 0 else 1
  let K (x : ∀ i, α i) : Set (EuclideanSpace ℝ ι) := convexHull ℝ (D x '' A)
  have hmin (x) : ∃ w ∈ K x, (convexDistance A x).toReal = ‖w‖ ∧ ∀ v ∈ K x, ‖w‖ ^ 2 ≤ ⟪w, v⟫ :=
    exists_mem_convexHull_convexDistance_eq_norm hA x
  obtain ⟨w, hwK, hwd, hvar⟩ := hmin x
  have hcoord (i : ι) (v) (hv : v ∈ K x) : 0 ≤ v i ∧ v i ≤ 1 := by
    have h : K x ⊆ (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ) ⁻¹' Icc 0 1 := by
      refine convexHull_min ?_ ((convex_Icc 0 1).linear_preimage
        (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).toLinearMap)
      rintro _ ⟨y, -, rfl⟩
      by_cases h : x i = y i <;> simp [D, h]
    exact h hv
  refine ⟨w, fun i ↦ hcoord i w hwK, by rw [hwd, EuclideanSpace.real_norm_sq_eq], fun i z ↦ ?_⟩
  obtain ⟨w', hwK', hwd', -⟩ := hmin (update x i z)
  -- the vector `w` without its coordinate `i`
  let u : EuclideanSpace ℝ ι := w - EuclideanSpace.single i (w i)
  have hin (v : EuclideanSpace ℝ ι) : ⟪u, v⟫ = ⟪w, v⟫ - w i * v i := by
    simp [u, inner_sub_left, EuclideanSpace.inner_single_left]
  have hu : ‖u‖ ^ 2 = ‖w‖ ^ 2 - w i ^ 2 := by
    have h1 : ⟪w, u⟫ = ‖w‖ ^ 2 - w i * w i := by
      rw [real_inner_comm, hin, real_inner_self_eq_norm_sq]
    rw [← real_inner_self_eq_norm_sq, hin, h1]
    simp [u]
    ring
  have hle : ‖w‖ ^ 2 - w i ≤ ⟪u, w'⟫ := by
    have h : K (update x i z) ⊆ innerSL ℝ u ⁻¹' Ici (‖w‖ ^ 2 - w i) := by
      refine convexHull_min ?_ ((convex_Ici _).linear_preimage (innerSL ℝ u).toLinearMap)
      rintro _ ⟨y, hy, rfl⟩
      have h1 : ⟪u, D (update x i z) y⟫ = ⟪u, D x y⟫ := by
        rw [PiLp.inner_apply, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rcases eq_or_ne j i with rfl | hj
        · simp [u]
        · simp [D, hj]
      have h2 := hvar _ (subset_convexHull ℝ _ (mem_image_of_mem (D x) hy))
      have h3 := mul_le_mul_of_nonneg_left
        (hcoord i _ (subset_convexHull ℝ _ (mem_image_of_mem (D x) hy))).2 (hcoord i w hwK).1
      simp only [mem_preimage, mem_Ici, innerSL_apply_apply, h1, hin]
      linarith
    exact h hwK'
  rw [hwd, hwd']
  linarith [real_inner_le_norm u w', two_mul_le_add_sq ‖u‖ ‖w'‖]

/-- **The squared convex distance changes by at most one** if one coordinate is changed. -/
theorem convexDistance_sq_le_update_add_one (A : Set (∀ i, α i)) (x : ∀ i, α i) (i : ι)
    (z : α i) : (convexDistance A x).toReal ^ 2 ≤
      (convexDistance A (update x i z)).toReal ^ 2 + 1 := by
  obtain ⟨w, -, -, h⟩ := exists_convexDistance_sq_le_update_add A x
  linarith [h i z, sq_nonneg (1 - w i)]

/-- **The squared convex distance is weakly `(4, 0)`-self-bounding** (Boucheron, Lugosi and Massart,
Lemma 7.10), with its infimum over the coordinate `i` as the function without this coordinate. -/
theorem isWeaklySelfBounding_convexDistance_sq (A : Set (∀ i, α i)) :
    IsWeaklySelfBounding 4 0 (fun x ↦ (convexDistance A x).toReal ^ 2)
      fun i x ↦ ⨅ z, (convexDistance A (update x i z)).toReal ^ 2 := by
  refine isWeaklySelfBounding_def.2 ⟨fun x ↦ sq_nonneg _, fun i x y ↦ by simp only [update_idem],
    fun i x ↦ Real.iInf_nonneg fun z ↦ sq_nonneg _, fun x ↦ ?_⟩
  obtain ⟨w, hw, hsum, h⟩ := exists_convexDistance_sq_le_update_add A x
  have hbound (i : ι) : ((convexDistance A x).toReal ^ 2 -
      ⨅ z, (convexDistance A (update x i z)).toReal ^ 2) ^ 2 ≤ 4 * w i ^ 2 := by
    have : Nonempty (α i) := ⟨x i⟩
    have h1 : ⨅ z, (convexDistance A (update x i z)).toReal ^ 2 ≤
        (convexDistance A x).toReal ^ 2 := by
      simpa using ciInf_le ⟨0, by rintro _ ⟨z, rfl⟩; exact sq_nonneg _⟩ (x i)
        (f := fun z ↦ (convexDistance A (update x i z)).toReal ^ 2)
    have h2 : (convexDistance A x).toReal ^ 2 - 2 * w i ≤
        ⨅ z, (convexDistance A (update x i z)).toReal ^ 2 :=
      le_ciInf fun z ↦ by linarith [h i z, sq_nonneg (w i)]
    calc _ ≤ (2 * w i) ^ 2 := pow_le_pow_left₀ (sub_nonneg.2 h1) (by linarith) 2
      _ = 4 * w i ^ 2 := by ring
  refine (Finset.sum_le_sum fun i _ ↦ hbound i).trans_eq ?_
  rw [← Finset.mul_sum, hsum]
  simp

end TauCeti
