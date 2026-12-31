/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Concentration.ConvexDistance.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Probability.Moments.Variance

/-!
# Talagrand's convex distance inequality on a product over any finite index type

`ConvexDistance.sum_mul_exp_convexDist_sq_le` is proved by induction on the number of coordinates
`Fin n`. Here it is transported to an arbitrary finite index type `ι` through
`Fintype.equivFin`.

* `ConvexDistance.convexDist_comp_equiv`: the convex distance is invariant under reindexing.
* `ConvexDistance.sum_mul_exp_convexDist_sq_le_of_fintype`: for product weights `p i`, and a finite
  set `A` of positive mass, `∑ x, ∏ i, p i (x i) * exp (d (A, x)² / 4) ≤ 1 / P (A)`.
-/

@[expose] public section

open Finset Metric

namespace ConvexDistance

variable {ι κ Ω : Type*} [Fintype ι] [Fintype κ] [DecidableEq Ω]

/-- Reindexing a product by an equivalence of the index types transports the mismatch vectors by
the coordinate permutation isometry. -/
theorem mismatchVec_comp_equiv (e : ι ≃ κ) (x y : ι → Ω) :
    mismatchVec (x ∘ e.symm) (y ∘ e.symm) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e (mismatchVec x y) := by
  ext k
  simp [mismatchVec_apply]

/-- **The convex distance does not depend on the indexing of the coordinates.** -/
theorem convexDist_comp_equiv (e : ι ≃ κ) (A : Set (ι → Ω)) (x : ι → Ω) :
    convexDist ((fun y => y ∘ e.symm) '' A) (x ∘ e.symm) = convexDist A x := by
  set T := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e with hT
  have h1 : mismatchVec (x ∘ e.symm) '' ((fun y => y ∘ e.symm) '' A) =
      T '' (mismatchVec x '' A) := by
    rw [← Set.image_comp, ← Set.image_comp]
    refine Set.image_congr fun y _ => ?_
    exact mismatchVec_comp_equiv e x y
  rw [convexDist_def, convexDist_def, h1]
  have h2 : T '' convexHull ℝ (mismatchVec x '' A) =
      convexHull ℝ (T '' (mismatchVec x '' A)) :=
    LinearMap.image_convexHull T.toLinearIsometry.toLinearMap _
  rw [← h2]
  have := Metric.infDist_image (x := (0 : EuclideanSpace ℝ ι))
    (t := convexHull ℝ (mismatchVec x '' A)) T.isometry
  rw [map_zero] at this
  exact this

section Fintype

variable [Fintype Ω]

/-- **Talagrand's convex distance inequality** on a product over a finite index type `ι`. For
product weights `p i`, nonnegative with sum one, and a finite set `A` of positive mass,
`∑ x, (∏ i, p i (x i)) exp (d (A, x)² / 4) ≤ 1 / P (A)`. -/
theorem sum_mul_exp_convexDist_sq_le_of_fintype [DecidableEq ι] (p : ι → Ω → ℝ)
    (hp0 : ∀ i ω, 0 ≤ p i ω) (hp1 : ∀ i, ∑ ω, p i ω = 1) (A : Finset (ι → Ω))
    (hA : 0 < prodMass p A) :
    ∑ x, (∏ i, p i (x i)) * Real.exp (convexDist (A : Set (ι → Ω)) x ^ 2 / 4) ≤
      (prodMass p A)⁻¹ := by
  set e := Fintype.equivFin ι with he
  set Φ : (ι → Ω) ≃ (Fin (Fintype.card ι) → Ω) := Equiv.arrowCongr e (Equiv.refl Ω) with hΦ
  have hΦapp : ∀ y : ι → Ω, Φ y = y ∘ e.symm := fun y => rfl
  set p' : Fin (Fintype.card ι) → Ω → ℝ := fun k => p (e.symm k) with hp'
  have hprod : ∀ y : ι → Ω, ∏ k, p' k (Φ y k) = ∏ i, p i (y i) := by
    intro y
    exact Fintype.prod_equiv e.symm _ _ fun k => rfl
  have hmass : prodMass p' (A.map Φ.toEmbedding) = prodMass p A := by
    rw [prodMass_def, prodMass_def, Finset.sum_map]
    exact Finset.sum_congr rfl fun y _ => hprod y
  have hcoe : ((A.map Φ.toEmbedding : Finset _) : Set (Fin (Fintype.card ι) → Ω)) =
      (fun y => y ∘ e.symm) '' (A : Set (ι → Ω)) := by
    rw [Finset.coe_map]; rfl
  have key := sum_mul_exp_convexDist_sq_le (Fintype.card ι) p'
    (fun k ω => hp0 _ _) (fun k => hp1 _) (A.map Φ.toEmbedding) (by rwa [hmass])
  rw [hmass, ← Equiv.sum_comp Φ] at key
  refine le_of_eq_of_le (Finset.sum_congr rfl fun x _ => ?_) key
  rw [hprod x, hcoe, hΦapp x, convexDist_comp_equiv]

end Fintype

end ConvexDistance
