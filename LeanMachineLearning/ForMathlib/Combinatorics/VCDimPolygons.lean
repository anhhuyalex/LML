/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Combinatorics.SetFamily.VCDimSet
import LeanMachineLearning.ForMathlib.Analysis.Convex.PolygonDiagonals
import LeanMachineLearning.ForMathlib.Combinatorics.VCDimConvexSets
import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# The VC dimension of triangles and of intersections of half-planes

A set which is shattered by the intersections of `k` half-planes has at most `2 k + 1` points. If
there were `2 k + 2` points, they would be the corners of a convex polygon. An intersection of `k`
half-planes which contains every second corner and none of the others has to exclude two of the
others with the same half-plane. But the segment between these two corners meets the convex hull of
the corners which are contained in the half-plane. The proof works for all convex sets with convex
complement in place of the half-planes.

Triangles are intersections of three half-planes, so their VC dimension is at most `7`. Degenerate
triangles are segments, and they contain at most two points of a convexly independent set. For the
lower bound there are seven points with integer coordinates and one triangle with integer
coordinates for each of the `128` subsets.

## Main results

* `Set.vcDimSet_setOf_iInter_convex_le`: the bound `2 k + 1`.
* `Set.vcDimSet_setOf_convexHull_range_eq_seven`: the VC dimension of triangles is `7`.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.5(d).
-/

public section

open Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- An intersection of at most `k` convex sets with convex complements cannot separate a set `S`
from `k + 1` points if the convex hull of `S` meets all segments between these points. -/
private lemma false_of_subset_iInter {ι : Type*} [Fintype ι] {k : ℕ} (hk : Fintype.card ι ≤ k)
    {S : Set E} {a : Fin (k + 1) → E}
    (ha : ∀ i j, i ≠ j → (segment ℝ (a i) (a j) ∩ convexHull ℝ S).Nonempty) {H : ι → Set E}
    (hH : ∀ i, Convex ℝ (H i) ∧ Convex ℝ (H i)ᶜ) (hS : S ⊆ ⋂ i, H i)
    (hout : ∀ j, a j ∉ ⋂ i, H i) : False := by
  simp only [Set.mem_iInter, not_forall] at hout
  choose i hi using hout
  obtain ⟨j, j', hne, h⟩ := Fintype.exists_ne_map_eq_of_card_lt i (by simp; omega)
  obtain ⟨x, hx, hxS⟩ := ha j j' hne
  exact (hH (i j)).2.segment_subset (hi j) (by rw [h]; exact hi j') hx
    (convexHull_min (hS.trans (Set.iInter_subset _ _)) (hH (i j)).1 hxS)

/-- **Intersections of `k` half-planes shatter at most `2 k + 1` points.** The half-planes can be
any convex sets with convex complements. -/
theorem Set.vcDimSet_setOf_iInter_convex_le (hE : Module.finrank ℝ E = 2) (ι : Type*) [Fintype ι] :
    {A : Set E | ∃ H : ι → Set E, (∀ i, Convex ℝ (H i) ∧ Convex ℝ (H i)ᶜ) ∧
      A = ⋂ i, H i}.vcDimSet ≤ (2 * Fintype.card ι + 1 : ℕ) := by
  refine vcDimSet_le_iff.2 fun I hI => Nat.cast_le.2 ?_
  by_contra! hlt
  have hconv := ConvexIndependent.of_forall_exists_convex (K := ℝ) (fun A hA => by
    obtain ⟨H, hH, rfl⟩ := hA
    exact convex_iInter fun i => (hH i).1) hI
  obtain ⟨S, hSI, -, a, haI, ha⟩ :=
    hconv.exists_segment_inter_convexHull_nonempty hE (m := Fintype.card ι + 1) (by omega)
  obtain ⟨_, ⟨H, hH, rfl⟩, h⟩ := hI S hSI
  exact false_of_subset_iInter le_rfl ha hH (fun x hx => (h x (hSI hx)).2 hx)
    fun j hj => (haI j).2 ((h _ (haI j).1).1 hj)

/-- A convexly independent set has at most two points on a line. -/
private lemma card_le_two_of_collinear {I S : Finset E} (hI : ConvexIndependent ℝ ((↑) : I → E))
    (hS : S ⊆ I) (hc : Collinear ℝ (S : Set E)) : #S ≤ 2 := by
  by_contra! hlt
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := two_lt_card.1 hlt
  have key {u v w : E} (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S) (huv : u ≠ v) (hvw : v ≠ w)
      (h : Wbtw ℝ u v w) : False := by
    refine convexIndependent_set_iff_notMem_convexHull_sdiff.1 hI v (hS hv)
      (segment_subset_convexHull (s := (I : Set E) \ {v}) ⟨hS hu, huv⟩ ⟨hS hw, hvw.symm⟩ ?_)
    rwa [← mem_segment_iff_wbtw] at h
  have h3 : Collinear ℝ {x, y, z} := hc.subset (by simp [Set.insert_subset_iff, hx, hy, hz])
  rcases h3.wbtw_or_wbtw_or_wbtw with h | h | h
  · exact key hx hy hz hxy hyz h
  · exact key hy hz hx hyz hxz.symm h
  · exact key hz hx hy hxz.symm hxy h

/-- Triangles shatter at most seven points. -/
private lemma vcDimSet_triangle_le (hE : Module.finrank ℝ E = 2) :
    {A : Set E | ∃ y : Fin 3 → E, A = convexHull ℝ (Set.range y)}.vcDimSet ≤ (7 : ℕ) := by
  refine Set.vcDimSet_le_iff.2 fun I hI => Nat.cast_le.2 ?_
  by_contra! hlt
  have hconv := ConvexIndependent.of_forall_exists_convex (K := ℝ) (fun A hA => by
    obtain ⟨y, rfl⟩ := hA
    exact convex_convexHull ℝ _) hI
  obtain ⟨S, hSI, hS, a, haI, ha⟩ :=
    hconv.exists_segment_inter_convexHull_nonempty hE (m := 3 + 1) (by omega)
  obtain ⟨_, ⟨y, rfl⟩, h⟩ := hI S hSI
  have hSy : (S : Set E) ⊆ convexHull ℝ (Set.range y) := fun x hx => (h x (hSI hx)).2 hx
  by_cases hy : AffineIndependent ℝ y
  · have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
    let b : AffineBasis (Fin 3) ℝ E :=
      ⟨y, hy, hy.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp [hE])⟩
    have hb : convexHull ℝ (Set.range y) = ⋂ i, {x | 0 ≤ b.coord i x} :=
      b.convexHull_eq_nonneg_coord.trans (Set.ofPred_forall _)
    rw [hb] at hSy h
    refine false_of_subset_iInter (ι := Fin 3) (by simp) ha (fun i => ⟨?_, ?_⟩) hSy
      fun j hj => (haI j).2 ((h _ (haI j).1).1 hj)
    · exact (convex_Ici 0).affine_preimage (b.coord i)
    · convert (convex_Iio 0).affine_preimage (b.coord i) using 1
      ext x
      simp
  · have hc : Collinear ℝ (affineSpan ℝ (Set.range y) : Set E) := by
      rw [Collinear, ← AffineSubspace.direction_eq_vectorSpan, direction_affineSpan]
      exact not_not.1 fun h' => hy (affineIndependent_iff_not_collinear.2 h')
    have := card_le_two_of_collinear hconv hSI
      (hc.subset (hSy.trans (convexHull_subset_affineSpan _)))
    omega

/-- Twice the oriented area of a triangle in the plane. -/
local notation "area(" x ", " y ", " z ")" =>
  (Prod.fst y - Prod.fst x) * (Prod.snd z - Prod.snd x) -
    (Prod.snd y - Prod.snd x) * (Prod.fst z - Prod.fst x)

/-- Seven corners of a convex polygon. -/
local notation "corners" =>
  (![(10, 0), (6, 8), (-2, 10), (-9, 4), (-9, -4), (-2, -10), (6, -8)] : Fin 7 → ℤ × ℤ)

/-- For each set of corners, given by the binary digits of `n`, there is a triangle which contains
exactly these corners. -/
private lemma exists_triangle (n : Fin 128) : ∃ z : Fin 3 → ℤ × ℤ, 0 < area(z 0, z 1, z 2) ∧
    ∀ j : Fin 7, n.val.testBit j ↔ 0 ≤ area(z 1, z 2, corners j) ∧
      0 ≤ area(z 2, z 0, corners j) ∧ 0 ≤ area(z 0, z 1, corners j) := by
  let q : Fin 20 → ℤ × ℤ := ![(-30, -18), (-16, 21), (-31, -17), (11, -26), (32, 3), (-32, 23),
    (18, 29), (20, 16), (27, -2), (14, -15), (-32, 1), (-1, 32), (6, -32), (31, -2), (-18, 13),
    (-14, -16), (6, 8), (-2, 10), (-9, -4), (-2, -10)]
  let t : List (Fin 20 × Fin 20 × Fin 20) := [
      (0, 1, 2), (4, 10, 8), (0, 7, 6), (3, 4, 11), (0, 6, 2), (8, 17, 9), (0, 7, 17), (1, 9, 4),
      (0, 15, 11), (8, 14, 10), (0, 7, 10), (7, 10, 8), (0, 6, 1), (5, 10, 8), (0, 7, 1),
      (1, 10, 8), (0, 3, 5), (0, 4, 7), (0, 15, 16), (0, 4, 6), (0, 15, 17), (2, 8, 17),
      (7, 11, 15), (0, 4, 17), (0, 12, 1), (2, 8, 14), (7, 10, 15), (0, 4, 14), (1, 15, 6),
      (2, 8, 5), (1, 15, 7), (0, 4, 1), (0, 3, 19), (4, 6, 19), (6, 11, 19), (4, 6, 15),
      (1, 12, 11), (8, 17, 19), (1, 19, 6), (1, 19, 4), (1, 5, 3), (8, 14, 19), (14, 19, 16),
      (4, 14, 19), (3, 17, 5), (5, 19, 8), (5, 19, 6), (4, 5, 19), (0, 3, 14), (0, 8, 7),
      (0, 19, 6), (0, 8, 6), (0, 3, 17), (0, 8, 17), (2, 19, 6), (4, 11, 15), (0, 3, 1),
      (0, 8, 14), (7, 10, 19), (4, 14, 15), (0, 12, 11), (0, 8, 5), (6, 10, 19), (0, 8, 1),
      (0, 3, 8), (8, 14, 9), (3, 16, 12), (4, 11, 12), (1, 3, 11), (3, 8, 17), (1, 3, 16),
      (1, 3, 4), (1, 5, 9), (3, 8, 14), (3, 16, 14), (3, 4, 14), (3, 11, 14), (5, 9, 8),
      (5, 9, 11), (3, 6, 14), (2, 13, 10), (2, 13, 7), (9, 16, 18), (2, 13, 16), (9, 17, 18),
      (2, 13, 17), (9, 11, 18), (2, 13, 6), (1, 10, 9), (2, 13, 14), (9, 16, 10), (7, 10, 9),
      (9, 17, 10), (2, 13, 5), (9, 11, 10), (1, 2, 13), (0, 3, 4), (3, 6, 19), (3, 16, 15),
      (3, 6, 15), (9, 17, 15), (8, 17, 15), (1, 12, 16), (1, 12, 4), (9, 14, 12), (8, 14, 12),
      (12, 16, 14), (4, 14, 12), (3, 11, 5), (3, 8, 5), (3, 16, 5), (3, 4, 5), (0, 13, 10),
      (0, 3, 7), (0, 3, 16), (0, 3, 6), (0, 9, 17), (0, 13, 17), (9, 11, 15), (2, 3, 6),
      (0, 9, 1), (0, 13, 14), (3, 16, 10), (3, 7, 10), (0, 3, 11), (0, 13, 5), (0, 9, 11),
      (0, 13, 1)]
  refine ⟨![q (t.getD n 0).1, q (t.getD n 0).2.1, q (t.getD n 0).2.2], ?_⟩
  revert n
  decide +kernel

/-- Barycentric coordinates in a triangle are quotients of oriented areas. -/
private lemma mem_convexHull_range_iff (b : Module.Basis (Fin 2) ℝ E) {z : Fin 3 → ℤ × ℤ}
    (hz : 0 < area(z 0, z 1, z 2)) (w : ℤ × ℤ) :
    ((w.1 : ℝ) • b 0 + (w.2 : ℝ) • b 1) ∈
        convexHull ℝ (Set.range fun i => ((z i).1 : ℝ) • b 0 + ((z i).2 : ℝ) • b 1) ↔
      0 ≤ area(z 1, z 2, w) ∧ 0 ≤ area(z 2, z 0, w) ∧ 0 ≤ area(z 0, z 1, w) := by
  constructor
  · intro h
    have key (i j : Fin 3) (hij : ∀ k, 0 ≤ area(z i, z j, z k)) : 0 ≤ area(z i, z j, w) := by
      let ℓ : E →ₗ[ℝ] ℝ :=
        (((z j).1 : ℝ) - (z i).1) • b.coord 1 - (((z j).2 : ℝ) - (z i).2) • b.coord 0
      have hℓ (v : ℤ × ℤ) : ℓ ((v.1 : ℝ) • b 0 + (v.2 : ℝ) • b 1) =
          (((z j).1 : ℝ) - (z i).1) * v.2 - (((z j).2 : ℝ) - (z i).2) * v.1 := by
        simp [ℓ]
      have h1 := convexHull_min
        (t := {x | ℓ (((z i).1 : ℝ) • b 0 + ((z i).2 : ℝ) • b 1) ≤ ℓ x})
        (Set.range_subset_iff.2 fun k => ?_) (convex_halfSpace_ge ℓ.isLinear _) h
      · have h2 := Set.mem_ofPred_eq ▸ h1
        rw [hℓ, hℓ] at h2
        have h3 : (0 : ℝ) ≤ ((z j).1 - (z i).1) * (w.2 - (z i).2) -
          ((z j).2 - (z i).2) * (w.1 - (z i).1) := by linarith
        exact_mod_cast h3
      · have h2 : (0 : ℝ) ≤ ((z j).1 - (z i).1) * ((z k).2 - (z i).2) -
          ((z j).2 - (z i).2) * ((z k).1 - (z i).1) := by exact_mod_cast hij k
        rw [Set.mem_ofPred_eq, hℓ, hℓ]
        linarith
    refine ⟨key 1 2 ?_, key 2 0 ?_, key 0 1 ?_⟩ <;>
    · rw [Fin.forall_fin_succ, Fin.forall_fin_two]
      simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h0, h1, h2⟩
    let D (u v x : ℤ × ℤ) : ℝ := (area(u, v, x) : ℤ)
    have hD (u v x : ℤ × ℤ) : D u v x = ((v.1 : ℝ) - u.1) * (x.2 - u.2) -
      ((v.2 : ℝ) - u.2) * (x.1 - u.1) := by simp [D]
    have hz₀ : 0 < D (z 0) (z 1) (z 2) := Int.cast_pos.2 hz
    refine mem_convexHull_of_exists_fintype
      ![D (z 1) (z 2) w / D (z 0) (z 1) (z 2), D (z 2) (z 0) w / D (z 0) (z 1) (z 2),
        D (z 0) (z 1) w / D (z 0) (z 1) (z 2)]
      (fun i => ((z i).1 : ℝ) • b 0 + ((z i).2 : ℝ) • b 1) ?_ ?_
      (fun i => Set.mem_range_self i) ?_
    · rw [Fin.forall_fin_succ, Fin.forall_fin_two]
      exact ⟨div_nonneg (Int.cast_nonneg h0) hz₀.le, div_nonneg (Int.cast_nonneg h1) hz₀.le,
        div_nonneg (Int.cast_nonneg h2) hz₀.le⟩
    · simp only [Fin.sum_univ_three, Matrix.cons_val]
      field_simp
      simp only [hD]
      ring
    · simp only [Fin.sum_univ_three, Matrix.cons_val]
      match_scalars <;> field_simp <;> simp only [hD] <;> ring

/-- **The VC dimension of triangles is `7`** (van Handel, Problem 7.5(d)). The triangles are the
convex hulls of three points, which may be equal or on a line. -/
theorem Set.vcDimSet_setOf_convexHull_range_eq_seven (hE : Module.finrank ℝ E = 2) :
    {A : Set E | ∃ y : Fin 3 → E, A = convexHull ℝ (range y)}.vcDimSet = 7 := by
  classical
  refine le_antisymm (vcDimSet_triangle_le hE) ?_
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  let b : Module.Basis (Fin 2) ℝ E := Module.finBasisOfFinrankEq ℝ E hE
  let F (w : ℤ × ℤ) : E := (w.1 : ℝ) • b 0 + (w.2 : ℝ) • b 1
  have hF : Function.Injective F := fun v w h => by
    have h0 := congrArg (b.coord 0) h
    have h1 := congrArg (b.coord 1) h
    simp only [F, map_add, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self] at h0 h1
    exact Prod.ext (by simpa using h0) (by simpa using h1)
  have hc : Function.Injective corners := by decide
  have hcard : #(Finset.image (fun j => F (corners j)) Finset.univ) = 7 := by
    rw [Finset.card_image_of_injective _ (f := fun j => F (corners j)) (hF.comp hc),
      Finset.card_univ, Fintype.card_fin]
  rw [show (7 : ℕ∞) = (7 : ℕ) from rfl, ← hcard]
  refine card_le_vcDimSet fun u _ => ?_
  obtain ⟨z, hz, h⟩ := exists_triangle
    ⟨Nat.ofBits fun j : Fin 7 => decide (F (corners j) ∈ u), Nat.ofBits_lt_two_pow _⟩
  refine ⟨_, ⟨fun i => F (z i), rfl⟩, fun x hx => ?_⟩
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
  refine (mem_convexHull_range_iff b hz _).trans ((h j).symm.trans ?_)
  rw [Nat.testBit_ofBits_lt _ _ j.isLt]
  exact decide_eq_true_iff

end
