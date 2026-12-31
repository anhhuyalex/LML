/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Independent
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The cyclic order of points in convex position in the plane

The points of a convexly independent finite set in a real vector space of dimension two are the
corners of a convex polygon. This file numbers them in the cyclic order of the polygon. The order is
characterized by the diagonals: if `a < c < b < d`, then the segments `[x a, x b]` and `[x c, x d]`
intersect.

For the proof, take one of the points, `p`, and a linear functional `f` with `f p < f x` for the
other points `x`. The other points are sorted by the slopes of the lines from `p`.

## Main results

* `ConvexIndependent.exists_fin_segment_inter_segment_nonempty`: the cyclic order.
* `ConvexIndependent.exists_segment_inter_convexHull_nonempty`: among `2 m` points in convex
  position there are `m` points whose convex hull meets all segments between the other points.
-/

public section

open Finset

section Plane

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {f g : E →ₗ[ℝ] ℝ}

/-- Twice the oriented area of the triangle `x y z` in the coordinates `f` and `g`. -/
local notation "area(" f ", " g "; " x ", " y ", " z ")" =>
  f (y - x) * g (z - x) - g (y - x) * f (z - x)

private lemma eq_of_coord (h : ∀ u, f u = 0 → g u = 0 → u = 0) {u v : E} (hf : f u = f v)
    (hg : g u = g v) : u = v :=
  sub_eq_zero.1 (h _ (by rw [map_sub, hf, sub_self]) (by rw [map_sub, hg, sub_self]))

/-- The diagonals of a convex quadrilateral intersect. -/
private lemma segment_inter_segment_nonempty (h : ∀ u, f u = 0 → g u = 0 → u = 0) {a b c d : E}
    (h1 : 0 < area(f, g; a, c, b)) (h2 : 0 < area(f, g; a, c, d))
    (h3 : 0 < area(f, g; a, b, d)) (h4 : 0 < area(f, g; c, b, d)) :
    (segment ℝ a b ∩ segment ℝ c d).Nonempty := by
  set A := area(f, g; a, c, d) with hA
  set B := area(f, g; c, b, d) with hB
  set C := area(f, g; a, c, b) with hC
  set D := area(f, g; a, b, d) with hD
  have hsum : C + D = A + B := by
    simp only [hA, hB, hC, hD, map_sub]
    ring
  have hs : 0 < A + B := by positivity
  refine ⟨(B / (A + B)) • a + (A / (A + B)) • b,
    ⟨_, _, by positivity, by positivity, by field_simp; ring, rfl⟩,
    ⟨D / (A + B), C / (A + B), by positivity, by positivity, by
      rw [← add_div, add_comm D, hsum, div_self hs.ne'], ?_⟩⟩
  refine eq_of_coord h ?_ ?_ <;>
  · simp only [map_add, map_smul, smul_eq_mul]
    field_simp
    simp only [hA, hB, hC, hD, map_sub]
    ring

/-- If `v` is between `u` and `w`, seen from `p`, and not beyond the line `u w`, then it is in the
triangle `p u w`. -/
private lemma mem_convexHull_of_area (h : ∀ u, f u = 0 → g u = 0 → u = 0) {p u v w : E}
    (h1 : 0 < area(f, g; p, u, v)) (h2 : 0 < area(f, g; p, v, w))
    (h3 : area(f, g; u, v, w) ≤ 0) : v ∈ convexHull ℝ {p, u, w} := by
  set A := area(f, g; p, u, v) with hA
  set B := area(f, g; p, v, w) with hB
  set C := area(f, g; u, v, w) with hC
  have hs : 0 < A + B - C := by linarith
  refine mem_convexHull_of_exists_fintype ![-C / (A + B - C), B / (A + B - C), A / (A + B - C)]
    ![p, u, w] (fun i => ?_) ?_ (fun i => ?_) (eq_of_coord h ?_ ?_)
  · fin_cases i
    · exact div_nonneg (neg_nonneg.2 h3) hs.le
    · exact div_nonneg h2.le hs.le
    · exact div_nonneg h1.le hs.le
  · simp only [Fin.sum_univ_three, Matrix.cons_val]
    field_simp
    ring
  · fin_cases i <;> simp
  all_goals
    simp only [Fin.sum_univ_three, Matrix.cons_val, map_add, map_smul, smul_eq_mul]
    field_simp
    simp only [hA, hB, hC, map_sub]
    ring

/-- Coordinates in which a point `p` of a finite set in convex position is on the left of all
others. -/
private lemma exists_coord (hE : Module.finrank ℝ E = 2) {I : Finset E}
    (hI : ConvexIndependent ℝ ((↑) : I → E)) {p q : E} (hp : p ∈ I) (hq : q ∈ I) (hqp : q ≠ p) :
    ∃ f g : E →ₗ[ℝ] ℝ, (∀ u, f u = 0 → g u = 0 → u = 0) ∧ ∀ u ∈ I, u ≠ p → f p < f u := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  let e : E ≃ₗ[ℝ] (Fin 2 → ℝ) := LinearEquiv.ofFinrankEq _ _ (by simp [hE])
  have hfin : (e '' ((I : Set E) \ {p})).Finite := (I.finite_toSet.sdiff).image _
  have hnot : e p ∉ convexHull ℝ (e '' ((I : Set E) \ {p})) := by
    rw [← e.coe_toLinearMap, ← LinearMap.image_convexHull]
    rintro ⟨x, hx, hxp⟩
    rw [e.injective hxp] at hx
    exact convexIndependent_set_iff_notMem_convexHull_sdiff.1 hI p hp hx
  obtain ⟨φ, r, h1, h2⟩ := geometric_hahn_banach_point_closed (E := Fin 2 → ℝ)
    (convex_convexHull ℝ _) (hfin.isClosed_convexHull ℝ) hnot
  let f : E →ₗ[ℝ] ℝ := φ.toLinearMap ∘ₗ e.toLinearMap
  have hf (u : E) (hu : u ∈ I) (hup : u ≠ p) : f p < f u :=
    h1.trans (h2 _ (subset_convexHull ℝ _ (Set.mem_image_of_mem _ ⟨hu, hup⟩)))
  have hf0 : f ≠ 0 := fun h => by simpa [h] using hf q hq hqp
  have hker : Module.finrank ℝ (LinearMap.ker f) = Module.finrank ℝ ℝ := by
    have h3 := Module.Dual.finrank_ker_add_one_of_ne_zero hf0
    rw [Module.finrank_self]
    omega
  obtain ⟨g, hg⟩ := (LinearEquiv.ofFinrankEq _ _ hker).toLinearMap.exists_extend
  refine ⟨f, g, fun u hu hu' => ?_, hf⟩
  have h4 := LinearMap.congr_fun hg ⟨u, hu⟩
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, hu', LinearEquiv.coe_toLinearMap] at h4
  exact congrArg Subtype.val ((LinearEquiv.map_eq_zero_iff _).1 h4.symm)

/-- A finite set on which `t` is injective can be numbered so that `t` is increasing. -/
private lemma exists_fin_strictMono {E : Type*} {J : Finset E} {t : E → ℝ}
    (ht : Set.InjOn t J) {m : ℕ} (hm : #J = m) :
    ∃ x : Fin m → E, (∀ i, x i ∈ J) ∧ StrictMono (t ∘ x) := by
  have hc : #(J.image t) = m := (card_image_of_injOn ht).trans hm
  have h (i : Fin m) : ∃ u ∈ J, t u = (J.image t).orderEmbOfFin hc i :=
    mem_image.1 (orderEmbOfFin_mem _ hc i)
  choose x hx hxt using h
  refine ⟨x, hx, fun i j hij => ?_⟩
  simp only [Function.comp_apply, hxt]
  exact (orderEmbOfFin _ hc).strictMono hij

/-- The lines from a corner `p` to the other corners of a convex polygon have different slopes. -/
private lemma injOn_slope [DecidableEq E] (h : ∀ u, f u = 0 → g u = 0 → u = 0) {I : Finset E}
    {p : E} (hout : ∀ u ∈ (I : Set E), u ∉ convexHull ℝ ((I : Set E) \ {u})) (hp : p ∈ I)
    (hf0 : ∀ u ∈ I.erase p, 0 < f (u - p)) :
    Set.InjOn (fun u => g (u - p) / f (u - p)) (I.erase p) := by
  intro u hu v hv huv
  by_contra hne
  wlog hle : f (u - p) ≤ f (v - p) generalizing u v with H
  · exact H hv hu huv.symm (Ne.symm hne) (not_le.1 hle).le
  have hu0 := hf0 u hu
  have hv0 := hf0 v hv
  refine hout u (mem_of_mem_erase hu) (segment_subset_convexHull (s := (I : Set E) \ {u})
    ⟨hp, (ne_of_mem_erase hu).symm⟩ ⟨mem_of_mem_erase hv, Ne.symm hne⟩
    ⟨1 - f (u - p) / f (v - p), f (u - p) / f (v - p), sub_nonneg.2 ((div_le_one hv0).2 hle),
      by positivity, by ring, ?_⟩)
  have hg := (div_eq_div_iff hu0.ne' hv0.ne').1 huv
  refine eq_of_coord h ?_ ?_ <;>
  · simp only [map_add, map_smul, smul_eq_mul]
    field_simp
    simp only [map_sub] at hg ⊢
    linarith

/-- **The cyclic order of points in convex position in the plane:** the points can be numbered so
that the segments `[x a, x b]` and `[x c, x d]` intersect whenever `a < c < b < d`. -/
theorem ConvexIndependent.exists_fin_segment_inter_segment_nonempty
    (hE : Module.finrank ℝ E = 2) {I : Finset E} (hI : ConvexIndependent ℝ ((↑) : I → E)) {n : ℕ}
    (hn : #I = n) : ∃ x : Fin n → E, Function.Injective x ∧ (∀ i, x i ∈ I) ∧
      ∀ a c b d, a < c → c < b → b < d →
        (segment ℝ (x a) (x b) ∩ segment ℝ (x c) (x d)).Nonempty := by
  classical
  rcases lt_or_ge n 2 with hn2 | hn2
  · refine ⟨fun i => (I.equivFinOfCardEq hn).symm i, Subtype.val_injective.comp (Equiv.injective _),
      fun i => Subtype.coe_prop _, fun a c b d h1 h2 _ => ?_⟩
    have := b.isLt
    omega
  obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.1 (hn2.trans_eq hn.symm)
  obtain ⟨f, g, h, hf⟩ := exists_coord hE hI hp hq hpq.symm
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hout := convexIndependent_set_iff_notMem_convexHull_sdiff.1 hI
  have hf0 {u : E} (hu : u ∈ I.erase p) : 0 < f (u - p) := by
    rw [map_sub, sub_pos]
    exact hf u (mem_of_mem_erase hu) (ne_of_mem_erase hu)
  let t (u : E) : ℝ := g (u - p) / f (u - p)
  have htlt {u v : E} (hu : u ∈ I.erase p) (hv : v ∈ I.erase p) (huv : t u < t v) :
      0 < area(f, g; p, u, v) := by
    have := (div_lt_div_iff₀ (hf0 hu) (hf0 hv)).1 huv
    linarith
  have hinj : Set.InjOn t (I.erase p) := injOn_slope h hout hp fun u hu => hf0 hu
  obtain ⟨x, hx, hxt⟩ := exists_fin_strictMono hinj (m := m) (by rw [card_erase_of_mem hp, hn]; rfl)
  have harea {i j k : Fin m} (hij : i < j) (hjk : j < k) : 0 < area(f, g; x i, x j, x k) := by
    by_contra! hle
    refine hout (x j) (mem_of_mem_erase (hx j)) (convexHull_mono ?_ (mem_convexHull_of_area h
      (htlt (hx i) (hx j) (hxt hij)) (htlt (hx j) (hx k) (hxt hjk)) hle))
    have hne {a b : Fin m} (hab : a ≠ b) : x a ≠ x b := fun e => hab (hxt.injective (congrArg t e))
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, Set.mem_sdiff, mem_coe,
      Set.mem_singleton_iff]
    exact ⟨⟨hp, (ne_of_mem_erase (hx j)).symm⟩, ⟨mem_of_mem_erase (hx i), hne hij.ne⟩,
      mem_of_mem_erase (hx k), hne hjk.ne'⟩
  let y : Fin (m + 1) → E := Fin.cons p x
  have hy (i j k : Fin (m + 1)) (hij : i < j) (hjk : j < k) : 0 < area(f, g; y i, y j, y k) := by
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hij)
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hjk)
    rw [Fin.succ_lt_succ_iff] at hjk
    cases i using Fin.cases with
    | zero => exact htlt (hx j) (hx k) (hxt hjk)
    | succ i => exact harea (Fin.succ_lt_succ_iff.1 hij) hjk
  refine ⟨y, Fin.cons_injective_iff.2 ⟨?_, fun i j e => hxt.injective (congrArg t e)⟩,
    fun i => ?_, fun a c b d h1 h2 h3 => segment_inter_segment_nonempty h (hy _ _ _ h1 h2)
      (hy _ _ _ h1 (h2.trans h3)) (hy _ _ _ (h1.trans h2) h3) (hy _ _ _ h2 h3)⟩
  · rintro ⟨i, hi⟩
    exact ne_of_mem_erase (hx i) hi
  · cases i using Fin.cases with
    | zero => exact hp
    | succ i => exact mem_of_mem_erase (hx i)

/-- **Alternating corners of a convex polygon:** among `2 m` points in convex position in the plane
there are `m` points whose convex hull meets all segments between `m` other ones. -/
theorem ConvexIndependent.exists_segment_inter_convexHull_nonempty
    (hE : Module.finrank ℝ E = 2) {I : Finset E} (hI : ConvexIndependent ℝ ((↑) : I → E)) {m : ℕ}
    (hm : 2 * m ≤ #I) : ∃ S ⊆ I, #S = m ∧ ∃ a : Fin m → E, (∀ i, a i ∈ I ∧ a i ∉ S) ∧
      ∀ i j, i ≠ j → (segment ℝ (a i) (a j) ∩ convexHull ℝ (S : Set E)).Nonempty := by
  classical
  obtain ⟨x, hx, hxI, h⟩ := hI.exists_fin_segment_inter_segment_nonempty hE rfl
  let y (i : Fin m) : E := x ⟨2 * i + 1, by omega⟩
  have hy : Function.Injective y := fun i j hij => by
    have := Fin.mk.inj_iff.1 (hx hij)
    omega
  refine ⟨univ.image y, image_subset_iff.2 fun i _ => hxI _, ?_, fun i => x ⟨2 * i, by omega⟩,
    fun i => ⟨hxI _, fun hi => ?_⟩, fun i j hij => ?_⟩
  · rw [card_image_of_injective _ hy, card_univ, Fintype.card_fin]
  · obtain ⟨j, -, hj⟩ := mem_image.1 hi
    have := Fin.mk.inj_iff.1 (hx hj)
    omega
  wlog hlt : i < j generalizing i j with H
  · rw [segment_symm]
    exact H j i hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  refine (h ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ⟨2 * j, by omega⟩ ⟨2 * j + 1, by omega⟩
    (Fin.mk_lt_mk.2 (by omega)) (Fin.mk_lt_mk.2 (by omega)) (Fin.mk_lt_mk.2 (by omega))).mono
      (Set.inter_subset_inter_right _ (segment_subset_convexHull ?_ ?_))
  · exact mem_coe.2 (mem_image_of_mem y (mem_univ i))
  · exact mem_coe.2 (mem_image_of_mem y (mem_univ j))

end Plane

end
