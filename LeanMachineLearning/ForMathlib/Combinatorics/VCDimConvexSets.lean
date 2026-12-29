/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Independent
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import TauCeti.Combinatorics.SetFamily.VCDimSet
import Mathlib.Analysis.Convex.Topology

/-!
# Shattering by convex sets

A finite set which is shattered by a class of convex sets is convexly independent: none of its
points is in the convex hull of the others. Conversely, the convex hulls of the subsets of a
convexly independent set shatter it. In dimension at least two there are convexly independent sets
of every finite size, for example on a parabola, so the compact convex sets have infinite VC
dimension.

## Main results

* `ConvexIndependent.of_forall_exists_convex`: a set shattered by convex sets is convexly
  independent.
* `convexIndependent_smul_add_sq_smul`: the points of a parabola are convexly independent.
* `Set.vcDimSet_setOf_isCompact_convex_eq_top`: the compact convex sets have infinite VC dimension.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.5(a), (f).
-/

public section

open Finset

section

variable {K E : Type*} [Field K] [LinearOrder K] [AddCommGroup E] [Module K E]

/-- **A set which is shattered by convex sets is convexly independent** (van Handel,
Problem 7.5(a)): each of its points is outside the convex hull of the others. -/
theorem ConvexIndependent.of_forall_exists_convex {C : Set (Set E)} (hC : ∀ A ∈ C, Convex K A)
    {I : Finset E} (hI : ∀ u ⊆ I, ∃ A ∈ C, ∀ x ∈ I, x ∈ A ↔ x ∈ u) :
    ConvexIndependent K ((↑) : I → E) := by
  classical
  refine convexIndependent_set_iff_notMem_convexHull_sdiff.2 fun x hx hxI ↦ ?_
  obtain ⟨A, hA, h⟩ := hI (I.erase x) (erase_subset x I)
  have hsub : (I : Set E) \ {x} ⊆ A := fun y hy ↦
    (h y hy.1).2 (mem_erase.2 ⟨hy.2, hy.1⟩)
  exact notMem_erase x I ((h x hx).1 (convexHull_min hsub (hC A hA) hxI))

/-- The convex hulls of the subsets of a convexly independent finite set shatter this set. -/
theorem ConvexIndependent.mem_convexHull_iff_mem_of_subset {I u : Finset E}
    (hI : ConvexIndependent K ((↑) : I → E)) (hu : u ⊆ I) {x : E} (hx : x ∈ I) :
    x ∈ convexHull K (u : Set E) ↔ x ∈ u :=
  ⟨fun h ↦ convexIndependent_set_iff_inter_convexHull_subset.1 hI u (coe_subset.2 hu) ⟨hx, h⟩,
    fun h ↦ subset_convexHull K _ h⟩

/-- A linear map with prescribed values on a linearly independent family exists. -/
theorem LinearIndependent.exists_linearMap_forall_apply_eq {ι k V W : Type*} [DivisionRing k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] {v : ι → V}
    (hv : LinearIndependent k v) (w : ι → W) : ∃ f : V →ₗ[k] W, ∀ i, f (v i) = w i := by
  obtain ⟨f, hf⟩ := LinearMap.exists_extend ((Finsupp.linearCombination k w).comp hv.repr)
  refine ⟨f, fun i ↦ ?_⟩
  have h := LinearMap.congr_fun hf ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
  rw [LinearMap.comp_apply, Submodule.subtype_apply] at h
  rw [h, LinearMap.comp_apply, hv.repr_eq_single i _ rfl]
  simp

/-- **The points of a parabola are convexly independent.** For linearly independent `a` and `b`, a
linear functional with the values `- 2 s` at `a` and `1` at `b` attains its minimum on the parabola
`t ↦ t a + t ^ 2 b` only at `t = s`. -/
theorem convexIndependent_smul_add_sq_smul [IsStrictOrderedRing K] {a b : E}
    (h : LinearIndependent K ![a, b]) :
    ConvexIndependent K fun t : K ↦ t • a + t ^ 2 • b := by
  intro T s hs
  by_contra hsT
  obtain ⟨φ, hφ⟩ : ∃ φ : E →ₗ[K] K, ∀ i, φ (![a, b] i) = ![-2 * s, 1] i :=
    h.exists_linearMap_forall_apply_eq _
  have ha : φ a = -2 * s := hφ 0
  have hb : φ b = 1 := hφ 1
  have hsub : (fun t : K ↦ t • a + t ^ 2 • b) '' T ⊆ {y | -s ^ 2 < φ y} := by
    rintro _ ⟨t, ht, rfl⟩
    have hts : 0 < (t - s) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 fun h ↦ hsT (h ▸ ht))
    simp only [Set.mem_ofPred_eq, map_add, map_smul, ha, hb, smul_eq_mul]
    linarith
  have h1 := convexHull_min hsub (convex_halfSpace_gt φ.isLinear _) hs
  simp only [Set.mem_ofPred_eq, map_add, map_smul, ha, hb, smul_eq_mul] at h1
  linarith

end

/-- **The compact convex sets have infinite VC dimension** (van Handel, Problem 7.5(f), for the
plane) in every real topological vector space of dimension at least two. -/
theorem Set.vcDimSet_setOf_isCompact_convex_eq_top {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (hE : 1 < Module.rank ℝ E) : {s : Set E | IsCompact s ∧ Convex ℝ s}.vcDimSet = ⊤ := by
  obtain ⟨v, hv⟩ : ∃ v : Fin 2 → E, LinearIndependent ℝ v := by
    refine Module.le_rank_iff.1 ?_
    exact_mod_cast Order.succ_le_of_lt hE
  have hp := convexIndependent_smul_add_sq_smul (K := ℝ) (a := v 0) (b := v 1)
    (by convert hv; ext i; fin_cases i <;> rfl)
  refine ENat.eq_top_iff_forall_ge.2 fun n ↦ ?_
  let e : ℝ ↪ E := ⟨_, hp.injective⟩
  let I : Finset E := (Finset.range n).map (Nat.castEmbedding.trans e)
  have hI : ConvexIndependent ℝ ((↑) : I → E) :=
    hp.range.mono (by simp only [I, coe_map]; rintro _ ⟨k, -, rfl⟩; exact ⟨k, rfl⟩)
  have hcard : I.card = n := by simp [I]
  refine hcard ▸ card_le_vcDimSet fun u hu ↦ ⟨convexHull ℝ u,
    ⟨u.finite_toSet.isCompact_convexHull ℝ, convex_convexHull ℝ _⟩, fun x hx ↦
      hI.mem_convexHull_iff_mem_of_subset hu hx⟩
