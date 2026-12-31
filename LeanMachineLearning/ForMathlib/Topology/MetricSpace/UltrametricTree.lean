/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.BundledFun
public import Mathlib.Topology.MetricSpace.Ultra.Basic

/-!
# Ultrametrics and nested families of sets

A family `𝒯` of sets is *nested* (laminar) if two sets of `𝒯` which have a common point are
comparable. The nodes of a rooted tree, each regarded as the set of the leaves below it, form such a
family. Let `δ` be a monotone function on `𝒯`, and let `d u v` be the value of `δ` at the smallest
set of `𝒯` which contains `u` and `v`. Then `d` is an ultrametric. Conversely, every ultrametric
arises in this way from the family of its closed balls, with the diameter as the function `δ`.

## Main results

* `Set.sInter_mem_of_nested`: in a finite nested family there is a smallest set which contains two
  given points.
* `PseudoMetric.exists_isUltra_of_nested`: the ultrametric of a nested family.
* `PseudoMetric.exists_isUltra_of_finite_nested`: the same for a finite family which contains the
  whole space and the points, and a strictly monotone function `δ`; then `d` is a metric.
* `IsUltrametricDist.sInter_closedBall_eq`, `IsUltrametricDist.diam_closedBall_dist`,
  `IsUltrametricDist.strictMonoOn_diam`: the converse, for any ultrametric space.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 6.13(a), (b).
-/

open Metric Set

public section

variable {U : Type*}

/-- **The smallest set with two given points** in a finite nested family. -/
theorem Set.sInter_mem_of_nested {𝒯 : Set (Set U)} (hfin : 𝒯.Finite)
    (hnest : ∀ A ∈ 𝒯, ∀ B ∈ 𝒯, (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A) (huniv : univ ∈ 𝒯) (u v : U) :
    ⋂₀ {C ∈ 𝒯 | u ∈ C ∧ v ∈ C} ∈ 𝒯 := by
  obtain ⟨A, hA, hmin⟩ := (hfin.subset (sep_subset 𝒯 fun C => u ∈ C ∧ v ∈ C)).exists_minimal
    ⟨univ, huniv, mem_univ u, mem_univ v⟩
  have h : ⋂₀ {C ∈ 𝒯 | u ∈ C ∧ v ∈ C} = A := by
    refine (sInter_subset_of_mem hA).antisymm (subset_sInter fun C hC => ?_)
    rcases hnest A hA.1 C hC.1 ⟨u, hA.2.1, hC.2.1⟩ with h | h
    · exact h
    · exact hmin hC h
  exact h ▸ hA.1

namespace PseudoMetric

/-- **The ultrametric of a nested family of sets** (van Handel, Problem 6.13(a)). Let `δ` be
monotone on the nested family `𝒯`, and suppose that for all points `u` and `v` there is a smallest
set in `𝒯` which contains them. The value of `δ` at this set is an ultrametric, if it vanishes for
`u = v`. -/
theorem exists_isUltra_of_nested {𝒯 : Set (Set U)} {δ : Set U → ℝ}
    (hnest : ∀ A ∈ 𝒯, ∀ B ∈ 𝒯, (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A)
    (hmem : ∀ u v, ⋂₀ {C ∈ 𝒯 | u ∈ C ∧ v ∈ C} ∈ 𝒯) (hδ : MonotoneOn δ 𝒯)
    (h0 : ∀ u, δ (⋂₀ {C ∈ 𝒯 | u ∈ C ∧ u ∈ C}) = 0) :
    ∃ d : PseudoMetric U ℝ, d.IsUltra ∧ ∀ u v, d u v = δ (⋂₀ {C ∈ 𝒯 | u ∈ C ∧ v ∈ C}) := by
  let m (u v : U) : Set U := ⋂₀ {C ∈ 𝒯 | u ∈ C ∧ v ∈ C}
  have hl (u v : U) : u ∈ m u v := mem_sInter.2 fun C hC => hC.2.1
  have hr (u v : U) : v ∈ m u v := mem_sInter.2 fun C hC => hC.2.2
  have hle {u v : U} {C : Set U} (hC : C ∈ 𝒯) (hu : u ∈ C) (hv : v ∈ C) : δ (m u v) ≤ δ C := by
    have h : m u v ⊆ C := sInter_subset_of_mem ⟨hC, hu, hv⟩
    exact hδ (hmem u v) hC h
  have hultra (x y z : U) : δ (m x z) ≤ max (δ (m x y)) (δ (m y z)) := by
    rcases hnest _ (hmem x y) _ (hmem y z) ⟨y, hr x y, hl y z⟩ with h | h
    · exact le_max_of_le_right (hle (hmem y z) (h (hl x y)) (hr y z))
    · exact le_max_of_le_left (hle (hmem x y) (hl x y) (h (hr y z)))
  have hnonneg (x y : U) : 0 ≤ δ (m x y) := (h0 x).symm.trans_le (hle (hmem x y) (hl x y) (hl x y))
  refine ⟨⟨fun u v => δ (m u v), h0, fun u v => ?_, fun x y z => (hultra x y z).trans
    (max_le_add_of_nonneg (hnonneg x y) (hnonneg y z))⟩, ⟨hultra⟩, fun _ _ => rfl⟩
  simp only [m, and_comm]

/-- **The ultrametric of a finite tree** (van Handel, Problem 6.13(a)). Let the finite nested family
`𝒯` contain the whole space and the sets with one point, and let `δ` be strictly monotone on `𝒯` and
vanish at the sets with one point. Then the value of `δ` at the smallest set of `𝒯` which contains
`u` and `v` is an ultrametric, and it vanishes only for `u = v`. -/
theorem exists_isUltra_of_finite_nested {𝒯 : Set (Set U)} {δ : Set U → ℝ} (hfin : 𝒯.Finite)
    (hnest : ∀ A ∈ 𝒯, ∀ B ∈ 𝒯, (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A) (huniv : univ ∈ 𝒯)
    (hsing : ∀ u, {u} ∈ 𝒯) (hδ : StrictMonoOn δ 𝒯) (h0 : ∀ u, δ {u} = 0) :
    ∃ d : PseudoMetric U ℝ, d.IsUltra ∧ (∀ u v, d u v = δ (⋂₀ {C ∈ 𝒯 | u ∈ C ∧ v ∈ C})) ∧
      ∀ u v, d u v = 0 → u = v := by
  have hmem := sInter_mem_of_nested hfin hnest huniv
  have hself (u : U) : ⋂₀ {C ∈ 𝒯 | u ∈ C ∧ u ∈ C} = {u} :=
    Subset.antisymm (sInter_subset_of_mem ⟨hsing u, mem_singleton u, mem_singleton u⟩)
      (singleton_subset_iff.2 (mem_sInter.2 fun C hC => hC.2.1))
  obtain ⟨d, hd, hdδ⟩ := exists_isUltra_of_nested hnest hmem hδ.monotoneOn
    fun u => by rw [hself, h0]
  refine ⟨d, hd, hdδ, fun u v huv => ?_⟩
  by_contra hne
  have hu : {u} ⊆ ⋂₀ {C ∈ 𝒯 | u ∈ C ∧ v ∈ C} :=
    singleton_subset_iff.2 (mem_sInter.2 fun C hC => hC.2.1)
  have hv : v ∈ ⋂₀ {C ∈ 𝒯 | u ∈ C ∧ v ∈ C} := mem_sInter.2 fun C hC => hC.2.2
  have h := hδ (hsing u) (hmem u v) (hu.ssubset_of_mem_notMem hv fun h => hne h.symm)
  rw [h0, ← hdδ, huv] at h
  exact h.false

end PseudoMetric

namespace IsUltrametricDist

variable [PseudoMetricSpace U] [IsUltrametricDist U]

/-- The closed balls of an ultrametric space are nested. -/
theorem closedBall_subset_or_subset {A B : Set U}
    (hA : A ∈ range fun p : U × U => closedBall p.1 (dist p.1 p.2))
    (hB : B ∈ range fun p : U × U => closedBall p.1 (dist p.1 p.2)) (h : (A ∩ B).Nonempty) :
    A ⊆ B ∨ B ⊆ A := by
  obtain ⟨⟨p, rfl⟩, ⟨q, rfl⟩⟩ := hA, hB
  rcases closedBall_subset_trichotomy (x := p.1) (y := q.1) (r := dist p.1 p.2)
    (s := dist q.1 q.2) with h' | h' | h'
  · exact .inl h'
  · exact .inr h'
  · exact absurd h (not_nonempty_iff_eq_empty.2 h'.inter_eq)

/-- **The smallest ball with two given points** of an ultrametric space is `B(u, d(u, v))`. -/
theorem sInter_closedBall_eq (u v : U) :
    ⋂₀ {C ∈ range fun p : U × U => closedBall p.1 (dist p.1 p.2) | u ∈ C ∧ v ∈ C} =
      closedBall u (dist u v) := by
  refine Subset.antisymm (sInter_subset_of_mem ⟨⟨(u, v), rfl⟩, mem_closedBall_self dist_nonneg,
    mem_closedBall'.2 le_rfl⟩) (subset_sInter ?_)
  rintro _ ⟨⟨p, rfl⟩, hu, hv⟩
  dsimp only at hu hv ⊢
  rw [closedBall_eq_of_mem hu]
  rw [closedBall_eq_of_mem hu] at hv
  exact closedBall_subset_closedBall (mem_closedBall'.1 hv)

/-- **The distance is a diameter** (van Handel, Problem 6.13(b)): in an ultrametric space `d(u, v)`
is the diameter of the smallest ball which contains `u` and `v`. -/
theorem diam_closedBall_dist (u v : U) : diam (closedBall u (dist u v)) = dist u v := by
  refine le_antisymm (diam_le_of_forall_dist_le dist_nonneg fun x hx y hy => ?_)
    (dist_le_diam_of_mem isBounded_closedBall (mem_closedBall_self dist_nonneg)
      (mem_closedBall'.2 le_rfl))
  exact (dist_triangle_max x u y).trans (max_le hx (mem_closedBall'.1 hy))

/-- The diameter is strictly monotone on the balls `B(u, d(u, v))` of an ultrametric space. -/
theorem strictMonoOn_diam :
    StrictMonoOn diam (range fun p : U × U => closedBall p.1 (dist p.1 p.2)) := by
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ h
  dsimp only at h ⊢
  rw [diam_closedBall_dist, diam_closedBall_dist]
  rw [closedBall_eq_of_mem (h.1 (mem_closedBall_self dist_nonneg))] at h
  by_contra! hle
  exact h.2 (closedBall_subset_closedBall hle)

end IsUltrametricDist

end
