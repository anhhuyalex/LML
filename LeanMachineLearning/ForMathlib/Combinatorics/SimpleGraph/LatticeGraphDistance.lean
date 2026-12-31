/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import TauCeti.Combinatorics.SimpleGraph.LatticeGraph

/-!
# The graph distance of the integer lattice

The graph distance of the nearest-neighbour graph on `ℤ ^ d` is the `ℓ¹` distance. Every walk is at
least as long as the `ℓ¹` distance of its ends. Conversely, a step towards the target in a
coordinate that is not yet correct lowers the `ℓ¹` distance by one.

## Main results

* `SimpleGraph.dist_latticeGraph`.
-/

public section

namespace SimpleGraph

/-- A point other than `y` has a neighbour whose `ℓ¹` distance to `y` is smaller by one. -/
private theorem exists_adj_latticeGraph_sum_abs_sub {d : ℕ} {x y : Fin d → ℤ} (h : x ≠ y) :
    ∃ z, (TauCeti.latticeGraph d).Adj x z ∧ ∑ i, |y i - z i| = ∑ i, |y i - x i| - 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have key (s : ℤ) (hs : |y i - (x i + s)| = |y i - x i| - 1) :
      ∑ j, |y j - (x + Pi.single i s : Fin d → ℤ) j| = ∑ j, |y j - x j| - 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j ↦ |y j - x j|) (Finset.mem_univ i)]
    have h1 : ∑ j ∈ Finset.univ.erase i, |y j - (x + Pi.single i s : Fin d → ℤ) j| =
        ∑ j ∈ Finset.univ.erase i, |y j - x j| :=
      Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
    rw [h1, Pi.add_apply, Pi.single_eq_same, hs]
    omega
  rcases lt_or_gt_of_ne hi with h | h
  · exact ⟨_, TauCeti.latticeGraph_adj_iff_exists.2 ⟨i, .inl rfl⟩, key 1 (by
      rw [abs_of_pos (sub_pos.2 h), abs_of_nonneg (by omega)]
      omega)⟩
  · refine ⟨_, TauCeti.latticeGraph_adj_iff_exists.2 ⟨i, .inr rfl⟩, ?_⟩
    rw [sub_eq_add_neg, ← Pi.single_neg]
    refine key (-1) ?_
    rw [abs_of_neg (sub_neg.2 h), abs_of_nonpos (by omega)]
    omega

/-- **The graph distance of `ℤ ^ d` is the `ℓ¹` distance.** -/
theorem dist_latticeGraph {d : ℕ} (x y : Fin d → ℤ) :
    ((TauCeti.latticeGraph d).dist x y : ℤ) = ∑ i, |y i - x i| := by
  refine le_antisymm ?_ ?_
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le
      (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (y i - x i))
    induction n generalizing x with
    | zero =>
      have h : x = y := by
        by_contra h
        obtain ⟨z, -, hz⟩ := exists_adj_latticeGraph_sum_abs_sub h
        have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (y i - z i)
        omega
      simp [h]
    | succ n ih =>
      have h : x ≠ y := by
        rintro rfl
        simp at hn
        omega
      obtain ⟨z, hxz, hz⟩ := exists_adj_latticeGraph_sum_abs_sub h
      have h1 := TauCeti.connected_latticeGraph.dist_triangle (u := x) (v := z) (w := y)
      rw [dist_eq_one_iff_adj.2 hxz] at h1
      have h2 := ih z (by omega)
      omega
  · obtain ⟨p, hp⟩ := (TauCeti.connected_latticeGraph (d := d)).exists_walk_length_eq_dist x y
    exact hp ▸ p.latticeGraph_sum_abs_sub_le_length

end SimpleGraph
