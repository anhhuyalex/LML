/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.List
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import TauCeti.Topology.MetricSpace.TourLength
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# The shortest tour through finitely many points

For points `x i` of a pseudometric space, `minTourLength x` is the length of the shortest closed
tour which visits every point: the value of the travelling salesman problem.

The main estimate compares the shortest tours of two families `x` and `y` which agree on a set `A`
of indices. Follow the tour of `y` through the points of `A`. A point `x i` with `i ∉ A` is visited
by a detour from another point `x (π i)`, which costs at most twice their distance. The map `π` is
arbitrary, as long as every index is led to `A` by iteration of `π`. For the successor in a tour of
`x` this is the estimate that is used with Talagrand's concentration inequality. If `A` is one
point, then `π` is a rooted tree, and the shortest tour is at most twice as long as the tree.

## Main definitions

* `minTourLength x`: the length of the shortest closed tour through the points `x i`.

## Main results

* `List.tourLength_ofFn`: the length of a tour as a sum over `Fin n`.
* `minTourLength_le`, `exists_tourLength_eq_minTourLength`: the infimum is attained.
* `minTourLength_le_add_two_mul_sum`: the comparison of two families.
* `List.Nodup.sum_formPerm_eq_sum_zipWith`, `List.Nodup.exists_iterate_formPerm_eq`: the successor
  in a tour.
* `sum_le_minTourLength`: the lower bound by the distances to the nearest points.
* `measurable_minTourLength`: measurability.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 4.8.
-/

open Finset

public section

namespace List

variable {V : Type*}

/-- The length of the closed tour `f 0, f 1, …, f (n - 1)`. -/
theorem tourLength_ofFn [Dist V] {n : ℕ} (f : Fin n → V) :
    (ofFn f).tourLength = ∑ i, dist (f i) (f (finRotate n i)) := by
  rw [tourLength_def, ← List.sum_ofFn]
  congr 1
  refine ext_getElem (by simp) fun i h₁ h₂ => ?_
  have hi : i < n := by simpa using h₂
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [getElem_zipWith, List.getElem_ofFn, getElem_rotate, length_ofFn]
  congr 2
  exact Fin.ext (by simp [Fin.val_add])

/-- **A detour.** To visit `b` directly after `a` makes a tour longer by at most `2 * dist a b`. -/
theorem tourLength_append_cons_cons_le [PseudoMetricSpace V] (l₁ l₂ : List V) (a b : V) :
    (l₁ ++ a :: b :: l₂).tourLength ≤ (l₁ ++ a :: l₂).tourLength + 2 * dist a b := by
  rw [(isRotated_append (l := l₁) (l' := a :: b :: l₂)).tourLength_eq,
    (isRotated_append (l := l₁) (l' := a :: l₂)).tourLength_eq]
  simp only [cons_append, tourLength_cons, zipWith_cons_cons, sum_cons]
  cases l₂ ++ l₁ with
  | nil => simp [dist_comm b a, two_mul]
  | cons c r =>
    simp only [cons_append, zipWith_cons_cons, sum_cons]
    linarith only [dist_triangle_left b c a]

variable {ι : Type*} [DecidableEq ι] {l : List ι}

/-- In a tour without repetitions, every point is reached from every other point by passing to the
successor. -/
theorem Nodup.exists_iterate_formPerm_eq (hl : l.Nodup) {i j : ι} (hi : i ∈ l) (hj : j ∈ l) :
    ∃ k : ℕ, l.formPerm^[k] i = j := by
  obtain ⟨a, ha, rfl⟩ := getElem_of_mem hi
  obtain ⟨b, hb, rfl⟩ := getElem_of_mem hj
  refine ⟨b + (l.length - a), ?_⟩
  rw [Equiv.Perm.iterate_eq_pow, formPerm_pow_apply_getElem _ hl]
  congr 1
  rw [show a + (b + (l.length - a)) = b + l.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

/-- A sum over the steps of a tour through all indices, without repetitions. -/
theorem Nodup.sum_formPerm_eq_sum_zipWith [Fintype ι] {M : Type*} [AddCommMonoid M]
    (hl : l.Nodup) (hmem : ∀ i, i ∈ l) (g : ι → ι → M) :
    ∑ i, g i (l.formPerm i) = (zipWith g l (l.rotate 1)).sum := by
  rw [← (eq_univ_iff_forall.2 fun i => mem_toFinset.2 (hmem i) : l.toFinset = univ),
    sum_toFinset _ hl]
  congr 1
  refine ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [getElem_map, getElem_zipWith, getElem_rotate]
  rw [formPerm_apply_getElem _ hl]

end List

variable {ι V : Type*} [Fintype ι]

/-- The length of the shortest closed tour through the points `x i`: the minimum over all orders in
which the points can be visited. -/
noncomputable def minTourLength [Dist V] (x : ι → V) : ℝ :=
  ⨅ σ : Fin (Fintype.card ι) ≃ ι, (List.ofFn (x ∘ σ)).tourLength

/-- The definition of `minTourLength`, with the length of a tour as a sum. -/
theorem minTourLength_def [Dist V] (x : ι → V) :
    minTourLength x =
      ⨅ σ : Fin (Fintype.card ι) ≃ ι, ∑ i, dist (x (σ i)) (x (σ (finRotate _ i))) := by
  simp only [minTourLength, List.tourLength_ofFn, Function.comp_apply]

local instance : Nonempty (Fin (Fintype.card ι) ≃ ι) :=
  ⟨(Fintype.equivFin ι).symm⟩

/-- Some order of the points gives the shortest tour. -/
theorem exists_tourLength_eq_minTourLength [Dist V] (x : ι → V) :
    ∃ l : List ι, l.Nodup ∧ (∀ i, i ∈ l) ∧ (l.map x).tourLength = minTourLength x := by
  obtain ⟨σ, hσ⟩ := exists_eq_ciInf_of_finite
    (f := fun σ : Fin (Fintype.card ι) ≃ ι => (List.ofFn (x ∘ σ)).tourLength)
  refine ⟨List.ofFn σ, List.nodup_ofFn.2 σ.injective, fun i => ?_, ?_⟩
  · exact List.mem_ofFn.2 (σ.surjective i)
  · rw [List.map_ofFn]
    exact hσ

/-- Every tour through all the points is at least as long as the shortest one. -/
theorem minTourLength_le [Dist V] (x : ι → V) {l : List ι} (hl : l.Nodup) (hmem : ∀ i, i ∈ l) :
    minTourLength x ≤ (l.map x).tourLength := by
  classical
  have hcard : Fintype.card ι = l.length := by
    rw [← List.toFinset_card_of_nodup hl, ← card_univ,
      eq_univ_iff_forall.2 fun i => List.mem_toFinset.2 (hmem i)]
  let σ := (finCongr hcard).trans (hl.getEquivOfForallMemList l hmem)
  refine (ciInf_le (Set.finite_range _).bddBelow σ).trans_eq (congrArg List.tourLength ?_)
  refine List.ext_getElem (by simp [hcard]) fun i h₁ h₂ => ?_
  simp [σ]

section PseudoMetricSpace

variable [PseudoMetricSpace V] {x y : ι → V}

/-- The shortest tour has a nonnegative length. -/
theorem minTourLength_nonneg (x : ι → V) : 0 ≤ minTourLength x := by
  obtain ⟨l, -, -, h⟩ := exists_tourLength_eq_minTourLength x
  exact h ▸ List.tourLength_nonneg _

/-- A tour through some of the points can be extended to all points by detours. The point `x i` is
visited from the point `x (π i)`. -/
private theorem minTourLength_le_tourLength_add [DecidableEq ι] {π : ι → ι} (n : ℕ) :
    ∀ l : List ι, l.Nodup → #(univ \ l.toFinset) = n → (∀ i, ∃ k : ℕ, π^[k] i ∈ l) →
      minTourLength x ≤
        (l.map x).tourLength + 2 * ∑ i ∈ univ \ l.toFinset, dist (x i) (x (π i)) := by
  induction n with
  | zero =>
    intro l hl hn _
    rw [card_eq_zero] at hn
    rw [hn, sum_empty, mul_zero, add_zero]
    exact minTourLength_le x hl fun i => List.mem_toFinset.1 (sdiff_eq_empty_iff_subset.1 hn
      (mem_univ i))
  | succ n ih =>
    intro l hl hn hπ
    -- Some index `b` outside of `l` has its predecessor `π b` in `l`.
    obtain ⟨i, hi⟩ := card_pos.1 (n.succ_pos.trans_eq hn.symm)
    have hi' : π^[0] i ∉ l := fun h => (mem_sdiff.1 hi).2 (List.mem_toFinset.2 h)
    have hk := Nat.find_spec (hπ i)
    obtain ⟨k, hk'⟩ := Nat.exists_eq_succ_of_ne_zero fun h => hi' (h ▸ hk)
    set b := π^[k] i
    have hb : b ∉ l := Nat.find_min (hπ i) (hk' ▸ k.lt_succ_self)
    have ha : π b ∈ l := by
      rw [hk', Function.iterate_succ_apply'] at hk
      exact hk
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
    have hperm : (l₁ ++ π b :: b :: l₂).Perm (b :: (l₁ ++ π b :: l₂)) :=
      ((List.Perm.swap _ _ _).append_left l₁).trans List.perm_middle
    have hset : univ \ (l₁ ++ π b :: l₂).toFinset =
        insert b (univ \ (l₁ ++ π b :: b :: l₂).toFinset) := by
      ext j
      by_cases hj : j = b <;> simp_all
    have hbn : b ∉ univ \ (l₁ ++ π b :: b :: l₂).toFinset := by simp
    rw [hset, card_insert_of_notMem hbn, add_left_inj] at hn
    refine (ih _ (hperm.nodup_iff.2 (List.nodup_cons.2 ⟨hb, hl⟩)) hn fun j => ?_).trans ?_
    · obtain ⟨m, hm⟩ := hπ j
      exact ⟨m, hperm.mem_iff.2 (List.mem_cons_of_mem _ hm)⟩
    · have h := List.tourLength_append_cons_cons_le (l₁.map x) (l₂.map x) (x (π b)) (x b)
      rw [hset, sum_insert hbn, dist_comm (x b)]
      simp only [List.map_append, List.map_cons]
      linarith only [h]

/-- **Comparison of shortest tours.** Let the families `x` and `y` agree on `A`, and let `π` be a
map of the indices whose iterates lead every index to `A`. Then the shortest tour of `x` is longer
than the one of `y` by at most `2 ∑ i ∉ A, dist (x i) (x (π i))`. -/
theorem minTourLength_le_add_two_mul_sum [DecidableEq ι] {A : Finset ι} (hA : ∀ i ∈ A, x i = y i)
    {π : ι → ι} (hπ : ∀ i, ∃ k : ℕ, π^[k] i ∈ A) :
    minTourLength x ≤ minTourLength y + 2 * ∑ i ∈ univ \ A, dist (x i) (x (π i)) := by
  obtain ⟨l, hl, hmem, h⟩ := exists_tourLength_eq_minTourLength y
  have hfin : (l.filter (· ∈ A)).toFinset = A := by
    ext i
    simp [hmem]
  have hmap : (l.filter (· ∈ A)).map x = (l.filter (· ∈ A)).map y :=
    List.map_congr_left fun i hi => hA i (by simpa using (List.mem_filter.1 hi).2)
  refine (minTourLength_le_tourLength_add (x := x) (π := π) _ (l.filter (· ∈ A)) (hl.filter _) rfl
    fun i => (hπ i).imp fun k hk => List.mem_filter.2 ⟨hmem _, by simpa using hk⟩).trans ?_
  rw [hfin, hmap, ← h]
  gcongr
  exact List.tourLength_le_of_sublist (List.filter_sublist.map y)

/-- **The change of the shortest tour**, with weights which depend on `x` only. Every index has to
lead to every other index by iteration of `π`, as for the successor in a tour. -/
theorem minTourLength_sub_le_sum_indicator {π : ι → ι} (hπ : ∀ i j, ∃ k : ℕ, π^[k] i = j)
    (x y : ι → V) :
    minTourLength x - minTourLength y ≤
      ∑ i, {i | x i ≠ y i}.indicator (fun i => 2 * dist (x i) (x (π i))) i := by
  classical
  have hsum : ∑ i, {i | x i ≠ y i}.indicator (fun i => 2 * dist (x i) (x (π i))) i =
      2 * ∑ i ∈ univ \ ({i | x i = y i} : Finset ι), dist (x i) (x (π i)) := by
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, ← sum_filter, ← mul_sum, filter_not]
  rw [hsum, sub_le_iff_le_add']
  by_cases h : ∃ j, x j = y j
  · obtain ⟨j, hj⟩ := h
    exact minTourLength_le_add_two_mul_sum (fun i hi => (mem_filter.1 hi).2)
      fun i => (hπ i j).imp fun k hk => by simp [hk, hj]
  · -- If no point is the same, then start with a tour which visits only one point.
    push Not at h
    rcases isEmpty_or_nonempty ι with _ | ⟨⟨j⟩⟩
    · simp [minTourLength_def]
    have h1 := minTourLength_le_tourLength_add (x := x) (π := π) _ [j] (List.nodup_singleton j) rfl
      fun i => (hπ i j).imp fun k hk => by simp [hk]
    refine h1.trans ?_
    simp only [List.map_cons, List.map_nil, List.tourLength_singleton]
    refine add_le_add (minTourLength_nonneg y) (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    exact sum_le_sum_of_subset_of_nonneg (fun i _ => by simp [h i]) fun _ _ _ => dist_nonneg

/-- If only the point `i` is changed, then the shortest tour becomes longer by at most twice the
distance of the new point to any other point. -/
theorem minTourLength_le_add_two_mul_dist {i j : ι} (hij : j ≠ i) (h : ∀ k ≠ i, x k = y k) :
    minTourLength x ≤ minTourLength y + 2 * dist (x i) (x j) := by
  classical
  have := minTourLength_le_add_two_mul_sum (A := univ.erase i) (π := fun _ => j)
    (fun k hk => h k (ne_of_mem_erase hk)) fun _ => ⟨1, by simpa using hij⟩
  simpa [sdiff_erase (mem_univ i)] using this

/-- **The lower bound by the distances to the nearest points.** -/
theorem sum_le_minTourLength [Nontrivial ι] {f : ι → ℝ}
    (hf : ∀ i, ∀ j ≠ i, f i ≤ dist (x i) (x j)) : ∑ i, f i ≤ minTourLength x := by
  classical
  obtain ⟨l, hl, hmem, h⟩ := exists_tourLength_eq_minTourLength x
  have hsum := hl.sum_formPerm_eq_sum_zipWith hmem fun i j => dist (x i) (x j)
  rw [← h, List.tourLength_def, ← List.map_rotate]
  rw [List.zipWith_map, ← hsum]
  refine sum_le_sum fun i _ => hf i _ fun hi => ?_
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨k, hk⟩ := hl.exists_iterate_formPerm_eq (hmem i) (hmem j)
  exact hj (hk ▸ Function.iterate_fixed hi k)

/-- The length of the shortest tour is a measurable function of the points. -/
theorem measurable_minTourLength [MeasurableSpace V] [OpensMeasurableSpace V]
    [SecondCountableTopology V] : Measurable (minTourLength : (ι → V) → ℝ) := by
  rw [show (minTourLength : (ι → V) → ℝ) = _ from funext minTourLength_def]
  exact Measurable.iInf fun σ => Finset.measurable_sum _ fun i _ =>
    (measurable_pi_apply _).dist (measurable_pi_apply _)

end PseudoMetricSpace
