/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.Branch
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.MeasureTheory.Group.Arithmetic

/-!
# Recursions along the self-avoiding paths of a graph

`G.selfAvoidingRecursion g m₀ l A v` is the value at `v` of the recursion
`m v = g v (∑ k, m k)` run to depth `l` on the tree of self-avoiding paths of `G` which start at
`v` and avoid `A`, with the value `m₀` at depth `l`. It only looks at `l` steps around `v`, and it
is compatible with deleting vertices. On a tree it is belief propagation run for `l` sweeps.

## Main results

* `SimpleGraph.selfAvoidingRecursion_eq_comap`: deleting the excluded vertices does not change the
  value;
* `SimpleGraph.selfAvoidingRecursion_eq_of_lt_edist`: excluding vertices further than `l` from `v`
  does not change the value;
* `SimpleGraph.selfAvoidingRecursion_congr`: the value only depends on the node functions within
  distance `l`;
* `SimpleGraph.IsAcyclic.selfAvoidingRecursion_eq_iterate`: on a forest it is message passing;
* `SimpleGraph.IsAcyclic.selfAvoidingRecursion_eq_iterate_of_degree`: with one node function and
  `d`-regular neighbourhoods it is a scalar iteration;
* `SimpleGraph.measurable_selfAvoidingRecursion`: measurability in the node functions.
-/

@[expose] public section

open Finset Function

namespace SimpleGraph

variable {V W M : Type*} [Fintype V] [AddCommMonoid M] (G : SimpleGraph V) (g : V → M → M)
  (m₀ : M)

open Classical in
/-- The recursion `m v = g v (∑ k, m k)` on the self-avoiding paths from `v` which avoid `A`,
truncated at depth `l` with the value `m₀`. -/
noncomputable def selfAvoidingRecursion : ℕ → Finset V → V → M
  | 0, _, _ => m₀
  | l + 1, A, v =>
    g v (∑ k with G.Adj v k ∧ k ∉ A, selfAvoidingRecursion l (insert v A) k)

@[simp]
theorem selfAvoidingRecursion_zero (A : Finset V) (v : V) :
    G.selfAvoidingRecursion g m₀ 0 A v = m₀ :=
  rfl

theorem selfAvoidingRecursion_succ [DecidableEq V] [DecidableRel G.Adj] (l : ℕ) (A : Finset V)
    (v : V) :
    G.selfAvoidingRecursion g m₀ (l + 1) A v =
      g v (∑ k with G.Adj v k ∧ k ∉ A, G.selfAvoidingRecursion g m₀ l (insert v A) k) := by
  classical
  rw [selfAvoidingRecursion]
  congr 2
  · exact filter_congr_decidable _ _ _
  · funext k
    congr 1
    convert rfl

/-- **Deleting the excluded vertices**: if the vertices outside `A` are the images of the vertices
outside `B` under `σ : W ↪ V`, then the recursion on `G` avoiding `A` is the recursion on the
pulled back graph avoiding `B`. -/
theorem selfAvoidingRecursion_eq_comap [Fintype W] (σ : W ↪ V) (l : ℕ) {A : Finset V}
    {B : Finset W} (h : ∀ x, x ∉ A ↔ ∃ w, w ∉ B ∧ σ w = x) {w : W} (hw : w ∉ B) :
    G.selfAvoidingRecursion g m₀ l A (σ w) =
      (G.comap σ).selfAvoidingRecursion (fun w => g (σ w)) m₀ l B w := by
  classical
  induction l generalizing A B w with
  | zero => rfl
  | succ l ih =>
    rw [selfAvoidingRecursion_succ, selfAvoidingRecursion_succ]
    refine congrArg (g (σ w)) ?_
    have hset : ({k | G.Adj (σ w) k ∧ k ∉ A} : Finset V) =
        ({k | (G.comap σ).Adj w k ∧ k ∉ B} : Finset W).map σ := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_map, comap_adj]
      constructor
      · rintro ⟨hadj, hx⟩
        obtain ⟨k, hk, rfl⟩ := (h x).1 hx
        exact ⟨k, ⟨hadj, hk⟩, rfl⟩
      · rintro ⟨k, ⟨hadj, hk⟩, rfl⟩
        exact ⟨hadj, (h _).2 ⟨k, hk, rfl⟩⟩
    rw [hset, sum_map]
    refine sum_congr rfl fun k hk => ih (fun x => ?_) ?_
    · simp only [mem_insert, not_or, h]
      constructor
      · rintro ⟨hx, k', hk', rfl⟩
        exact ⟨k', ⟨fun e => hx (congrArg σ e), hk'⟩, rfl⟩
      · rintro ⟨k', ⟨hne, hk'⟩, rfl⟩
        exact ⟨fun e => hne (σ.injective e), k', hk', rfl⟩
    · simp only [mem_filter, mem_univ, true_and] at hk
      rw [mem_insert, not_or]
      exact ⟨fun e => hk.1.ne e.symm, hk.2⟩

/-- **The recursion only looks at distance `l`**: excluding more vertices does not change its
value if every walk from `v` to one of them which avoids `A` is longer than `l`. -/
theorem selfAvoidingRecursion_eq_of_forall_walk (l : ℕ) {A B : Finset V} (hAB : A ⊆ B) {v : V}
    (h : ∀ b ∈ B, b ∉ A → ∀ p : G.Walk v b, (∀ x ∈ p.support.tail, x ∉ A) → l < p.length) :
    G.selfAvoidingRecursion g m₀ l A v = G.selfAvoidingRecursion g m₀ l B v := by
  classical
  induction l generalizing A B v with
  | zero => rfl
  | succ l ih =>
    rw [selfAvoidingRecursion_succ, selfAvoidingRecursion_succ]
    refine congrArg (g v) ?_
    have hset : ({k | G.Adj v k ∧ k ∉ A} : Finset V) = ({k | G.Adj v k ∧ k ∉ B} : Finset V) := by
      refine filter_congr fun k _ => and_congr_right fun hadj => ⟨fun hk hkB => ?_,
        fun hk hkA => hk (hAB hkA)⟩
      have h1 := h k hkB hk (.cons hadj .nil) (by simpa using hk)
      simp at h1
    rw [hset]
    refine sum_congr rfl fun k hk => ih (insert_subset_insert _ hAB) fun b hb hbA p hp => ?_
    simp only [mem_filter, mem_univ, true_and] at hk
    rw [mem_insert, not_or] at hbA
    have hkA : k ∉ A := fun hkA => hk.2 (hAB hkA)
    have h1 := h b ((mem_insert.1 hb).resolve_left hbA.1) hbA.2 (.cons hk.1 p) fun x hx => by
      rw [Walk.support_cons, List.tail_cons, ← Walk.cons_tail_support, List.mem_cons] at hx
      exact hx.elim (fun e => e ▸ hkA) fun hx => fun hxA => hp x hx (mem_insert_of_mem hxA)
    rwa [Walk.length_cons, Nat.add_lt_add_iff_right] at h1

/-- Excluding vertices further than `l` from `v` does not change the value at `v`. -/
theorem selfAvoidingRecursion_eq_of_lt_edist (l : ℕ) {A B : Finset V} (hAB : A ⊆ B) {v : V}
    (h : ∀ b ∈ B, b ∉ A → (l : ℕ∞) < G.edist v b) :
    G.selfAvoidingRecursion g m₀ l A v = G.selfAvoidingRecursion g m₀ l B v :=
  G.selfAvoidingRecursion_eq_of_forall_walk g m₀ l hAB fun b hb hbA p _ => by
    exact_mod_cast (h b hb hbA).trans_le (edist_le p)

/-- The value at `v` depends only on the node functions at distance less than `l` from `v`. -/
theorem selfAvoidingRecursion_congr {g' : V → M → M} (l : ℕ) (A : Finset V) {v : V}
    (h : ∀ x, G.edist v x < l → g x = g' x) :
    G.selfAvoidingRecursion g m₀ l A v = G.selfAvoidingRecursion g' m₀ l A v := by
  classical
  induction l generalizing A v with
  | zero => rfl
  | succ l ih =>
    rw [selfAvoidingRecursion_succ, selfAvoidingRecursion_succ,
      h v (by rw [edist_self]; exact_mod_cast l.succ_pos)]
    refine congrArg (g' v) (sum_congr rfl fun k hk => ih _ fun x hx => h x ?_)
    simp only [mem_filter, mem_univ, true_and] at hk
    refine (G.edist_triangle (v := k)).trans_lt ?_
    rw [edist_eq_one_iff_adj.2 hk.1, Nat.cast_add, Nat.cast_one, add_comm (l : ℕ∞)]
    exact (ENat.add_lt_add_iff_left ENat.one_ne_top).2 hx

variable {G} in
/-- **On a forest the recursion is parallel message passing**: the value at `i`, avoiding its
neighbour `j`, is the message `i → j` after `n` sweeps from `m₀`. -/
theorem IsAcyclic.selfAvoidingRecursion_eq_iterate [DecidableEq V] [DecidableRel G.Adj]
    (hG : G.IsAcyclic) {F : (V → V → M) → V → V → M}
    (hF : ∀ u i j, F u i j = g i (∑ k ∈ (G.neighborFinset i).erase j, u k i)) (n : ℕ) {i j : V}
    (hij : G.Adj i j) :
    G.selfAvoidingRecursion g m₀ n {j} i = F^[n] (fun _ _ => m₀) i j := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    have hset : ({k | G.Adj i k ∧ k ∉ ({j} : Finset V)} : Finset V) =
        (G.neighborFinset i).erase j := by
      ext k
      simp [and_comm]
    rw [iterate_succ_apply', hF, selfAvoidingRecursion_succ, hset]
    refine congrArg (g i) (sum_congr rfl fun k hk => ?_)
    rw [mem_erase, mem_neighborFinset] at hk
    rw [← ih hk.2.symm]
    refine (G.selfAvoidingRecursion_eq_of_forall_walk g m₀ n (by simp) fun b hb hbi p hp => ?_).symm
    obtain rfl : b = j := by simpa [mem_singleton.not.1 hbi] using hb
    -- a walk from `k` to `j` avoiding `i` would close a cycle
    refine absurd (hG.eq_of_mem_branch hk.2.symm hij.symm (mem_branch_of_walk p fun hi => ?_)
      self_mem_branch) hk.1
    rw [← p.cons_tail_support, List.mem_cons] at hi
    exact hi.elim hk.2.ne fun hi => hp i hi (mem_singleton_self i)

variable {G} in
/-- **On a forest with `d`-regular neighbourhoods the recursion is a scalar iteration**: if the
node function is the same `g` everywhere and every vertex within distance `< n` of `i` has degree
`d`, then the value at `i`, avoiding its neighbour `j`, is the `n`-th iterate of
`x ↦ g ((d - 1) • x)` at `m₀`. -/
theorem IsAcyclic.selfAvoidingRecursion_eq_iterate_of_degree [DecidableRel G.Adj]
    (hG : G.IsAcyclic) (g : M → M) {d : ℕ} (n : ℕ) {i j : V} (hij : G.Adj i j)
    (hd : ∀ v, G.edist i v < n → G.degree v = d) :
    G.selfAvoidingRecursion (fun _ => g) m₀ n {j} i = (fun x => g ((d - 1) • x))^[n] m₀ := by
  classical
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    set F : (V → V → M) → V → V → M :=
      fun u i j => g (∑ k ∈ (G.neighborFinset i).erase j, u k i) with hF
    have hrec (n : ℕ) {i j : V} (hij : G.Adj i j) :
        G.selfAvoidingRecursion (fun _ => g) m₀ n {j} i = F^[n] (fun _ _ => m₀) i j :=
      hG.selfAvoidingRecursion_eq_iterate (fun _ => g) m₀ (fun _ _ _ => rfl) n hij
    rw [hrec _ hij, iterate_succ_apply', iterate_succ_apply']
    change g _ = g _
    have hk (k : V) (hk : k ∈ (G.neighborFinset i).erase j) :
        F^[n] (fun _ _ => m₀) k i = (fun x => g ((d - 1) • x))^[n] m₀ := by
      have hik : G.Adj i k := (mem_neighborFinset _ _ _).1 (mem_of_mem_erase hk)
      rw [← hrec n hik.symm]
      refine ih hik.symm fun v hv => hd v ?_
      refine (G.edist_triangle (v := k)).trans_lt ?_
      rw [edist_eq_one_iff_adj.2 hik, Nat.cast_add, Nat.cast_one, add_comm (n : ℕ∞)]
      exact (ENat.add_lt_add_iff_left ENat.one_ne_top).2 hv
    rw [sum_congr rfl hk, sum_const, card_erase_of_mem ((mem_neighborFinset _ _ _).2 hij),
      card_neighborFinset_eq_degree, hd i (by rw [edist_self]; exact_mod_cast n.succ_pos)]

/-- The recursion depends measurably on the node functions. -/
theorem measurable_selfAvoidingRecursion {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    [MeasurableAdd₂ M] {g : Ω → V → M → M} (hg : ∀ v, Measurable fun p : Ω × M => g p.1 v p.2)
    (l : ℕ) (A : Finset V) (v : V) :
    Measurable fun ω => G.selfAvoidingRecursion (g ω) m₀ l A v := by
  classical
  induction l generalizing A v with
  | zero => exact measurable_const
  | succ l ih =>
    simp only [selfAvoidingRecursion_succ]
    exact (hg v).comp (measurable_id.prodMk (Finset.measurable_sum _ fun k _ => ih _ k))

end SimpleGraph
