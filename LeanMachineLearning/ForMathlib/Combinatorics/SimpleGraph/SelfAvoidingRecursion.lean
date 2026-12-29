/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.Branch
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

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
* `SimpleGraph.sum_selfAvoidingRecursion_eq_nsmul_iterate`: on a regular tree-like ball it is a
  scalar iteration;
* `SimpleGraph.selfAvoidingRecursion_two_mul_le_and_le`: a decreasing recursion of even depth
  sandwiches its exact solutions;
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
    refine congrArg g ?_
    have hk (k : V) (hk : k ∈ (G.neighborFinset i).erase j) :
        F^[n] (fun _ _ => m₀) k i = (fun x => g ((d - 1) • x))^[n] m₀ := by
      have hik : G.Adj i k := (mem_neighborFinset _ _ _).1 (mem_of_mem_erase hk)
      rw [← hrec n hik.symm]
      refine ih hik.symm fun v hv => hd v ?_
      refine (G.edist_triangle (v := k)).trans_lt ?_
      rw [edist_eq_one_iff_adj.2 hik, Nat.cast_add, Nat.cast_one, add_comm (n : ℕ∞)]
      exact (ENat.add_lt_add_iff_left ENat.one_ne_top).2 hv
    refine (sum_eq_card_nsmul hk).trans ?_
    rw [card_erase_of_mem ((mem_neighborFinset _ _ _).2 hij), card_neighborFinset_eq_degree,
      hd i (by rw [edist_self]; exact_mod_cast n.succ_pos)]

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

section Ball

/-- Inside the ball of radius `n + 1` around `v`, the recursions from the neighbours of `v` are
those of the induced graph. -/
theorem selfAvoidingRecursion_eq_induce (g : V → M → M)
    (c : M) (n : ℕ) {v : V} {S : Finset V} (hS : ∀ x, x ∈ S ↔ G.edist v x ≤ (n + 1 : ℕ))
    (hv : v ∈ (S : Set V)) {k : V} (hk : G.Adj v k) (hkS : k ∈ (S : Set V)) :
    G.selfAvoidingRecursion g c n {v} k =
      (G.induce (S : Set V)).selfAvoidingRecursion (fun w => g w) c n {⟨v, hv⟩} ⟨k, hkS⟩ := by
  classical
  have h1 : G.selfAvoidingRecursion g c n {v} k = G.selfAvoidingRecursion g c n ({v} ∪ Sᶜ) k := by
    refine G.selfAvoidingRecursion_eq_of_lt_edist g c n subset_union_left fun b hb hbv => ?_
    have hbS : b ∉ S := mem_compl.1 ((mem_union.1 hb).resolve_left hbv)
    rw [hS, not_le] at hbS
    have h2 : G.edist v b ≤ 1 + G.edist k b := by
      refine (G.edist_triangle (v := k)).trans_eq ?_
      rw [edist_eq_one_iff_adj.2 hk]
    have h3 := hbS.trans_le h2
    rw [Nat.cast_add, Nat.cast_one, add_comm (1 : ℕ∞)] at h3
    exact (ENat.add_lt_add_iff_right ENat.one_ne_top).1 h3
  rw [h1]
  refine G.selfAvoidingRecursion_eq_comap g c (Function.Embedding.subtype (· ∈ (S : Set V))) n
    (B := {⟨v, hv⟩}) (w := ⟨k, hkS⟩) (fun x => ?_) (by simpa [Subtype.ext_iff] using hk.ne')
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_compl, not_or, not_not]
  constructor
  · rintro ⟨hxv, hxS⟩
    exact ⟨⟨x, hxS⟩, fun e => hxv (congrArg Subtype.val e), rfl⟩
  · rintro ⟨⟨w, hw⟩, hne, rfl⟩
    exact ⟨fun e => hne (Subtype.ext e), hw⟩

/-- The sum over the neighbours of `v` of their recursions is the same in the graph and in the
ball. -/
theorem sum_selfAvoidingRecursion_eq_induce [DecidableRel G.Adj] {M : Type*} [AddCommMonoid M]
    (g : V → M → M) (c : M) (n : ℕ) {v : V} {S : Finset V}
    (hS : ∀ x, x ∈ S ↔ G.edist v x ≤ (n + 1 : ℕ)) (hv : v ∈ (S : Set V))
    (hN : ∀ k, G.Adj v k → k ∈ (S : Set V))
    [Fintype ((G.induce (S : Set V)).neighborSet ⟨v, hv⟩)] :
    ∑ k ∈ G.neighborFinset v, G.selfAvoidingRecursion g c n {v} k =
      ∑ k ∈ (G.induce (S : Set V)).neighborFinset ⟨v, hv⟩,
        (G.induce (S : Set V)).selfAvoidingRecursion (fun w => g w) c n {⟨v, hv⟩} k := by
  classical
  rw [← map_neighborFinset_induce_of_neighborSet_subset (G := G) (v := ⟨v, hv⟩) hN, sum_map]
  refine Finset.sum_congr (by ext; simp) fun k hk => ?_
  have hadj : G.Adj v k.val := (mem_neighborFinset (G.induce (S : Set V)) _ _).1 hk
  exact selfAvoidingRecursion_eq_induce (G := G) (k := k.val) g c n hS hv hadj k.property

/-- **On a regular tree-like ball the recursion is a scalar iteration**: if the ball of radius
`n + 1` around `v` is a tree whose vertices within distance `n` of `v` have degree `d`, and the node
function is the same `g` everywhere, then the recursions from the neighbours of `v` add up to
`d` times the `n`-th iterate of `x ↦ g ((d - 1) • x)` at the boundary value. -/
theorem sum_selfAvoidingRecursion_eq_nsmul_iterate [DecidableRel G.Adj] (g : M → M) (c : M)
    {d : ℕ} (n : ℕ) (v : V) (hT : (G.induce {w | G.edist v w ≤ (n + 1 : ℕ)}).IsTree)
    (hd : ∀ w, G.edist v w ≤ (n : ℕ) → G.degree w = d) :
    ∑ k ∈ G.neighborFinset v, G.selfAvoidingRecursion (fun _ => g) c n {v} k =
      d • (fun x => g ((d - 1) • x))^[n] c := by
  classical
  set S : Finset V := {w | G.edist v w ≤ (n + 1 : ℕ)} with hSdef
  have hS : ∀ x, x ∈ S ↔ G.edist v x ≤ (n + 1 : ℕ) := fun x => by simp [hSdef]
  have hT' : (G.induce (S : Set V)).IsTree := by
    rw [show (S : Set V) = {w | G.edist v w ≤ (n + 1 : ℕ)} from Set.ext hS]
    exact hT
  have hv : v ∈ (S : Set V) := (hS v).2 (by simp)
  have hterm (k : V) (hk : k ∈ G.neighborFinset v) :
      G.selfAvoidingRecursion (fun _ => g) c n {v} k = (fun x => g ((d - 1) • x))^[n] c := by
    have hadj : G.Adj v k := (mem_neighborFinset _ _ _).1 hk
    have hkS : k ∈ (S : Set V) := (hS k).2 <| by
      rw [edist_eq_one_iff_adj.2 hadj]
      exact_mod_cast Nat.le_add_left 1 n
    have hadj' : (G.induce (S : Set V)).Adj ⟨k, hkS⟩ ⟨v, hv⟩ := hadj.symm
    rw [G.selfAvoidingRecursion_eq_induce (fun _ => g) c n hS hv hadj hkS,
      hT'.isAcyclic.selfAvoidingRecursion_eq_iterate_of_degree c g (d := d) n hadj' fun w hw => ?_]
    -- a vertex close to `k` in the ball is close to `v`, so all its neighbours are in the ball
    have hw' : G.edist v w ≤ (n : ℕ) := by
      have h2 : G.edist k w ≤ (G.induce (S : Set V)).edist ⟨k, hkS⟩ w :=
        (Embedding.induce (G := G) (S : Set V)).toHom.edist_le ⟨k, hkS⟩ w
      refine (G.edist_triangle (v := k)).trans ?_
      rw [edist_eq_one_iff_adj.2 hadj, add_comm]
      exact Order.add_one_le_of_lt (h2.trans_lt hw)
    have hwN : G.neighborSet w ⊆ (S : Set V) := fun x hx => (hS x).2 <| by
      refine (G.edist_triangle (v := (w : V))).trans ?_
      rw [edist_eq_one_iff_adj.2 ((mem_neighborSet ..).1 hx), Nat.cast_add, Nat.cast_one]
      gcongr
    have hcard := congrArg Finset.card
      (map_neighborFinset_induce_of_neighborSet_subset (G := G) (v := w) hwN)
    rw [card_map, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hcard
    rw [← hd w hw']
    convert hcard
  rw [sum_congr rfl hterm, sum_const, card_neighborFinset_eq_degree, hd v (by simp)]

end Ball

section Antitone

variable [PartialOrder M] [IsOrderedAddMonoid M]

/-- **A decreasing recursion sandwiches its exact solutions.** Let `g` be decreasing and
nonnegative on the nonnegative values, and let `x A v ∈ [a, b]`, `a ≥ 0`, satisfy the recursion
exactly, `x A v = g (∑ k, x (insert v A) k)`. Then `x` lies between the recursions of even depth
started at `a` and at `b`. -/
theorem selfAvoidingRecursion_two_mul_le_and_le [DecidableEq V] [DecidableRel G.Adj]
    {g : M → M} (hg : AntitoneOn g (Set.Ici 0)) (hg0 : ∀ s, 0 ≤ s → 0 ≤ g s)
    {x : Finset V → V → M}
    (hx : ∀ A v, v ∉ A → x A v = g (∑ k with G.Adj v k ∧ k ∉ A, x (insert v A) k))
    {a b : M} (ha : 0 ≤ a) (hab : ∀ A v, v ∉ A → a ≤ x A v ∧ x A v ≤ b)
    (n : ℕ) {A : Finset V} {v : V} (hv : v ∉ A) :
    G.selfAvoidingRecursion (fun _ => g) a (2 * n) A v ≤ x A v ∧
      x A v ≤ G.selfAvoidingRecursion (fun _ => g) b (2 * n) A v := by
  -- one step reverses the order
  set Φ : (Finset V → V → M) → Finset V → V → M :=
    fun y A v => g (∑ k with G.Adj v k ∧ k ∉ A, y (insert v A) k) with hΦ
  have hmem {A : Finset V} {v k : V}
      (hk : k ∈ ({k | G.Adj v k ∧ k ∉ A} : Finset V)) : k ∉ insert v A := by
    simp only [mem_filter, mem_univ, true_and] at hk
    rw [mem_insert, not_or]
    exact ⟨hk.1.ne', hk.2⟩
  have hstep (y z : Finset V → V → M) (hy : ∀ A v, v ∉ A → 0 ≤ y A v)
      (hyz : ∀ A v, v ∉ A → y A v ≤ z A v) (A : Finset V) (v : V) :
      Φ z A v ≤ Φ y A v ∧ 0 ≤ Φ z A v := by
    have h1 := sum_nonneg fun k (hk : k ∈ ({k | G.Adj v k ∧ k ∉ A} : Finset V)) =>
      hy _ _ (hmem hk)
    have h2 := sum_le_sum fun k (hk : k ∈ ({k | G.Adj v k ∧ k ∉ A} : Finset V)) =>
      hyz _ _ (hmem hk)
    exact ⟨hg h1 (h1.trans h2) h2, hg0 _ (h1.trans h2)⟩
  have key : ∀ A v, v ∉ A → 0 ≤ G.selfAvoidingRecursion (fun _ => g) a (2 * n) A v ∧
      G.selfAvoidingRecursion (fun _ => g) a (2 * n) A v ≤ x A v ∧
      x A v ≤ G.selfAvoidingRecursion (fun _ => g) b (2 * n) A v := by
    induction n with
    | zero => exact fun A v hv => ⟨ha, hab A v hv⟩
    | succ n ih =>
      have hsucc (c : M) : G.selfAvoidingRecursion (fun _ => g) c (2 * (n + 1)) =
          Φ (Φ (G.selfAvoidingRecursion (fun _ => g) c (2 * n))) := by
        funext A v
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, selfAvoidingRecursion_succ]
        simp only [hΦ, selfAvoidingRecursion_succ]
      have hxΦ (A : Finset V) (v : V) (hv : v ∉ A) : x A v = Φ (Φ x) A v := by
        rw [hx A v hv]
        exact congrArg g (sum_congr rfl fun k hk => hx _ _ (hmem hk))
      have hx0 (A : Finset V) (v : V) (hv : v ∉ A) : 0 ≤ x A v := ha.trans (hab A v hv).1
      have hxb (A : Finset V) (v : V) (hv : v ∉ A) :
          0 ≤ G.selfAvoidingRecursion (fun _ => g) b (2 * n) A v :=
        (hx0 A v hv).trans (ih A v hv).2.2
      -- after one step the order is reversed, after two it is restored
      have hlo := hstep _ x (fun A v hv => (ih A v hv).1) fun A v hv => (ih A v hv).2.1
      have hhi := hstep x _ hx0 fun A v hv => (ih A v hv).2.2
      intro A v hv
      rw [hsucc, hsucc, hxΦ A v hv]
      have h1 := hstep (Φ x) (Φ (G.selfAvoidingRecursion (fun _ => g) a (2 * n)))
        (fun A v _ => (hstep x x hx0 (fun _ _ _ => le_rfl) A v).2) fun A v _ => (hlo A v).1
      have h2 := hstep (Φ (G.selfAvoidingRecursion (fun _ => g) b (2 * n))) (Φ x)
        (fun A v _ => (hhi A v).2) fun A v _ => (hhi A v).1
      exact ⟨(h1 A v).2, (h1 A v).1, (h2 A v).1⟩
  exact (key A v hv).2

end Antitone

end SimpleGraph
