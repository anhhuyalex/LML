/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Percolation.Basic
import LeanMachineLearning.ForMathlib.Analysis.LatticeSum
import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.Trifurcation

/-!
# There are no three infinite clusters (Burton and Keane)

A bond percolation on `ℤ^d` whose law is invariant under translations and insertion tolerant
(opening finitely many bonds maps null events to null events) has almost surely at most two
infinite clusters. No ergodicity is needed for this step.

## Main results

* `TauCeti.measure_three_infinite_clusters_eq_zero`.

## References

* R. M. Burton, M. Keane, *Density and uniqueness in percolation*, Comm. Math. Phys. 121 (1989),
  501-505.
-/

public section

open MeasureTheory Finset SimpleGraph Filter

namespace TauCeti

variable {d : ℕ}

/-- The sites of `ℤ^d`. -/
local notation "ℤᵈ" => (Fin d → ℤ)

/-- The cube of radius `r` around `c`. -/
local notation "Q[" r ", " c "]" =>
  (Fintype.piFinset fun i : Fin d ↦
    Finset.Icc ((c : Fin d → ℤ) i - ((r : ℕ) : ℤ)) ((c : Fin d → ℤ) i + ((r : ℕ) : ℤ)))

/-- The graph `G` without the bonds that touch `B`. -/
local notation G " ∖ " B:max =>
  (SimpleGraph.fromRel fun x y ↦ SimpleGraph.Adj G x y ∧ x ∉ B ∧ y ∉ B)

/-- Opening the lattice bonds of the cube of radius `r` around the origin. -/
local notation "O[" r "]" =>
  (latticeGraph d ⊓ SimpleGraph.fromRel fun x y : Fin d → ℤ ↦
    x ∈ Q[r, (0 : Fin d → ℤ)] ∧ y ∈ Q[r, (0 : Fin d → ℤ)])

/-- The configurations in which the cube of radius `r` around `c` is a trifurcation block: all its
lattice bonds are open and three of its neighbours lie in distinct infinite clusters of the graph
without it. -/
private def trifurcationCube (r : ℕ) (c : Fin d → ℤ) : Set (SimpleGraph (Fin d → ℤ)) :=
  {G | (∀ u ∈ Q[r, c], ∀ v ∈ Q[r, c], (latticeGraph d).Adj u v → G.Adj u v) ∧
    ∃ w : Fin 3 → (Fin d → ℤ),
      (∀ i, w i ∉ Q[r, c] ∧ ∃ u ∈ Q[r, c], G.Adj u (w i)) ∧
      (∀ i, {y | (G ∖ Q[r, c]).Reachable (w i) y}.Infinite) ∧
      Pairwise fun i j ↦ ¬(G ∖ Q[r, c]).Reachable (w i) (w j)}

private lemma delete_adj {V : Type*} (G : SimpleGraph V) (B : Finset V) (x y : V) :
    (G ∖ B).Adj x y ↔ G.Adj x y ∧ x ∉ B ∧ y ∉ B := by
  refine ⟨fun ⟨_, h⟩ ↦ h.elim id fun ⟨h, hy, hx⟩ ↦ ⟨h.symm, hx, hy⟩,
    fun h ↦ ⟨h.1.ne, .inl h⟩⟩

/-- Membership of the cube. -/
private lemma mem_cube {r : ℕ} {c x : ℤᵈ} : x ∈ Q[r, c] ↔ ∀ i, |x i - c i| ≤ r := by
  simp only [Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
  exact forall_congr' fun i ↦ by omega

/-- Reachability is a measurable event of a random graph on countably many vertices. -/
private lemma measurable_reachable {V : Type*} [Countable V] {f : SimpleGraph V → SimpleGraph V}
    (hf : ∀ x y, Measurable fun G ↦ (f G).Adj x y) (x y : V) :
    Measurable fun G ↦ (f G).Reachable x y := by
  have hchain (l : List V) : Measurable fun G ↦ l.IsChain (f G).Adj := by
    induction l with
    | nil => simp only [List.IsChain.nil, measurable_const]
    | cons a l ih =>
      cases l with
      | nil => simp only [List.IsChain.singleton, measurable_const]
      | cons b l =>
        simp only [List.isChain_cons_cons]
        exact (hf a b).and ih
  have h : (fun G ↦ (f G).Reachable x y) = fun G ↦ ∃ l : List V,
      (x :: l).IsChain (f G).Adj ∧ (x :: l).getLast (List.cons_ne_nil _ _) = y := by
    funext G
    rw [reachable_iff_reflTransGen]
    exact propext ⟨List.exists_isChain_cons_of_relationReflTransGen,
      fun ⟨l, h1, h2⟩ ↦ List.relationReflTransGen_of_exists_isChain_cons l h1 h2⟩
  rw [h]
  exact Measurable.exists fun l ↦ (hchain _).and measurable_const

/-- Adjacency in a random graph is measurable. -/
private lemma measurable_adj (x y : ℤᵈ) : Measurable fun G : SimpleGraph ℤᵈ ↦ G.Adj x y := by
  exact (measurable_pi_apply y).comp ((measurable_pi_apply x).comp (comap_measurable _))

/-- Having an infinite cluster is measurable. -/
private lemma measurable_infinite {V : Type*} [Countable V]
    {f : SimpleGraph V → SimpleGraph V} (hf : ∀ x y, Measurable fun G ↦ (f G).Adj x y) (x : V) :
    Measurable fun G ↦ {y | (f G).Reachable x y}.Infinite := by
  classical
  have h : (fun G ↦ {y | (f G).Reachable x y}.Infinite) =
      fun G ↦ ∀ s : Finset V, ∃ y, (f G).Reachable x y ∧ y ∉ s :=
    funext fun G ↦ propext ⟨fun h s ↦ h.exists_notMem_finset s, fun h hfin ↦ by
      obtain ⟨y, hy, hys⟩ := h hfin.toFinset
      exact hys (hfin.mem_toFinset.2 hy)⟩
  rw [h]
  exact Measurable.forall fun s ↦ Measurable.exists fun y ↦
    (measurable_reachable hf x y).and measurable_const

/-- **An infinite cluster stays infinite after removing a finite set** from a locally finite graph:
if `x ∈ B` has an infinite cluster, some neighbour of `B` joined to `x` has an infinite cluster in
the graph without the bonds at `B`. -/
private lemma exists_infinite_arm {G : SimpleGraph ℤᵈ} (hG : G ≤ latticeGraph d) (B : Finset ℤᵈ)
    {x : ℤᵈ} (hx : x ∈ B) (hinf : {y | G.Reachable x y}.Infinite) :
    ∃ w, w ∉ B ∧ (∃ u ∈ B, G.Adj u w) ∧ G.Reachable x w ∧
      {y | (G ∖ B).Reachable w y}.Infinite := by
  classical
  set N : Finset ℤᵈ := B.biUnion fun u ↦ (latticeGraph d).neighborFinset u with hN
  have hcover : {y | G.Reachable x y} ⊆
      B ∪ ⋃ w ∈ {w ∈ N | w ∉ B ∧ G.Reachable x w ∧ ∃ u ∈ B, G.Adj u w},
        {y | (G ∖ B).Reachable w y} := by
    intro y hy
    have key : y ∈ B ∨ ∃ w ∈ N, (w ∉ B ∧ G.Reachable x w ∧ ∃ u ∈ B, G.Adj u w) ∧
        (G ∖ B).Reachable w y := by
      rw [Set.mem_ofPred_eq, reachable_iff_reflTransGen] at hy
      induction hy with
      | refl => exact .inl hx
      | @tail a b hxa hab ih =>
        by_cases hb : b ∈ B
        · exact .inl hb
        have hxb : G.Reachable x b :=
          ((reachable_iff_reflTransGen ..).2 hxa).trans hab.reachable
        by_cases ha : a ∈ B
        · exact .inr ⟨b, mem_biUnion.2 ⟨a, ha, (mem_neighborFinset ..).2 (hG hab)⟩,
            ⟨hb, hxb, a, ha, hab⟩, .refl _⟩
        obtain h | ⟨w, hw, hwB, hwa⟩ := ih
        · exact absurd h ha
        exact .inr ⟨w, hw, hwB,
          hwa.trans (Adj.reachable ((delete_adj ..).2 ⟨hab, ha, hb⟩))⟩
    rcases key with h | ⟨w, hw, hwB, h⟩
    · exact .inl h
    · exact .inr (Set.mem_biUnion (mem_filter.2 ⟨hw, hwB⟩) h)
  by_contra! h
  refine hinf (Set.Finite.subset (B.finite_toSet.union
    (Set.Finite.biUnion (finite_toSet _) fun w hw ↦ ?_)) hcover)
  obtain ⟨-, hwB, hxw, hadj⟩ := mem_filter.1 hw
  exact h w hwB hadj hxw

/-- Opening finitely many bonds is measurable. -/
private lemma measurable_sup (H : SimpleGraph ℤᵈ) :
    Measurable fun G : SimpleGraph ℤᵈ ↦ G ⊔ H := by
  refine SimpleGraph.measurable_iff_adj.2 fun u v ↦ ?_
  simp only [sup_adj]
  exact (measurable_adj u v).or measurable_const

/-- Removing the bonds at a finite set is measurable. -/
private lemma measurable_delete_adj (B : Finset ℤᵈ) (x y : ℤᵈ) :
    Measurable fun G : SimpleGraph ℤᵈ ↦ (G ∖ B).Adj x y := by
  simp only [delete_adj]
  exact (measurable_adj x y).and measurable_const

/-- Being a trifurcation block is measurable. -/
private lemma measurableSet_trifurcation (r : ℕ) (c : ℤᵈ) :
    MeasurableSet (trifurcationCube r c) := by
  refine measurableSet_setOfPred.2 (Measurable.and ?_ (Measurable.exists fun w ↦ ?_))
  · exact Measurable.forall fun u ↦ Measurable.forall fun _ ↦ Measurable.forall fun v ↦
      Measurable.forall fun _ ↦ Measurable.forall fun _ ↦ measurable_adj u v
  refine Measurable.and ?_ (Measurable.and ?_ ?_)
  · exact Measurable.forall fun i ↦ measurable_const.and (Measurable.exists fun u ↦
      measurable_const.and (measurable_adj u (w i)))
  · exact Measurable.forall fun i ↦ measurable_infinite (measurable_delete_adj _) (w i)
  · exact Measurable.forall fun i ↦ Measurable.forall fun j ↦ Measurable.forall fun _ ↦
      (measurable_reachable (measurable_delete_adj _) (w i) (w j)).not

/-- Opening the bonds of a cube which meets three infinite clusters makes it a trifurcation
block. -/
private lemma mem_trifurcation_of_open {G : SimpleGraph ℤᵈ} (hG : G ≤ latticeGraph d) {r : ℕ}
    (h : ∃ x : Fin 3 → ℤᵈ, (∀ i, x i ∈ Q[r, 0]) ∧ (∀ i, {y | G.Reachable (x i) y}.Infinite) ∧
      Pairwise fun i j ↦ ¬G.Reachable (x i) (x j)) :
    G ⊔ O[r] ∈ trifurcationCube r 0 := by
  obtain ⟨x, hx, hinf, hsep⟩ := h
  choose w hwQ hadj hxw harm using fun i ↦ exists_infinite_arm hG _ (hx i) (hinf i)
  have hdel : (G ⊔ O[r]) ∖ Q[r, (0 : ℤᵈ)] = G ∖ Q[r, (0 : ℤᵈ)] := by
    ext u v
    simp only [sup_adj, inf_adj, fromRel_adj]
    tauto
  refine ⟨fun u hu v hv huv ↦ .inr ⟨huv, huv.ne, .inl ⟨hu, hv⟩⟩, ?_⟩
  refine ⟨w, fun i ↦ ⟨hwQ i, ?_⟩, fun i ↦ hdel ▸ harm i, fun i j hij hr ↦ hsep hij ?_⟩
  · obtain ⟨u, hu, huw⟩ := hadj i
    exact ⟨u, hu, .inl huw⟩
  · rw [hdel] at hr
    have hr' : G.Reachable (w i) (w j) := hr.mono fun a b h ↦ ((delete_adj ..).1 h).1
    exact (hxw i).trans (hr'.trans (hxw j).symm)

/-- A trifurcation cube of the shifted graph around the origin is one of the graph around `c`. -/
private lemma mem_trifurcation_of_comap {G : SimpleGraph ℤᵈ} {r : ℕ} {c : ℤᵈ}
    (h : G.comap (· + c) ∈ trifurcationCube r (0 : ℤᵈ)) : G ∈ trifurcationCube r c := by
  obtain ⟨hopen, w, hw, harm, hsep⟩ := h
  have hmem (x : ℤᵈ) : x + c ∈ Q[r, c] ↔ x ∈ Q[r, (0 : ℤᵈ)] := by
    simp only [mem_cube, Pi.add_apply, add_sub_cancel_right, Pi.zero_apply, sub_zero]
  have hsur (y : ℤᵈ) : ∃ x, x + c = y := ⟨y - c, sub_add_cancel y c⟩
  let φ : (G.comap (· + c)) ∖ Q[r, (0 : ℤᵈ)] ≃g G ∖ Q[r, c] :=
    ⟨Equiv.addRight c, fun {a b} ↦ by
      rw [delete_adj, delete_adj]
      exact and_congr Iff.rfl (and_congr (not_congr (hmem a)) (not_congr (hmem b)))⟩
  refine ⟨fun u hu v hv huv ↦ ?_, fun i ↦ w i + c, fun i ↦ ?_, fun i ↦ ?_, fun i j hij h ↦
    hsep hij (φ.reachable_iff.1 h)⟩
  · obtain ⟨a, rfl⟩ := hsur u
    obtain ⟨b, rfl⟩ := hsur v
    refine hopen a ((hmem a).1 hu) b ((hmem b).1 hv) (latticeGraph_adj.2 ?_)
    simpa only [latticeGraph_adj, Pi.add_apply, add_sub_add_right_eq_sub] using huv
  · obtain ⟨hwQ, u, hu, huw⟩ := hw i
    exact ⟨mt (hmem _).1 hwQ, u + c, (hmem u).2 hu, huw⟩
  · refine ((harm i).image (add_left_injective c).injOn).mono ?_
    rintro _ ⟨y, hy, rfl⟩
    exact φ.reachable_iff.2 hy

/-- A cube is connected: a graph receiving its lattice bonds joins any two of its points. -/
private lemma reachable_cube {V : Type*} (H : SimpleGraph V) (r : ℕ) (c : ℤᵈ)
    (g : ∀ x ∈ Q[r, c], V)
    (hstep : ∀ x (hx : x ∈ Q[r, c]) y (hy : y ∈ Q[r, c]), (latticeGraph d).Adj x y →
      H.Adj (g x hx) (g y hy))
    (u v : ℤᵈ) (hu : u ∈ Q[r, c]) (hv : v ∈ Q[r, c]) : H.Reachable (g u hu) (g v hv) := by
  induction hn : ∑ i, (u i - v i).natAbs using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    obtain rfl | hne := eq_or_ne u v
    · rfl
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    set e : ℤ := if u i < v i then 1 else -1 with he
    set u' : ℤᵈ := u + Pi.single i e with hu'
    have hval (j : Fin d) : u' j = if j = i then u i + e else u j := by
      rcases eq_or_ne j i with rfl | hj
      · simp [hu']
      · simp [hu', hj]
    have hu'Q : u' ∈ Q[r, c] := mem_cube.2 fun j ↦ by
      have h1 := mem_cube.1 hu j
      have h2 := mem_cube.1 hv j
      rw [abs_le] at h1 h2 ⊢
      rw [hval]
      split_ifs with hj
      · subst hj
        rcases lt_or_gt_of_ne hi with h | h
        · rw [he, ite_eq_left h]
          omega
        · rw [he, ite_eq_right h.asymm]
          omega
      · omega
    have hadj : (latticeGraph d).Adj u u' := by
      refine latticeGraph_adj_iff_exists.2 ⟨i, ?_⟩
      rcases lt_or_gt_of_ne hi with h | h
      · exact .inl (by rw [hu', he, ite_eq_left h])
      · exact .inr (by rw [hu', he, ite_eq_right h.asymm, Pi.single_neg, sub_eq_add_neg])
    refine (hstep u hu u' hu'Q hadj).reachable.trans (ih _ ?_ u' hu'Q rfl)
    rw [← hn]
    refine sum_lt_sum (fun j _ ↦ ?_) ⟨i, mem_univ i, ?_⟩
    all_goals
      simp only [hval, he]
      split_ifs <;> subst_vars <;> omega

/-- A walk of a subgraph of the lattice leaving the cube of radius `R - 1` passes through its outer
shell, staying in the cube of radius `R` up to there. -/
private lemma reachable_shell {H : SimpleGraph ℤᵈ} (hH : H ≤ latticeGraph d) {R : ℕ}
    {w z : ℤᵈ} (p : H.Walk w z) (hw : w ∈ Q[R, 0]) (hz : z ∉ Q[R - 1, 0]) (hR : 1 ≤ R) :
    ∃ b, ∃ hb : b ∈ Q[R, 0], b ∉ Q[R - 1, 0] ∧
      (H.comap (Subtype.val : Q[R, (0 : ℤᵈ)] → ℤᵈ)).Reachable ⟨w, hw⟩ ⟨b, hb⟩ := by
  induction p with
  | nil => exact ⟨_, hw, hz, .refl _⟩
  | @cons a b c hab p ih =>
    by_cases ha : a ∈ Q[R - 1, (0 : ℤᵈ)]
    · have hbQ : b ∈ Q[R, (0 : ℤᵈ)] := mem_cube.2 fun j ↦ by
        have h1 := mem_cube.1 ha j
        have h2 : |a j - b j| ≤ 1 := (single_le_sum (f := fun k ↦ |a k - b k|)
          (fun _ _ ↦ abs_nonneg _) (mem_univ j)).trans (latticeGraph_adj.1 (hH hab)).le
        rw [abs_le] at h1 h2 ⊢
        simp only [Pi.zero_apply] at h1 ⊢
        omega
      obtain ⟨v, hv, hv', hr⟩ := ih hbQ hz
      exact ⟨v, hv, hv', (show (H.comap Subtype.val).Adj ⟨a, hw⟩ ⟨b, hbQ⟩ from hab).reachable.trans
        hr⟩
    · exact ⟨a, hw, ha, .refl _⟩

/-- The blocks of the trifurcation cubes are connected. -/
private lemma reachable_block {G : SimpleGraph ℤᵈ} (r R : ℕ)
    (C : Finset ℤᵈ) (hC : ∀ c ∈ C, G ∈ trifurcationCube r c) (f : Q[R, (0 : ℤᵈ)] → ℤᵈ ⊕ ℤᵈ)
    (hfl : ∀ v c, f v = .inl c ↔ c ∈ C ∧ v.val ∈ Q[r, c])
    (hbox : ∀ c ∈ C, ∀ x ∈ Q[r, c], x ∈ Q[R, (0 : ℤᵈ)])
    (hfr : ∀ v x, f v = .inr x → v.val = x) (u v : Q[R, (0 : ℤᵈ)]) (huv : f u = f v) :
    (fromRel fun x y ↦ (G.comap Subtype.val).Adj x y ∧ f x = f u ∧ f y = f u).Reachable u v := by
  rcases hu : f u with c | x
  · obtain ⟨hc, huc⟩ := (hfl u c).1 hu
    have hvc := ((hfl v c).1 (huv ▸ hu)).2
    refine reachable_cube (fromRel fun x y : Q[R, (0 : ℤᵈ)] ↦
      (G.comap Subtype.val).Adj x y ∧ f x = .inl c ∧ f y = .inl c) r c
      (fun x hx ↦ ⟨x, hbox c hc x hx⟩) (fun x hx y hy hxy ↦ ?_) u.val v.val huc hvc
    have h := (hC c hc).1 x hx y hy hxy
    exact ⟨fun e ↦ h.ne (congrArg Subtype.val e), .inl
      ⟨h, (hfl _ c).2 ⟨hc, hx⟩, (hfl _ c).2 ⟨hc, hy⟩⟩⟩
  · have h : u = v := Subtype.ext ((hfr u x hu).trans (hfr v x (huv ▸ hu)).symm)
    rw [h]

/-- A trifurcation cube is joined to three points of the outer shell which are not joined once
the cube is removed. -/
private lemma exists_trifurcation_arms {G : SimpleGraph ℤᵈ} (hG : G ≤ latticeGraph d) (r R : ℕ)
    (hR : 1 ≤ R) (C : Finset ℤᵈ) (c : ℤᵈ) (hc : c ∈ C) (hT : G ∈ trifurcationCube r c)
    (f : Q[R, (0 : ℤᵈ)] → ℤᵈ ⊕ ℤᵈ) (hfl : ∀ v c, f v = .inl c ↔ c ∈ C ∧ v.val ∈ Q[r, c])
    (hin : ∀ x ∈ Q[r, c], x ∈ Q[R - 1, (0 : ℤᵈ)])
    (hsub : ∀ c ∈ C, ∀ x ∈ Q[r, c], x ∈ Q[R - 1, (0 : ℤᵈ)])
    (hmono : Q[R - 1, (0 : ℤᵈ)] ⊆ Q[R, (0 : ℤᵈ)]) :
    (∃ v, f v = .inl c) ∧ ∃ b : Fin 3 → Q[R, (0 : ℤᵈ)],
      (∀ i, b i ∈ ({v | v.val ∉ Q[R - 1, (0 : ℤᵈ)]} : Finset Q[R, (0 : ℤᵈ)]) ∧
        f (b i) ≠ .inl c ∧ ∃ v, f v = .inl c ∧ (G.comap Subtype.val).Reachable v (b i)) ∧
      Pairwise fun i j ↦ ¬(fromRel fun x y ↦
        (G.comap Subtype.val).Adj x y ∧ f x ≠ .inl c ∧ f y ≠ .inl c).Reachable (b i) (b j) := by
  obtain ⟨-, w, hw, harm, hsep⟩ := hT
  have hcQ : c ∈ Q[r, c] := mem_cube.2 fun i ↦ by simp
  refine ⟨⟨⟨c, hmono (hin c hcQ)⟩, (hfl _ c).2 ⟨hc, hcQ⟩⟩, ?_⟩
  have hb (i : Fin 3) : ∃ b : Q[R, (0 : ℤᵈ)], b.val ∉ Q[R - 1, (0 : ℤᵈ)] ∧
      (∃ v, f v = .inl c ∧ (G.comap Subtype.val).Reachable v b) ∧
      (G ∖ Q[r, c]).Reachable (w i) b.val := by
    obtain ⟨-, u, hu, huw⟩ := hw i
    have hwQ : w i ∈ Q[R, (0 : ℤᵈ)] := mem_cube.2 fun j ↦ by
      have h1 := mem_cube.1 (hin u hu) j
      have h2 : |u j - w i j| ≤ 1 := (single_le_sum (f := fun k ↦ |u k - w i k|)
        (fun _ _ ↦ abs_nonneg _) (mem_univ j)).trans (latticeGraph_adj.1 (hG huw)).le
      rw [abs_le] at h1 h2 ⊢
      simp only [Pi.zero_apply] at h1 ⊢
      omega
    obtain ⟨z, hz, hzQ⟩ := (harm i).exists_notMem_finset (Q[R - 1, (0 : ℤᵈ)])
    obtain ⟨p⟩ := hz
    have hle : G ∖ Q[r, c] ≤ G := fun a b h ↦ ((delete_adj ..).1 h).1
    obtain ⟨b, hbQ, hb, hr⟩ := reachable_shell (hle.trans hG) p hwQ hzQ hR
    have hr' : (G.comap (Subtype.val : Q[R, (0 : ℤᵈ)] → ℤᵈ)).Reachable ⟨w i, hwQ⟩ ⟨b, hbQ⟩ :=
      hr.mono fun _ _ h ↦ hle h
    refine ⟨⟨b, hbQ⟩, hb, ⟨⟨u, hmono (hin u hu)⟩, (hfl _ c).2 ⟨hc, hu⟩,
      (show (G.comap Subtype.val).Adj ⟨u, _⟩ ⟨w i, hwQ⟩ from huw).reachable.trans hr'⟩,
      hr.map ⟨Subtype.val, fun h ↦ h⟩⟩
  choose b hbQ hbv hbw using hb
  refine ⟨b, fun i ↦ ⟨mem_filter.2 ⟨mem_univ _, hbQ i⟩, fun h ↦ hbQ i ?_, hbv i⟩,
    fun i j hij h ↦ hsep hij ?_⟩
  · exact hsub c hc _ ((hfl _ c).1 h).2
  have h' : (G ∖ Q[r, c]).Reachable (b i).val (b j).val := by
    refine h.map ⟨Subtype.val, fun {x y} hxy ↦ (delete_adj ..).2 ?_⟩
    obtain ⟨-, ⟨h1, hx, hy⟩ | ⟨h1, hy, hx⟩⟩ := hxy
    · exact ⟨h1, fun hm ↦ hx ((hfl _ c).2 ⟨hc, hm⟩), fun hm ↦ hy ((hfl _ c).2 ⟨hc, hm⟩)⟩
    · exact ⟨h1.symm, fun hm ↦ hx ((hfl _ c).2 ⟨hc, hm⟩), fun hm ↦ hy ((hfl _ c).2 ⟨hc, hm⟩)⟩
  exact (hbw i).trans (h'.trans (hbw j).symm)

/-- **At most as many disjoint trifurcation cubes as points on the outer shell.** -/
private lemma card_trifurcation_cubes_le {G : SimpleGraph ℤᵈ} (hG : G ≤ latticeGraph d)
    (r R : ℕ) (hR : 1 ≤ R) (C : Finset ℤᵈ) (hC : ∀ c ∈ C, G ∈ trifurcationCube r c)
    (hdisj : ∀ c ∈ C, ∀ c' ∈ C, ∀ x, x ∈ Q[r, c] → x ∈ Q[r, c'] → c = c')
    (hin : ∀ c ∈ C, ∀ i, |c i| + r + 1 ≤ R) : #C ≤ #(Q[R, 0] \ Q[R - 1, 0]) := by
  classical
  set f : Q[R, (0 : ℤᵈ)] → ℤᵈ ⊕ ℤᵈ := fun v ↦
    if h : ∃ c ∈ C, v.val ∈ Q[r, c] then .inl h.choose else .inr v.val with hf
  have hfl (v : Q[R, (0 : ℤᵈ)]) (c : ℤᵈ) : f v = .inl c ↔ c ∈ C ∧ v.val ∈ Q[r, c] := by
    by_cases h : ∃ c ∈ C, v.val ∈ Q[r, c]
    · simp only [hf, dite_eq_left h, Sum.inl.injEq]
      refine ⟨fun hc ↦ hc ▸ h.choose_spec, fun ⟨hc, hvc⟩ ↦ ?_⟩
      exact hdisj _ h.choose_spec.1 _ hc _ h.choose_spec.2 hvc
    · simp only [hf, dite_eq_right h, reduceCtorEq, false_iff]
      exact fun hc ↦ h ⟨c, hc⟩
  have hsub (c) (hc : c ∈ C) (x) (hx : x ∈ Q[r, c]) : x ∈ Q[R - 1, (0 : ℤᵈ)] :=
    mem_cube.2 fun i ↦ by
      have h1 := mem_cube.1 hx i
      have h2 := hin c hc i
      have h3 := abs_sub_abs_le_abs_sub (x i) (c i)
      rw [Pi.zero_apply, sub_zero]
      omega
  have hmono : Q[R - 1, (0 : ℤᵈ)] ⊆ Q[R, (0 : ℤᵈ)] := fun x hx ↦ mem_cube.2 fun i ↦
    (mem_cube.1 hx i).trans (by omega)
  have key := SimpleGraph.card_trifurcation_blocks_le (G.comap Subtype.val) f
    ({v | v.val ∉ Q[R - 1, (0 : ℤᵈ)]} : Finset Q[R, (0 : ℤᵈ)]) (C.image Sum.inl) ?_ ?_
  · rw [card_image_of_injective _ Sum.inl_injective] at key
    refine key.trans (card_le_card_of_injOn Subtype.val (fun v hv ↦ ?_) Subtype.val_injective.injOn)
    exact mem_sdiff.2 ⟨v.property, (mem_filter.1 hv).2⟩
  · refine fun u v huv ↦ reachable_block r R C hC f hfl
      (fun c hc x hx ↦ hmono (hsub c hc x hx)) (fun v x h ↦ ?_) u v huv
    by_cases hv : ∃ c ∈ C, v.val ∈ Q[r, c]
    · simp only [hf, dite_eq_left hv, reduceCtorEq] at h
    · simpa only [hf, dite_eq_right hv, Sum.inr.injEq] using h
  · intro t ht
    obtain ⟨c, hc, rfl⟩ := mem_image.1 ht
    exact exists_trifurcation_arms hG r R hR C c hc (hC c hc) f hfl (hsub c hc) hsub hmono

/-- The expected number of trifurcation cubes is at most the size of the outer shell. -/
private lemma integral_card_le (μ : Measure (SimpleGraph ℤᵈ)) [IsFiniteMeasure μ]
    (hle : ∀ᵐ G ∂μ, G ≤ latticeGraph d)
    (hinv : ∀ a : ℤᵈ, MeasurePreserving (fun G : SimpleGraph ℤᵈ ↦ G.comap (· + a)) μ μ)
    (r R : ℕ) (hR : 1 ≤ R) (C : Finset ℤᵈ)
    (hdisj : ∀ c ∈ C, ∀ c' ∈ C, ∀ x, x ∈ Q[r, c] → x ∈ Q[r, c'] → c = c')
    (hin : ∀ c ∈ C, ∀ i, |c i| + r + 1 ≤ R) :
    #C * μ.real (trifurcationCube r (0 : ℤᵈ)) ≤
      #(Q[R, (0 : ℤᵈ)] \ Q[R - 1, (0 : ℤᵈ)]) * μ.real Set.univ := by
  classical
  set A : ℤᵈ → Set (SimpleGraph ℤᵈ) := fun c ↦
    (fun G ↦ G.comap (· + c)) ⁻¹' (trifurcationCube r (0 : ℤᵈ)) with hA
  have hmeas (c : ℤᵈ) : MeasurableSet (A c) :=
    (measurableSet_trifurcation r 0).preimage (hinv c).measurable
  have hμ (c : ℤᵈ) : μ.real (A c) = μ.real (trifurcationCube r (0 : ℤᵈ)) := by
    rw [measureReal_def, measureReal_def,
      (hinv c).measure_preimage (measurableSet_trifurcation r 0).nullMeasurableSet]
  have hint (c : ℤᵈ) : Integrable ((A c).indicator (1 : SimpleGraph ℤᵈ → ℝ)) μ :=
    (integrable_const 1).indicator (hmeas c)
  have h1 : ∫ G, ∑ c ∈ C, (A c).indicator 1 G ∂μ = #C * μ.real (trifurcationCube r (0 : ℤᵈ)) := by
    rw [integral_finsetSum _ fun c _ ↦ hint c]
    simp only [integral_indicator_one (hmeas _), hμ, sum_const, nsmul_eq_mul]
  rw [← h1, mul_comm _ (μ.real Set.univ), ← smul_eq_mul, ← integral_const]
  refine integral_mono_ae (integrable_finsetSum _ fun c _ ↦ hint c) (integrable_const _) ?_
  filter_upwards [hle] with G hG
  have h2 : ∑ c ∈ C, (A c).indicator (1 : SimpleGraph ℤᵈ → ℝ) G = #{c ∈ C | G ∈ A c} := by
    simp only [Set.indicator_apply, Pi.one_apply, sum_boole]
  rw [h2, Nat.cast_le]
  refine card_trifurcation_cubes_le hG r R hR _ (fun c hc ↦ ?_)
    (fun c hc c' hc' ↦ hdisj c (mem_filter.1 hc).1 c' (mem_filter.1 hc').1)
    fun c hc ↦ hin c (mem_filter.1 hc).1
  exact mem_trifurcation_of_comap (mem_filter.1 hc).2

/-- **Trifurcation cubes have probability zero** under a translation-invariant law: else their
expected number in a large cube would exceed the size of its boundary. -/
private lemma measure_trifurcation_eq_zero (hd : 0 < d) (μ : Measure (SimpleGraph ℤᵈ))
    [IsFiniteMeasure μ] (hle : ∀ᵐ G ∂μ, G ≤ latticeGraph d)
    (hinv : ∀ a : ℤᵈ, MeasurePreserving (fun G : SimpleGraph ℤᵈ ↦ G.comap (· + a)) μ μ)
    (r : ℕ) : μ (trifurcationCube r (0 : ℤᵈ)) = 0 := by
  classical
  by_contra h0
  have hp : 0 < μ.real (trifurcationCube r (0 : ℤᵈ)) :=
    ENNReal.toReal_pos h0 (measure_ne_top _ _)
  set K : ℝ := 2 * d * (2 * r + 3) ^ (d - 1) * μ.real Set.univ with hK
  obtain ⟨n, hn⟩ := exists_nat_gt (K / μ.real (trifurcationCube r (0 : ℤᵈ)))
  set R : ℕ := n * (2 * r + 3) + r + 1 with hR
  set ctr : ℤᵈ → ℤᵈ := fun k i ↦ (2 * r + 3) * k i with hctr
  have hbound := integral_card_le μ hle hinv r R (by omega) ((Q[n, (0 : ℤᵈ)]).image ctr)
    (fun c hc c' hc' x hx hx' ↦ ?_) (fun c hc i ↦ ?_)
  · have hinj : Set.InjOn ctr (Q[n, (0 : ℤᵈ)]) := fun a _ b _ h ↦ funext fun i ↦
      mul_left_cancel₀ (by omega : (2 * r + 3 : ℤ) ≠ 0) (congrFun h i)
    have hQ (m : ℕ) : Q[m, (0 : ℤᵈ)] =
        Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(m : ℤ)) m := by
      simp only [Pi.zero_apply, zero_sub, zero_add]
    rw [card_image_of_injOn hinj, hQ n, hQ R, hQ (R - 1), card_piFinset_Icc_neg_self,
      Fintype.card_fin] at hbound
    have hsh := card_piFinset_Icc_sdiff_le (ι := Fin d) R (by omega)
    rw [Fintype.card_fin] at hsh
    have h2 : (2 * (R : ℝ) + 1) = (2 * n + 1) * (2 * r + 3) := by
      rw [hR]
      push_cast
      ring
    rw [h2, mul_pow] at hsh
    have h3 : (2 * (n : ℝ) + 1) ^ d = (2 * n + 1) ^ (d - 1) * (2 * n + 1) := by
      rw [← pow_succ]
      congr 1
      omega
    have h4 := hbound.trans (mul_le_mul_of_nonneg_right hsh measureReal_nonneg)
    rw [h3] at h4
    have h5 : (2 * (n : ℝ) + 1) * μ.real (trifurcationCube r (0 : ℤᵈ)) ≤ K := by
      refine le_of_mul_le_mul_left ?_ (pow_pos (by positivity : (0 : ℝ) < 2 * n + 1) (d - 1))
      rw [← mul_assoc, hK]
      exact h4.trans_eq (by ring)
    rw [div_lt_iff₀ hp] at hn
    nlinarith [n.cast_nonneg (α := ℝ)]
  · obtain ⟨a, -, rfl⟩ := mem_image.1 hc
    obtain ⟨b, -, rfl⟩ := mem_image.1 hc'
    refine funext fun i ↦ ?_
    have h1 := mem_cube.1 hx i
    have h2 := mem_cube.1 hx' i
    rw [abs_le] at h1 h2
    have h3 : (2 * (r : ℤ) + 3) ∣ ctr a i - ctr b i := ⟨a i - b i, by simp only [hctr]; ring⟩
    exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd h3 (abs_lt.2 ⟨by omega, by omega⟩))
  · obtain ⟨a, ha, rfl⟩ := mem_image.1 hc
    have h1 := mem_cube.1 ha i
    rw [Pi.zero_apply, sub_zero] at h1
    have h2 : |ctr a i| ≤ (2 * r + 3) * n := by
      rw [hctr]
      simp only [abs_mul]
      rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 * r + 3)]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [hR]
    push_cast
    linarith

/-- **There are no three infinite clusters** (Burton and Keane): if the law `μ` of a bond
percolation on `ℤ^d` is invariant under translations and opening finitely many bonds maps null
events to null events, then `μ`-almost surely no three sites lie in three distinct infinite
clusters. -/
theorem measure_three_infinite_clusters_eq_zero (μ : Measure (SimpleGraph ℤᵈ)) [IsFiniteMeasure μ]
    (hle : ∀ᵐ G ∂μ, G ≤ latticeGraph d)
    (hinv : ∀ a : ℤᵈ, MeasurePreserving (fun G : SimpleGraph ℤᵈ ↦ G.comap (· + a)) μ μ)
    (hins : ∀ (B : Finset ℤᵈ),
      μ.map (fun G ↦ G ⊔ (latticeGraph d ⊓ fromRel fun x y ↦ x ∈ B ∧ y ∈ B)) ≪ μ) :
    μ {G | ∃ x : Fin 3 → ℤᵈ, (∀ i, {y | G.Reachable (x i) y}.Infinite) ∧
      Pairwise fun i j ↦ ¬G.Reachable (x i) (x j)} = 0 := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine measure_mono_null (fun G ⟨x, hx, _⟩ ↦ ?_) measure_empty
    exact hx 0 (Set.toFinite _)
  set E : ℕ → Set (SimpleGraph ℤᵈ) := fun r ↦ {G | ∃ x : Fin 3 → ℤᵈ, (∀ i, x i ∈ Q[r, 0]) ∧
    (∀ i, {y | G.Reachable (x i) y}.Infinite) ∧ Pairwise fun i j ↦ ¬G.Reachable (x i) (x j)}
    with hE
  refine measure_mono_null (t := ⋃ r, E r) (fun G ⟨x, hx, hsep⟩ ↦ ?_)
    (measure_iUnion_null fun r ↦ ?_)
  · refine Set.mem_iUnion.2 ⟨univ.sup fun i ↦ univ.sup fun j ↦ (x i j).natAbs, x,
      fun i ↦ mem_cube.2 fun j ↦ ?_, hx, hsep⟩
    have : (x i j).natAbs ≤ univ.sup fun i ↦ univ.sup fun j ↦ (x i j).natAbs :=
      (le_sup (f := fun j ↦ (x i j).natAbs) (mem_univ j)).trans
        (le_sup (f := fun i ↦ univ.sup fun j ↦ (x i j).natAbs) (mem_univ i))
    rw [Pi.zero_apply, sub_zero, abs_le]
    omega
  refine measure_mono_null_ae (t := (fun G ↦ G ⊔ (latticeGraph d ⊓ fromRel fun x y ↦
    x ∈ Q[r, 0] ∧ y ∈ Q[r, 0])) ⁻¹' (trifurcationCube r 0)) ?_ ?_
  · filter_upwards [hle] with G hG h
    exact mem_trifurcation_of_open hG h
  have hT : μ (trifurcationCube r 0) = 0 := measure_trifurcation_eq_zero hd μ hle hinv r
  have h := hins (Q[r, 0]) hT
  rwa [Measure.map_apply (measurable_sup _) (measurableSet_trifurcation r 0)] at h

end TauCeti
