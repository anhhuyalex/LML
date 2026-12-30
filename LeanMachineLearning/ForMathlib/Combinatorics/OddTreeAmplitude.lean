/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.Branch
public import LeanMachineLearning.ForMathlib.Combinatorics.TreeWeakOrder
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Fintype.Perm

/-!
# The amplitude of a tree with odd degrees

For a set `D` of edges of a graph let `h D` be half the number of vertices of odd degree in `D`. The
amplitude of a graph at `q` is the sum, over the weak orders of its edges, of the product over the
proper prefixes `D` of `q ^ h D / (1 - q ^ h D)`. For a tree on `2 r` vertices with all degrees one
or three and `q = ζ` a primitive `r`-th root of unity it factorizes over the vertices of degree
three.

## Main definitions

* `SimpleGraph.oddVertices`: the vertices of odd degree of a set of edges.
* `SimpleGraph.treeAmplitude`: the amplitude.

## Main results

* `SimpleGraph.IsTree.exists_pos_treeAmplitude_exp`: the sign of the amplitude.
* `SimpleGraph.IsTree.treeAmplitude_eq_prod`: the product formula.

## References

* Jinzheng Li, Yuqi Li, Yidi Qi, Hao-Yu Sun, *Differential transcendence and non-holonomicity of the
  three-dimensional Ising model*, arXiv:2612.02396, Lemma A.6 and equation (A.11).
-/

public section

open Finset

/-- The sum over the six orders of three events at a vertex, equation (A.11) of Li, Li, Qi and Sun.
The order `(i, j, k)` carries the factor of the arc `i → j` with variable `a i` and of the arc
`j → k` with variable `(a k)⁻¹`, strict where the labels decrease. -/
theorem sum_perm_fin_three_eq {K : Type*} [Field K] (a : Fin 3 → K) (h1 : ∀ i, a i ≠ 1)
    (h0 : ∀ i, a i ≠ 0) :
    ∑ σ : Equiv.Perm (Fin 3),
        a (σ 0) ^ (if σ 1 < σ 0 then 1 else 0) * (1 - a (σ 0))⁻¹ *
          ((a (σ 2))⁻¹ ^ (if σ 2 < σ 1 then 1 else 0) * (1 - (a (σ 2))⁻¹)⁻¹) =
      -2 * (1 - a 0 * a 1 * a 2) * (∏ i, (1 - a i))⁻¹ := by
  have h2 (i) : 1 - a i ≠ 0 := sub_ne_zero.2 (h1 i).symm
  have h3 (i) : a i - 1 ≠ 0 := sub_ne_zero.2 (h1 i)
  have h4 (i) : 1 - (a i)⁻¹ = (a i - 1) / a i := by rw [sub_div, div_self (h0 i), one_div]
  have huniv : (univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
        Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by decide
  rw [huniv, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton]
  simp only [Equiv.Perm.coe_one, id_eq, Equiv.Perm.coe_mul, Function.comp_apply,
    Equiv.swap_apply_def, Fin.reduceEq, reduceIte, Fin.reduceLT, pow_zero, pow_one, one_mul,
    Fin.prod_univ_three, h4]
  field_simp [h0, h2, h3]
  ring

/-- A connected directed graph with one arc less than it has vertices has a leaf. -/
private lemma exists_leaf_of_card_add_one {V A : Type*} [Fintype V] [Fintype A]
    {tail head : A → V} (hcard : Fintype.card A + 1 = Fintype.card V)
    (hconst : ∀ T : V → ℤ, (∀ a, T (head a) = T (tail a)) → ∀ v w, T v = T w)
    (hA : 0 < Fintype.card A) :
    ∃ v a₀ u, u ≠ v ∧ (tail a₀ = v ∧ head a₀ = u ∨ tail a₀ = u ∧ head a₀ = v) ∧
      ∀ a ≠ a₀, tail a ≠ v ∧ head a ≠ v := by
  classical
  set d : V → Finset (A ⊕ A) := fun v ↦
    (({a | tail a = v} : Finset A)).disjSum ({a | head a = v} : Finset A) with hd
  have hsum : ∑ v, #(d v) = 2 * Fintype.card A := by
    simp only [hd, card_disjSum, sum_add_distrib]
    rw [← card_eq_sum_card_fiberwise (fun a _ ↦ mem_univ (tail a)),
      ← card_eq_sum_card_fiberwise (fun a _ ↦ mem_univ (head a)), card_univ, two_mul]
  obtain ⟨v, hv⟩ : ∃ v, #(d v) ≤ 1 := by
    by_contra! h
    have : ∑ _v : V, 2 ≤ ∑ v, #(d v) := sum_le_sum fun v _ ↦ h v
    simp only [sum_const, card_univ, smul_eq_mul] at this
    lia
  have hmem (a) : (.inl a ∈ d v ↔ tail a = v) ∧ (.inr a ∈ d v ↔ head a = v) := by
    simp [hd]
  obtain ⟨x, hx⟩ : (d v).Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro h0
    obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by lia) v
    have := hconst (fun z ↦ if z = v then 1 else 0) (fun a ↦ ?_) v w
    · simp [hw] at this
    have h1 : tail a ≠ v := fun h ↦ by simpa [h0] using (hmem a).1.2 h
    have h2 : head a ≠ v := fun h ↦ by simpa [h0] using (hmem a).2.2 h
    simp [h1, h2]
  have huniq {y} (hy : y ∈ d v) : y = x := card_le_one.1 hv y hy x hx
  rcases x with a₀ | a₀
  · have h1 := (hmem a₀).1.1 hx
    refine ⟨v, a₀, head a₀, fun h ↦ by simpa using huniq ((hmem a₀).2.2 h), Or.inl ⟨h1, rfl⟩,
      fun a ha ↦ ⟨fun h ↦ ha (by simpa using huniq ((hmem a).1.2 h)),
        fun h ↦ by simpa using huniq ((hmem a).2.2 h)⟩⟩
  · have h1 := (hmem a₀).2.1 hx
    refine ⟨v, a₀, tail a₀, fun h ↦ by simpa using huniq ((hmem a₀).1.2 h), Or.inr ⟨rfl, h1⟩,
      fun a ha ↦ ⟨fun h ↦ by simpa using huniq ((hmem a).1.2 h),
        fun h ↦ ha (by simpa using huniq ((hmem a).2.2 h))⟩⟩

/-- A connected directed graph with one arc less than it has vertices is a tree: every system of
differences along its arcs is realized. Connectedness is stated as: a function which does not change
along the arcs is constant. -/
theorem exists_sub_eq_of_card_add_one {V A : Type*} [Fintype V] [Fintype A] {tail head : A → V}
    (hcard : Fintype.card A + 1 = Fintype.card V)
    (hconst : ∀ T : V → ℤ, (∀ a, T (head a) = T (tail a)) → ∀ v w, T v = T w)
    {M : Type*} [AddCommGroup M] (g : A → M) :
    ∃ T : V → M, ∀ a, T (head a) - T (tail a) = g a := by
  classical
  induction hn : Fintype.card A generalizing V A with
  | zero =>
    have := Fintype.card_eq_zero_iff.1 hn
    exact ⟨0, fun a ↦ isEmptyElim a⟩
  | succ n ih =>
    obtain ⟨v, a₀, u, huv, ha₀, hother⟩ := exists_leaf_of_card_add_one hcard hconst (by lia)
    have htail (b : {b // b ≠ a₀}) : tail b.val ≠ v := (hother b.val b.property).1
    have hhead (b : {b // b ≠ a₀}) : head b.val ≠ v := (hother b.val b.property).2
    let tail' (b : {b // b ≠ a₀}) : {x // x ≠ v} := ⟨tail b.val, htail b⟩
    let head' (b : {b // b ≠ a₀}) : {x // x ≠ v} := ⟨head b.val, hhead b⟩
    have hA : Fintype.card {b // b ≠ a₀} = n := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      lia
    have hV : Fintype.card {x // x ≠ v} = n + 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      lia
    have hconst' (T : {x // x ≠ v} → ℤ) (hT : ∀ b, T (head' b) = T (tail' b)) (x y) :
        T x = T y := by
      set T' : V → ℤ := fun z ↦ if h : z = v then T ⟨u, huv⟩ else T ⟨z, h⟩ with hT'
      have h' (z : {x // x ≠ v}) : T' z.val = T z := dite_eq_right z.property
      have hu : T' u = T ⟨u, huv⟩ := dite_eq_right huv
      have hv : T' v = T ⟨u, huv⟩ := dite_eq_left rfl
      have := hconst T' (fun a ↦ ?_) x.val y.val
      · rwa [h', h'] at this
      by_cases h : a = a₀
      · subst h
        rcases ha₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, hu, hv]
      · exact (h' (head' ⟨a, h⟩)).trans ((hT ⟨a, h⟩).trans (h' (tail' ⟨a, h⟩)).symm)
    obtain ⟨T, hT⟩ := ih (tail := tail') (head := head') (by lia) hconst' (fun b ↦ g b.val) hA
    set c : M := if tail a₀ = v then T ⟨u, huv⟩ - g a₀ else T ⟨u, huv⟩ + g a₀ with hc
    refine ⟨fun z ↦ if h : z = v then c else T ⟨z, h⟩, fun a ↦ ?_⟩
    by_cases h : a = a₀
    · subst h
      rcases ha₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [hc, h1, h2, huv, dite_true,
        dite_false, ite_true, ite_false] <;> abel
    · have hb := hT ⟨a, h⟩
      simp only [tail', head'] at hb
      have h1 : head a ≠ v := hhead ⟨a, h⟩
      have h2 : tail a ≠ v := htail ⟨a, h⟩
      simp only [h1, h2, dite_false]
      exact hb

namespace SimpleGraph

variable {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]

/-- The vertices which lie on an odd number of the edges in `D`. -/
def oddVertices (D : Finset G.edgeSet) : Finset W :=
  {x | Odd #{e ∈ D | x ∈ e.val}}

open scoped Classical in
/-- The sum over the weak orders of the edges of `G` of the product over the proper prefixes `D` of
`q ^ h D / (1 - q ^ h D)`, where `h D` is half the number of odd vertices of `D`. -/
noncomputable def treeAmplitude {K : Type*} [Field K] (q : K) : K :=
  weakOrderSum (A := Empty) Empty.elim Empty.elim (∅ : Set Empty)
    (fun D : Finset G.edgeSet ↦
      q ^ (#(G.oddVertices D) / 2) * (1 - q ^ (#(G.oddVertices D) / 2))⁻¹) univ

omit [DecidableRel G.Adj] in
lemma mem_oddVertices (D : Finset G.edgeSet) (x : W) :
    x ∈ G.oddVertices D ↔ Odd #{e ∈ D | x ∈ e.val} := by
  simp [oddVertices]

lemma treeAmplitude_eq_weakOrderSum {K : Type*} [Field K] (q : K) :
    G.treeAmplitude q = weakOrderSum (A := Empty) Empty.elim Empty.elim (∅ : Set Empty)
      (fun D : Finset G.edgeSet ↦
        q ^ (#(G.oddVertices D) / 2) * (1 - q ^ (#(G.oddVertices D) / 2))⁻¹) univ := by
  rw [treeAmplitude]

omit [DecidableRel G.Adj] in
/-- The spins flipped by a set of edges are those at the vertices where it has odd degree. -/
lemma sum_incidence_eq (D : Finset G.edgeSet) :
    (∑ e ∈ D, fun x : W ↦ if x ∈ e.val then (1 : ZMod 2) else 0) =
      fun x ↦ if x ∈ G.oddVertices D then 1 else 0 := by
  funext x
  rw [Finset.sum_apply, sum_boole]
  split_ifs with h
  · exact ZMod.natCast_eq_one_iff_odd.2 ((G.mem_oddVertices _ _).1 h)
  · exact ZMod.natCast_eq_zero_iff_even.2
      (Nat.not_odd_iff_even.1 (mt (G.mem_oddVertices _ _).2 h))

omit [DecidableRel G.Adj] in
/-- The number of flipped spins of a set of edges is its number of vertices of odd degree. -/
lemma hammingNorm_sum_incidence (D : Finset G.edgeSet) :
    hammingNorm (∑ e ∈ D, fun x : W ↦ if x ∈ e.val then (1 : ZMod 2) else 0) =
      #(G.oddVertices D) := by
  rw [sum_incidence_eq, hammingNorm]
  exact congrArg card (by ext x; simp)

variable {G}

namespace IsTree

variable (hG : G.IsTree) {v w : W}
include hG

omit [DecidableRel G.Adj] in
/-- Over a branch, the number of edges of `D` at a vertex adds up to an odd number exactly when `D`
contains the edge leading to the branch. -/
lemma sum_card_incident_branch (h : G.Adj v w) (D : Finset G.edgeSet) :
    ((∑ x ∈ G.branch w v, #{e ∈ D | x ∈ e.val} : ℕ) : ZMod 2) =
      if ⟨s(v, w), h⟩ ∈ D then 1 else 0 := by
  classical
  have hv : v ∉ G.branch w v := hG.isAcyclic.notMem_branch h.symm
  have key (e : G.edgeSet) : ((#{x ∈ G.branch w v | x ∈ e.val} : ℕ) : ZMod 2) =
      if e = ⟨s(v, w), h⟩ then 1 else 0 := by
    obtain ⟨z, hz⟩ := e
    induction z using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := hz
      have hsplit : {x ∈ G.branch w v | x ∈ s(a, b)} =
          {x ∈ ({a, b} : Finset W) | x ∈ G.branch w v} := by
        ext x
        simp [Sym2.mem_iff, and_comm]
      rw [hsplit, card_filter, sum_pair hab.ne]
      by_cases he : s(a, b) = s(v, w)
      · have hw : w ∈ G.branch w v := self_mem_branch
        rw [ite_eq_left (Subtype.ext he)]
        rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hv, hw]
      · have hstep {c d : W} (h1 : G.Adj c d) (h2 : s(c, d) ≠ s(v, w))
            (hc : c ∈ G.branch w v) : d ∈ G.branch w v := by
          have h' : (G.deleteEdges {s(v, w)}).Adj c d := deleteEdges_adj.2 ⟨h1, h2⟩
          rw [mem_branch, Sym2.eq_swap] at hc ⊢
          exact hc.trans h'.reachable
        have hiff : a ∈ G.branch w v ↔ b ∈ G.branch w v :=
          ⟨hstep hab he, hstep hab.symm (by rwa [Sym2.eq_swap])⟩
        rw [ite_eq_right fun h' ↦ he (Subtype.ext_iff.1 h')]
        simp only [← hiff]
        split_ifs <;> rfl
  have hswap : ∑ x ∈ G.branch w v, #{e ∈ D | x ∈ e.val} =
      ∑ e ∈ D, #{x ∈ G.branch w v | x ∈ e.val} := by
    simp only [card_filter]
    exact sum_comm
  rw [hswap, Nat.cast_sum]
  simp only [key, sum_ite_eq']

omit hG in
lemma card_incident (x : W) : #{e : G.edgeSet | x ∈ e.val} = G.degree x := by
  rw [← card_incidenceFinset_eq_degree]
  refine card_bij (fun e _ ↦ e.val) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    fun e he ↦ ?_
  · rw [mem_incidenceFinset]
    exact ⟨e.property, (mem_filter.1 he).2⟩
  · rw [mem_incidenceFinset] at he
    exact ⟨⟨e, he.1⟩, by simpa using he.2, rfl⟩

omit [DecidableEq W] in
lemma odd_card_branch (hodd : ∀ x, Odd (G.degree x)) (h : G.Adj v w) : Odd #(G.branch w v) := by
  classical
  have := hG.sum_card_incident_branch h univ
  simp only [mem_univ, ite_true, card_incident, Nat.cast_sum,
    fun x ↦ ZMod.natCast_eq_one_iff_odd.2 (hodd x), sum_const, nsmul_one] at this
  exact ZMod.natCast_eq_one_iff_odd.1 this

omit [DecidableRel G.Adj] in
/-- A nonempty set of edges of a tree has a vertex of odd degree. -/
lemma oddVertices_nonempty {D : Finset G.edgeSet} (hD : D.Nonempty) :
    (G.oddVertices D).Nonempty := by
  obtain ⟨⟨e, he⟩, heD⟩ := hD
  induction e using Sym2.ind with
  | _ v w =>
    have h : G.Adj v w := he
    have := hG.sum_card_incident_branch h D
    rw [ite_eq_left heD] at this
    by_contra hempty
    rw [not_nonempty_iff_eq_empty, oddVertices, filter_eq_empty_iff] at hempty
    rw [Nat.cast_sum, sum_eq_zero fun x _ ↦ ?_] at this
    · exact zero_ne_one this
    exact ZMod.natCast_eq_zero_iff_even.2 (Nat.not_odd_iff_even.1 (hempty (mem_univ x)))

/-- If all the degrees are odd, only the set of all edges has all vertices of odd degree. -/
lemma oddVertices_ne_univ (hodd : ∀ x, Odd (G.degree x)) {D : Finset G.edgeSet} (hD : D ≠ univ) :
    G.oddVertices D ≠ univ := by
  obtain ⟨⟨e, he⟩, heD⟩ : ∃ e, e ∉ D := by simpa [eq_univ_iff_forall] using hD
  induction e using Sym2.ind with
  | _ v w =>
    have h : G.Adj v w := he
    intro huniv
    have := hG.sum_card_incident_branch h D
    have hx (x : W) : ((#{e ∈ D | x ∈ e.val} : ℕ) : ZMod 2) = 1 := by
      have : x ∈ G.oddVertices D := huniv ▸ mem_univ x
      exact ZMod.natCast_eq_one_iff_odd.2 (mem_filter.1 this).2
    rw [ite_eq_right heD, Nat.cast_sum, sum_congr rfl fun x _ ↦ hx x, sum_const, nsmul_one,
      ZMod.natCast_eq_one_iff_odd.2 (hG.odd_card_branch hodd h)] at this
    exact one_ne_zero this

omit hG [DecidableRel G.Adj] in
/-- The handshake lemma for a set of edges. -/
lemma sum_card_filter_mem (D : Finset G.edgeSet) :
    ∑ x : W, #{e ∈ D | x ∈ e.val} = 2 * #D := by
  simp only [card_filter]
  rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun ⟨e, he⟩ _ ↦ ?_
  induction e using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := he
    rw [← card_filter, show ({x : W | x ∈ s(a, b)} : Finset W) = {a, b} by ext; simp,
      card_pair hab.ne]

omit hG [DecidableRel G.Adj] in
lemma even_card_oddVertices (D : Finset G.edgeSet) : Even #(G.oddVertices D) := by
  rw [← ZMod.natCast_eq_zero_iff_even, oddVertices, card_filter, Nat.cast_sum]
  have hterm (x : W) : ((if Odd #{e ∈ D | x ∈ e.val} then 1 else 0 : ℕ) : ZMod 2) =
      (#{e ∈ D | x ∈ e.val} : ZMod 2) := by
    split_ifs with h
    · rw [ZMod.natCast_eq_one_iff_odd.2 h, Nat.cast_one]
    · rw [ZMod.natCast_eq_zero_iff_even.2 (Nat.not_odd_iff_even.1 h), Nat.cast_zero]
  rw [sum_congr rfl fun x _ ↦ hterm x, ← Nat.cast_sum, sum_card_filter_mem, Nat.cast_mul,
    ZMod.natCast_self, zero_mul]

/-! ### The product formula

A choice `σ` of the order of the three edges at each vertex `c` of degree three is given by an
enumeration `b c` of these edges and permutations `π c`: the edges are `b c (π c 0)`,
`b c (π c 1)`, `b c (π c 2)`. -/

section Orders

variable (b : ∀ c : {v : W // G.degree v = 3}, Fin 3 ≃ {e : G.edgeSet // c.val ∈ e.val})
  (π : {v : W // G.degree v = 3} → Equiv.Perm (Fin 3))

/-- The arc `(c, i)` goes from the `i`-th to the `(i + 1)`-st edge at `c`. -/
private def arcTail (a : {v : W // G.degree v = 3} × Fin 2) : G.edgeSet :=
  (b a.1 (π a.1 a.2.castSucc)).val

private def arcHead (a : {v : W // G.degree v = 3} × Fin 2) : G.edgeSet :=
  (b a.1 (π a.1 a.2.succ)).val

omit hG [DecidableEq W] in
private lemma card_cubic (hodd : ∀ x, G.degree x = 1 ∨ G.degree x = 3) :
    2 * #G.edgeFinset = Fintype.card W + 2 * Fintype.card {v : W // G.degree v = 3} := by
  classical
  rw [← sum_degrees_eq_twice_card_edges, Fintype.card_subtype, card_filter, mul_sum,
    ← card_univ, card_eq_sum_ones, ← sum_add_distrib]
  exact sum_congr rfl fun x _ ↦ by rcases hodd x with h | h <;> simp [h]

omit [DecidableEq W] in
private lemma card_arcs_add_one (hodd : ∀ x, G.degree x = 1 ∨ G.degree x = 3) :
    Fintype.card ({v : W // G.degree v = 3} × Fin 2) + 1 = Fintype.card G.edgeSet := by
  classical
  have h1 := card_cubic (G := G) hodd
  have h2 := hG.card_edgeFinset
  rw [edgeFinset_card] at h1 h2
  rw [Fintype.card_prod, Fintype.card_fin]
  lia

omit [DecidableEq W] in
private lemma const_of_arcs (hodd : ∀ x, G.degree x = 1 ∨ G.degree x = 3) (T : G.edgeSet → ℤ)
    (hT : ∀ a, T (arcHead b π a) = T (arcTail b π a)) (e f : G.edgeSet) : T e = T f := by
  classical
  have hstar (x : W) (e f : G.edgeSet) (he : x ∈ e.val) (hf : x ∈ f.val) : T e = T f := by
    rcases hodd x with h | h
    · rw [← card_incident (G := G), card_eq_one] at h
      obtain ⟨g, hg⟩ := h
      have hmem (d : G.edgeSet) (hd : x ∈ d.val) : d = g := by
        rw [← mem_singleton, ← hg]
        simpa using hd
      rw [hmem e he, hmem f hf]
    · set c : {v : W // G.degree v = 3} := ⟨x, h⟩
      have h01 := hT (c, 0)
      have h12 := hT (c, 1)
      have hall (j : Fin 3) : T (b c j).val = T (b c (π c 1)).val := by
        obtain ⟨i, rfl⟩ := (π c).surjective j
        fin_cases i
        exacts [h01.symm, rfl, h12]
      have key (d : G.edgeSet) (hd : x ∈ d.val) : T d = T (b c (π c 1)).val := by
        have := hall ((b c).symm ⟨d, hd⟩)
        rwa [Equiv.apply_symm_apply] at this
      rw [key e he, key f hf]
  have hwalk : ∀ {x y : W} (p : G.Walk x y) (e f : G.edgeSet), x ∈ e.val → y ∈ f.val →
      T e = T f := by
    intro x y p
    induction p with
    | nil => exact hstar _
    | @cons u v w h p ih =>
      intro e f he hf
      exact (hstar u e ⟨s(u, v), h⟩ he (Sym2.mem_mk_left _ _)).trans
        (ih _ f (Sym2.mem_mk_right _ _) hf)
  obtain ⟨x, hx⟩ : ∃ x, x ∈ e.val := ⟨_, Sym2.out_fst_mem _⟩
  obtain ⟨y, hy⟩ : ∃ y, y ∈ f.val := ⟨_, Sym2.out_fst_mem _⟩
  obtain ⟨p⟩ := hG.connected.preconnected x y
  exact hwalk p e f hx hy

omit hG in
/-- Under the closure conditions of a prefix, the odd vertices are counted by the edges of the
prefix and the vertices whose middle edge it contains. -/
private lemma card_oddVertices_eq (hodd : ∀ x, G.degree x = 1 ∨ G.degree x = 3)
    {D : Finset G.edgeSet} (hD : ∀ a, arcHead b π a ∈ D → arcTail b π a ∈ D) :
    (#(G.oddVertices D) : ℤ) =
      2 * #D - 2 * #{c : {v : W // G.degree v = 3} | (b c (π c 1)).val ∈ D} := by
  have hsum : ∑ x : W, (#{e ∈ D | x ∈ e.val} : ℤ) = 2 * #D := by
    exact_mod_cast sum_card_filter_mem D
  have hmid : (#{c : {v : W // G.degree v = 3} | (b c (π c 1)).val ∈ D} : ℤ) =
      ∑ x : W, if h : G.degree x = 3 then
        (if (b ⟨x, h⟩ (π ⟨x, h⟩ 1)).val ∈ D then 1 else 0) else 0 := by
    rw [sum_dite, sum_const_zero, add_zero, card_filter, Nat.cast_sum]
    refine (Fintype.sum_equiv (Equiv.subtypeEquivRight fun x ↦ by simp) _ _ fun c ↦ ?_).trans
      (sum_coe_sort_eq_attach _ _)
    rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rfl
  rw [hmid, ← hsum, mul_sum, ← sum_sub_distrib, oddVertices, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rcases hodd x with h | h
  · have h3 : G.degree x ≠ 3 := by lia
    have h1 : #{e ∈ D | x ∈ e.val} ≤ 1 := by
      rw [← h, ← card_incident]
      exact card_le_card (filter_subset_filter _ (subset_univ _))
    rw [dite_eq_right h3, mul_zero, sub_zero]
    interval_cases #{e ∈ D | x ∈ e.val} <;> simp
  · set c : {v : W // G.degree v = 3} := ⟨x, h⟩
    have hdeg : #{e ∈ D | x ∈ e.val} = ∑ i : Fin 3, if (b c (π c i)).val ∈ D then 1 else 0 := by
      rw [Equiv.sum_comp (π c) fun j ↦ if (b c j).val ∈ D then 1 else 0,
        Equiv.sum_comp (b c) fun e ↦ if e.val ∈ D then 1 else 0, ← card_filter]
      refine (card_bij (fun e _ ↦ e.val) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
        fun e he ↦ ?_).symm
      · exact mem_filter.2 ⟨(mem_filter.1 he).2, e.property⟩
      · exact ⟨⟨e, (mem_filter.1 he).2⟩, by simpa using (mem_filter.1 he).1, rfl⟩
    have h01 : (b c (π c 1)).val ∈ D → (b c (π c 0)).val ∈ D := hD (c, 0)
    have h12 : (b c (π c 2)).val ∈ D → (b c (π c 1)).val ∈ D := hD (c, 1)
    rw [dite_eq_left h, hdeg, Fin.sum_univ_three]
    change _ = _ - 2 * (if (b c (π c 1)).val ∈ D then 1 else 0)
    by_cases h2 : (b c (π c 2)).val ∈ D
    · simp [h2, h12 h2, h01 (h12 h2), show Odd 3 by decide]
    by_cases h1 : (b c (π c 1)).val ∈ D
    · simp [h1, h2, h01 h1]
    by_cases h0 : (b c (π c 0)).val ∈ D <;> simp [h0, h1, h2]

end Orders

/-- The exponent of an edge seen from the vertex `v`: half of one more than the size of the branch
behind the other end. -/
private noncomputable def halfBranch (v : W) (e : {e : G.edgeSet // v ∈ e.val}) : ℕ :=
  (#(G.branch (Sym2.Mem.other e.property) v) + 1) / 2

omit hG [Fintype W] [DecidableEq W] [DecidableRel G.Adj] in
private lemma adj_other {v : W} (e : {e : G.edgeSet // v ∈ e.val}) :
    G.Adj v (Sym2.Mem.other e.property) := by
  have := e.val.property
  rwa [← Sym2.other_spec e.property, mem_edgeSet] at this

omit [DecidableEq W] in
private lemma two_mul_halfBranch (hodd : ∀ x, Odd (G.degree x)) (v : W)
    (e : {e : G.edgeSet // v ∈ e.val}) :
    2 * halfBranch v e = #(G.branch (Sym2.Mem.other e.property) v) + 1 := by
  classical
  obtain ⟨k, hk⟩ := hG.odd_card_branch hodd (adj_other e)
  unfold halfBranch
  lia

omit hG [DecidableEq W] in
/-- The three edges at a vertex of degree three lead to its three neighbours. -/
private lemma map_other_eq_neighborFinset {v : W} (b : Fin 3 ≃ {e : G.edgeSet // v ∈ e.val}) :
    univ.map ⟨fun j ↦ Sym2.Mem.other (b j).property, fun i j h ↦
      b.injective (Subtype.ext (Subtype.ext (by
        rw [← Sym2.other_spec (b i).property, ← Sym2.other_spec (b j).property]
        exact congrArg _ h)))⟩ = G.neighborFinset v := by
  classical
  ext w
  simp only [mem_map, mem_univ, true_and, mem_neighborFinset]
  refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ adj_other (b j), fun hw ↦ ?_⟩
  have key (e : {e : G.edgeSet // v ∈ e.val}) (he : e = ⟨⟨s(v, w), hw⟩, Sym2.mem_mk_left _ _⟩) :
      Sym2.Mem.other e.property = w := by
    subst he
    exact (Sym2.congr_right (a := v)).1 (Sym2.other_spec _)
  exact ⟨_, key _ (b.apply_symm_apply _)⟩

omit [DecidableEq W] in
/-- At a vertex of degree three the exponents add up to half of the number of vertices, plus one. -/
private lemma sum_halfBranch (hodd : ∀ x, Odd (G.degree x)) {r : ℕ}
    (hcard : Fintype.card W = 2 * r) {v : W}
    (b : Fin 3 ≃ {e : G.edgeSet // v ∈ e.val}) : ∑ j, halfBranch v (b j) = r + 1 := by
  classical
  have h1 := hG.sum_card_branch_add_one v
  rw [← map_other_eq_neighborFinset b, sum_map] at h1
  change ∑ j, #(G.branch (Sym2.Mem.other (b j).property) v) + 1 = _ at h1
  have h2 : 2 * ∑ j, halfBranch v (b j) =
      ∑ j, #(G.branch (Sym2.Mem.other (b j).property) v) + 3 := by
    simp only [mul_sum, hG.two_mul_halfBranch hodd, sum_add_distrib, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
  lia

omit [DecidableEq W] in
private lemma halfBranch_pos_lt (hodd : ∀ x, Odd (G.degree x)) {r : ℕ}
    (hcard : Fintype.card W = 2 * r) {v : W}
    (b : Fin 3 ≃ {e : G.edgeSet // v ∈ e.val}) (j : Fin 3) :
    0 < halfBranch v (b j) ∧ halfBranch v (b j) < r := by
  classical
  have hpos (i) : 0 < halfBranch v (b i) := by
    have := hG.two_mul_halfBranch hodd v (b i)
    lia
  refine ⟨hpos j, ?_⟩
  have h := hG.sum_halfBranch hodd hcard b
  rw [Fin.sum_univ_three] at h
  have := hpos 0
  have := hpos 1
  have := hpos 2
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> lia

/-- The exponents of an edge, over its ends of degree three, add up to one modulo `r`. -/
private lemma sum_halfBranch_edge (hodd : ∀ x, G.degree x = 1 ∨ G.degree x = 3) {r : ℕ}
    (hr : 2 ≤ r) (hcard : Fintype.card W = 2 * r) (e : G.edgeSet) :
    (∑ x : W, if h : x ∈ e.val ∧ G.degree x = 3 then (halfBranch x ⟨e, h.1⟩ : ZMod r) else 0) =
      1 := by
  have hodd' (x : W) : Odd (G.degree x) := by rcases hodd x with h | h <;> rw [h] <;> decide
  obtain ⟨z, hz⟩ := e
  induction z using Sym2.ind with
  | _ x y =>
    have hxy : G.Adj x y := hz
    set e : G.edgeSet := ⟨s(x, y), hz⟩
    have hx : x ∈ e.val := Sym2.mem_mk_left _ _
    have hy : y ∈ e.val := Sym2.mem_mk_right _ _
    have hox : Sym2.Mem.other hx = y := Sym2.congr_right.1 (Sym2.other_spec hx)
    have hoy : Sym2.Mem.other hy = x :=
      Sym2.congr_right.1 ((Sym2.other_spec hy).trans Sym2.eq_swap)
    rw [sum_eq_add x y hxy.ne
      (fun c _ hc ↦ dite_eq_right fun h ↦ (Sym2.mem_iff.1 h.1).elim hc.1 hc.2) (by simp) (by simp)]
    have h1 := hG.card_branch_add_card_branch hxy
    have h2 := hG.two_mul_halfBranch hodd' x ⟨e, hx⟩
    have h3 := hG.two_mul_halfBranch hodd' y ⟨e, hy⟩
    simp only [hox] at h2
    simp only [hoy] at h3
    have hleaf {a c : W} (h : G.Adj a c) (hc : G.degree c = 1) : #(G.branch c a) = 1 :=
      hG.card_branch_of_degree_eq_one h.symm hc
    rcases hodd x with hx1 | hx3 <;> rcases hodd y with hy1 | hy3
    · have := hleaf hxy hy1
      have := hleaf hxy.symm hx1
      lia
    · have := hleaf hxy.symm hx1
      have hh : halfBranch y ⟨e, hy⟩ = 1 := by lia
      rw [dite_eq_right (by lia), dite_eq_left ⟨hy, hy3⟩, zero_add, hh, Nat.cast_one]
    · have := hleaf hxy hy1
      have hh : halfBranch x ⟨e, hx⟩ = 1 := by lia
      rw [dite_eq_left ⟨hx, hx3⟩, dite_eq_right (by lia), add_zero, hh, Nat.cast_one]
    · have hh : halfBranch x ⟨e, hx⟩ + halfBranch y ⟨e, hy⟩ = r + 1 := by lia
      rw [dite_eq_left ⟨hx, hx3⟩, dite_eq_left ⟨hy, hy3⟩, ← Nat.cast_add, hh, Nat.cast_add,
        ZMod.natCast_self, zero_add, Nat.cast_one]

/-- The exponent of the variable on the arc `(c, i)`. -/
private noncomputable def arcExp (b : ∀ c : {v : W // G.degree v = 3},
    Fin 3 ≃ {e : G.edgeSet // c.val ∈ e.val}) (π : {v : W // G.degree v = 3} → Equiv.Perm (Fin 3))
    (a : {v : W // G.degree v = 3} × Fin 2) : ℤ :=
  ![(halfBranch a.1.val (b a.1 (π a.1 0)) : ℤ), -(halfBranch a.1.val (b a.1 (π a.1 2)) : ℤ)] a.2

/-- Modulo `r`, the exponents of the edges of `D` at the vertices of degree three add up to the
number of edges of `D`. -/
private lemma sum_halfBranch_mul_ite (hodd : ∀ x, G.degree x = 1 ∨ G.degree x = 3) {r : ℕ}
    (hr : 2 ≤ r)
    (hcard : Fintype.card W = 2 * r)
    (b : ∀ c : {v : W // G.degree v = 3}, Fin 3 ≃ {e : G.edgeSet // c.val ∈ e.val})
    (D : Finset G.edgeSet) :
    ∑ c : {v : W // G.degree v = 3},
      ∑ j, (halfBranch c.val (b c j) : ZMod r) * (if (b c j).val ∈ D then 1 else 0) = #D := by
  set x : {v : W // G.degree v = 3} → Fin 3 → ZMod r := fun c j ↦
    if (b c j).val ∈ D then 1 else 0 with hx
  change ∑ c, ∑ j, (halfBranch c.val (b c j) : ZMod r) * x c j = _
  set T : W → G.edgeSet → ZMod r := fun v e ↦
    if h : v ∈ e.val ∧ G.degree v = 3 then (halfBranch v ⟨e, h.1⟩ : ZMod r) else 0 with hT
  have hc (c : {v : W // G.degree v = 3}) :
      ∑ j, (halfBranch c.val (b c j) : ZMod r) * x c j = ∑ e ∈ D, T c.val e := by
    have hinc (e : {e : G.edgeSet // c.val ∈ e.val}) : T c.val e.val = halfBranch c.val e :=
      dite_eq_left ⟨e.property, c.property⟩
    have hzero (e : G.edgeSet) (he : c.val ∉ e.val) : T c.val e = 0 :=
      dite_eq_right fun h ↦ he h.1
    simp only [hx, mul_ite, mul_one, mul_zero]
    rw [Equiv.sum_comp (b c) fun e ↦ if e.val ∈ D then (halfBranch c.val e : ZMod r) else 0]
    simp only [← hinc]
    rw [← sum_subtype ({e | c.val ∈ e.val} : Finset G.edgeSet) (fun e ↦ by simp)
        fun e ↦ if e ∈ D then T c.val e else 0,
      sum_filter_of_ne fun e _ h ↦ not_imp_comm.1 (fun he ↦ by rw [hzero e he, ite_self]) h,
      sum_ite_mem, univ_inter]
  simp only [hc]
  rw [← sum_subtype ({v | G.degree v = 3} : Finset W) (fun v ↦ by simp) fun v ↦ ∑ e ∈ D, T v e,
    sum_filter_of_ne fun v _ h ↦ by_contra fun hv ↦
      h (sum_eq_zero fun e _ ↦ dite_eq_right fun h' ↦ hv h'.2), sum_comm,
    sum_congr rfl fun e _ ↦ hG.sum_halfBranch_edge hodd hr hcard e, sum_const, nsmul_one]

/-- Modulo `r`, the exponents on the arcs leaving a prefix add up to half the number of its odd
vertices. -/
private lemma cast_sum_arcExp (hodd : ∀ x, G.degree x = 1 ∨ G.degree x = 3) {r : ℕ}
    (hr : 2 ≤ r) (hcard : Fintype.card W = 2 * r)
    (b : ∀ c : {v : W // G.degree v = 3}, Fin 3 ≃ {e : G.edgeSet // c.val ∈ e.val})
    (π : {v : W // G.degree v = 3} → Equiv.Perm (Fin 3)) {D : Finset G.edgeSet}
    (hD : ∀ a, arcHead b π a ∈ D → arcTail b π a ∈ D) :
    ((∑ a with arcTail b π a ∈ D ∧ arcHead b π a ∉ D, arcExp b π a : ℤ) : ZMod r) =
      ((#(G.oddVertices D) / 2 : ℕ) : ZMod r) := by
  have hodd' (x : W) : Odd (G.degree x) := by rcases hodd x with h | h <;> rw [h] <;> decide
  set x : {v : W // G.degree v = 3} → Fin 3 → ZMod r := fun c j ↦
    if (b c j).val ∈ D then 1 else 0 with hx
  -- each vertex of degree three contributes its three edges, minus the middle one
  have hvertex (c : {v : W // G.degree v = 3}) : ∑ i : Fin 2,
      (arcExp b π (c, i) : ZMod r) * ((if arcTail b π (c, i) ∈ D then 1 else 0) -
        if arcHead b π (c, i) ∈ D then 1 else 0) =
      (∑ j, (halfBranch c.val (b c j) : ZMod r) * x c j) - x c (π c 1) := by
    have h3 := congrArg (Nat.cast : ℕ → ZMod r) (hG.sum_halfBranch hodd' hcard (b c))
    rw [← Equiv.sum_comp (π c), Nat.cast_sum, Fin.sum_univ_three, Nat.cast_add,
      ZMod.natCast_self, zero_add, Nat.cast_one] at h3
    rw [← Equiv.sum_comp (π c) fun j ↦ (halfBranch c.val (b c j) : ZMod r) * x c j,
      Fin.sum_univ_two, Fin.sum_univ_three]
    change ((halfBranch c.val (b c (π c 0)) : ℤ) : ZMod r) * (x c (π c 0) - x c (π c 1)) +
      ((-(halfBranch c.val (b c (π c 2)) : ℤ) : ℤ) : ZMod r) * (x c (π c 1) - x c (π c 2)) = _
    push_cast
    linear_combination (-x c (π c 1)) * h3
  have hmid : ∑ c, x c (π c 1) =
      (#{c : {v : W // G.degree v = 3} | (b c (π c 1)).val ∈ D} : ZMod r) := by
    rw [card_filter, Nat.cast_sum]
    exact sum_congr rfl fun c _ ↦ by simp [hx]
  have hcount := card_oddVertices_eq b π hodd hD
  have hhalf : #(G.oddVertices D) / 2 +
      #{c : {v : W // G.degree v = 3} | (b c (π c 1)).val ∈ D} = #D := by lia
  have hcut : (∑ a with arcTail b π a ∈ D ∧ arcHead b π a ∉ D, arcExp b π a) =
      ∑ a, arcExp b π a * ((if arcTail b π a ∈ D then 1 else 0) -
        if arcHead b π a ∈ D then 1 else 0) := by
    rw [sum_filter]
    refine sum_congr rfl fun a _ ↦ ?_
    have := hD a
    by_cases h1 : arcTail b π a ∈ D <;> by_cases h2 : arcHead b π a ∈ D <;> simp_all
  have h := congrArg (Nat.cast : ℕ → ZMod r) hhalf
  rw [Nat.cast_add] at h
  rw [hcut]
  push_cast
  rw [Fintype.sum_prod_type, sum_congr rfl fun c _ ↦ hvertex c, sum_sub_distrib,
    hG.sum_halfBranch_mul_ite hodd hr hcard b D, hmid]
  linear_combination -h

omit hG in
open scoped Classical in
/-- The sum over all weak orders of the edges splits over the orders at the vertices of degree
three. -/
private lemma treeAmplitude_eq_sum {K : Type*} [CommSemiring K] {ℓ : G.edgeSet → ℕ}
    (hℓ : Function.Injective ℓ)
    (b : ∀ c : {v : W // G.degree v = 3}, Fin 3 ≃ {e : G.edgeSet // c.val ∈ e.val})
    (φ : Finset G.edgeSet → K) :
    weakOrderSum (A := Empty) Empty.elim Empty.elim (∅ : Set Empty) φ univ =
      ∑ π : {v : W // G.degree v = 3} → Equiv.Perm (Fin 3),
        weakOrderSum (arcTail b π) (arcHead b π) {a | ℓ (arcHead b π a) < ℓ (arcTail b π a)}
          φ univ := by
  classical
  refine weakOrderSum_eq_sum_of_existsUnique _ _ _ _ _ _ _ _ (fun π L hL _ ↦ ?_) fun L hL _ ↦ ?_
  · exact (compatible_iff_countP _ _ _ (fun _ _ ↦ mem_univ _) hL).2 fun a ↦ a.elim
  -- an edge comes earlier if it lies in more prefixes, or in as many and has a smaller label
  set key : G.edgeSet → ℕᵒᵈ ×ₗ ℕ := fun e ↦
    toLex (OrderDual.toDual (L.countP (e ∈ ·)), ℓ e) with hkey
  have hinj : Function.Injective key := fun e f h ↦ hℓ (congrArg (fun p ↦ (ofLex p).2) h)
  have hiff (π : {v : W // G.degree v = 3} → Equiv.Perm (Fin 3)) :
      Compatible (arcTail b π) (arcHead b π)
        {a | ℓ (arcHead b π a) < ℓ (arcTail b π a)} univ L ↔
        ∀ c, StrictMono ((key ∘ fun j ↦ (b c j).val) ∘ π c) := by
    rw [compatible_iff_countP _ _ _ (fun _ _ ↦ mem_univ _) hL]
    have harc (a) : (L.countP (arcHead b π a ∈ ·) +
          (if a ∈ {a | ℓ (arcHead b π a) < ℓ (arcTail b π a)} then 1 else 0) ≤
          L.countP (arcTail b π a ∈ ·)) ↔ key (arcTail b π a) < key (arcHead b π a) := by
      have hne : arcTail b π a ≠ arcHead b π a := fun h ↦
        a.2.castSucc_lt_succ.ne ((π a.1).injective ((b a.1).injective (Subtype.ext h)))
      simp only [hkey, Prod.Lex.toLex_lt_toLex, OrderDual.toDual_lt_toDual,
        OrderDual.toDual_inj, Set.mem_ofPred_eq]
      rcases lt_or_gt_of_ne (hℓ.ne hne) with h | h
      · simp only [h, h.not_gt, ite_false, add_zero, and_true]
        lia
      · simp only [h, h.not_gt, ite_true, and_false, or_false]
        lia
    simp only [mem_univ, forall_const, harc, Prod.forall, Fin.strictMono_iff_lt_succ]
    rfl
  have hinj' (c : {v : W // G.degree v = 3}) : Function.Injective (key ∘ fun j ↦ (b c j).val) :=
    hinj.comp (Subtype.val_injective.comp (b c).injective)
  refine ⟨fun c ↦ Tuple.sort (key ∘ fun j ↦ (b c j).val), (hiff _).2 fun c ↦ ?_,
    fun π hπ ↦ funext fun c ↦ ?_⟩
  · exact (Tuple.monotone_sort _).strictMono_of_injective ((hinj' c).comp (Equiv.injective _))
  · have h := Tuple.unique_monotone ((hiff π).1 hπ c).monotone
      (Tuple.monotone_sort (key ∘ fun j ↦ (b c j).val))
    exact Equiv.ext fun j ↦ hinj' c (congrFun h j)

open scoped Classical in
/-- For one choice of the orders at the vertices, the sum over the weak orders factorizes over the
arcs, hence over the vertices of degree three. -/
private lemma weakOrderSum_arcs_eq {ℓ : G.edgeSet → ℕ}
    (b : ∀ c : {v : W // G.degree v = 3}, Fin 3 ≃ {e : G.edgeSet // c.val ∈ e.val})
    (hodd : ∀ x, G.degree x = 1 ∨ G.degree x = 3) {r : ℕ} (hr : 2 ≤ r)
    (hcard : Fintype.card W = 2 * r) {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ r)
    (π : {v : W // G.degree v = 3} → Equiv.Perm (Fin 3)) :
    weakOrderSum (arcTail b π) (arcHead b π) {a | ℓ (arcHead b π a) < ℓ (arcTail b π a)}
        (fun D ↦ ζ ^ (#(G.oddVertices D) / 2) * (1 - ζ ^ (#(G.oddVertices D) / 2))⁻¹) univ =
      ∏ a, (ζ ^ arcExp b π a) ^ (if ℓ (arcHead b π a) < ℓ (arcTail b π a) then 1 else 0) *
        (1 - ζ ^ arcExp b π a)⁻¹ := by
  classical
  have hodd' (x : W) : Odd (G.degree x) := by rcases hodd x with h | h <;> rw [h] <;> decide
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by lia)
  have hpow {n : ℕ} (hn : 0 < n) (hnr : n < r) : 1 - ζ ^ n ≠ 0 :=
    sub_ne_zero.2 (hζ.pow_ne_one_of_pos_of_lt hn.ne' hnr).symm
  have hu (a) : 1 - ζ ^ arcExp b π a ≠ 0 := by
    obtain ⟨c, i⟩ := a
    have h := hG.halfBranch_pos_lt hodd' hcard (b c)
    fin_cases i
    · simpa [arcExp] using hpow (h (π c 0)).1 (h (π c 0)).2
    · simp only [arcExp, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, zpow_neg,
        zpow_natCast]
      refine sub_ne_zero.2 fun h' ↦ hpow (h (π c 2)).1 (h (π c 2)).2 ?_
      rw [eq_comm, inv_eq_one] at h'
      rw [h', sub_self]
  have hconst := hG.const_of_arcs b π hodd
  have : Nonempty G.edgeSet := Fintype.card_pos_iff.1 (by have := hG.card_arcs_add_one hodd; lia)
  have hw (D : Finset G.edgeSet) (hD : D ⊂ univ) (hne : D.Nonempty)
      (hideal : ∀ a, arcHead b π a ∈ D → arcTail b π a ∈ D) :
      ζ ^ (#(G.oddVertices D) / 2) =
        cutProd (arcTail b π) (arcHead b π) (fun a ↦ ζ ^ arcExp b π a) D ∧
        1 - ζ ^ (#(G.oddVertices D) / 2) ≠ 0 := by
    have heven := even_card_oddVertices D
    have hpos := (hG.oddVertices_nonempty hne).card_pos
    have hlt := (card_lt_iff_ne_univ _).2 (hG.oddVertices_ne_univ hodd' hD.ne)
    rw [even_iff_two_dvd] at heven
    refine ⟨?_, hpow (by lia) (by lia)⟩
    have hcut := hG.cast_sum_arcExp hodd hr hcard b π hideal
    rw [← Int.cast_natCast (R := ZMod r) (#(G.oddVertices D) / 2),
      ZMod.intCast_eq_intCast_iff_dvd_sub] at hcut
    have hz (t : Finset ({v : W // G.degree v = 3} × Fin 2)) :
        ∏ a ∈ t, ζ ^ arcExp b π a = ζ ^ ∑ a ∈ t, arcExp b π a := by
      induction t using Finset.cons_induction <;> simp [zpow_add₀ hζ0, *]
    rw [cutProd_def, hz, ← zpow_natCast, ← add_sub_cancel
      (∑ a with arcTail b π a ∈ D ∧ arcHead b π a ∉ D, arcExp b π a)
      ((#(G.oddVertices D) / 2 : ℕ) : ℤ), zpow_add₀ hζ0, (hζ.zpow_eq_one_iff_dvd _).2 hcut,
      mul_one]
  rw [weakOrderSum_congr (ψ := fun D ↦ cutProd (arcTail b π) (arcHead b π)
      (fun a ↦ ζ ^ arcExp b π a) D * (1 - cutProd (arcTail b π) (arcHead b π)
      (fun a ↦ ζ ^ arcExp b π a) D)⁻¹) _ _ _ _ fun D hD hne hideal ↦ by
    rw [← (hw D hD hne hideal).1]]
  exact weakOrderSum_univ_eq_prod
    (exists_sub_eq_of_card_add_one (hG.card_arcs_add_one hodd) hconst) hconst _ _ _
    (fun a ↦ inv_mul_cancel₀ (hu a)) fun D hD hne hideal ↦ by
    rw [← (hw D hD hne hideal).1]
    exact inv_mul_cancel₀ (hw D hD hne hideal).2

omit [DecidableEq W] in
/-- The sum over the six orders at a vertex of degree three. -/
private lemma sum_perm_vertex {ℓ : G.edgeSet → ℕ} (hodd : ∀ x, Odd (G.degree x)) {r : ℕ}
    (hr : 2 ≤ r) (hcard : Fintype.card W = 2 * r) {K : Type*} [Field K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ r) {v : W} (o : Fin 3 ≃ {e : G.edgeSet // v ∈ e.val})
    (ho : StrictMono fun j ↦ ℓ (o j).val) :
    ∑ σ : Equiv.Perm (Fin 3), ∏ i : Fin 2,
      (ζ ^ ![(halfBranch v (o (σ 0)) : ℤ), -(halfBranch v (o (σ 2)) : ℤ)] i) ^
        (if ℓ (o (σ i.succ)).val < ℓ (o (σ i.castSucc)).val then 1 else 0) *
      (1 - ζ ^ ![(halfBranch v (o (σ 0)) : ℤ), -(halfBranch v (o (σ 2)) : ℤ)] i)⁻¹ =
    -2 * (1 - ζ) *
      (∏ w ∈ G.neighborFinset v, (1 - ζ ^ ((#(G.branch w v) + 1) / 2)))⁻¹ := by
  classical
  set a : Fin 3 → K := fun j ↦ ζ ^ halfBranch v (o j) with ha
  have h := hG.halfBranch_pos_lt hodd hcard o
  have ha1 (j) : a j ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (h j).1.ne' (h j).2
  have ha0 (j) : a j ≠ 0 := pow_ne_zero _ (hζ.ne_zero (by lia))
  have hprod : a 0 * a 1 * a 2 = ζ := by
    have := hG.sum_halfBranch hodd hcard o
    rw [Fin.sum_univ_three] at this
    rw [ha, ← pow_add, ← pow_add, this, pow_succ, hζ.pow_eq_one, one_mul]
  have hden : ∏ j, (1 - a j) = ∏ w ∈ G.neighborFinset v,
      (1 - ζ ^ ((#(G.branch w v) + 1) / 2)) := by
    rw [← map_other_eq_neighborFinset o, prod_map]
    rfl
  rw [← hden]
  conv_rhs => rw [← hprod]
  rw [← sum_perm_fin_three_eq a ha1 ha0]
  refine sum_congr rfl fun σ _ ↦ ?_
  have hlt (i j : Fin 3) : ℓ (o (σ i)).val < ℓ (o (σ j)).val ↔ σ i < σ j := ho.lt_iff_lt
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    zpow_natCast, zpow_neg, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one,
    Fin.succ_one_eq_two, hlt, ha]

/-- **The amplitude of a tree with odd degrees** (Li, Li, Qi and Sun, Lemma A.6). On a tree with
`2 r` vertices, all of degree one or three, the amplitude at a primitive `r`-th root of unity is a
product over the vertices of degree three. -/
theorem treeAmplitude_eq_prod (hodd : ∀ x, G.degree x = 1 ∨ G.degree x = 3) {r : ℕ} (hr : 2 ≤ r)
    (hcard : Fintype.card W = 2 * r) {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ r) :
    G.treeAmplitude ζ = ∏ v : {v : W // G.degree v = 3}, -2 * (1 - ζ) *
      (∏ w ∈ G.neighborFinset v.val, (1 - ζ ^ ((#(G.branch w v.val) + 1) / 2)))⁻¹ := by
  classical
  set ℓ : G.edgeSet → ℕ := fun e ↦ (Fintype.equivFin G.edgeSet e : ℕ) with hℓ
  have hinj : Function.Injective ℓ := Fin.val_injective.comp (Equiv.injective _)
  have hodd' (x : W) : Odd (G.degree x) := by rcases hodd x with h | h <;> rw [h] <;> decide
  have h3 (c : {v : W // G.degree v = 3}) : Fintype.card {e : G.edgeSet // c.val ∈ e.val} = 3 := by
    rw [Fintype.card_subtype, card_incident, c.property]
  -- enumerate the edges at each vertex by increasing label
  have henum (c : {v : W // G.degree v = 3}) :
      ∃ o : Fin 3 ≃ {e : G.edgeSet // c.val ∈ e.val}, StrictMono fun j ↦ ℓ (o j).val := by
    set f := (Fintype.equivFinOfCardEq (h3 c)).symm
    refine ⟨(Tuple.sort fun j ↦ ℓ (f j).val).trans f, ?_⟩
    exact (Tuple.monotone_sort fun j ↦ ℓ (f j).val).strictMono_of_injective
      ((hinj.comp (Subtype.val_injective.comp f.injective)).comp (Equiv.injective _))
  choose b hb using henum
  set φ : Finset G.edgeSet → K := fun D ↦
    ζ ^ (#(G.oddVertices D) / 2) * (1 - ζ ^ (#(G.oddVertices D) / 2))⁻¹ with hφ
  have hsplit := treeAmplitude_eq_sum hinj b φ
  have hprod (π : {v : W // G.degree v = 3} → Equiv.Perm (Fin 3)) :=
    hG.weakOrderSum_arcs_eq (ℓ := ℓ) b hodd hr hcard hζ π
  have hvertex (c : {v : W // G.degree v = 3}) :=
    hG.sum_perm_vertex hodd' hr hcard hζ (b c) (hb c)
  refine Eq.trans ?_ (prod_congr rfl fun c _ ↦ hvertex c)
  rw [treeAmplitude, hsplit, Fintype.prod_sum]
  refine sum_congr rfl fun π _ ↦ (hprod π).trans ?_
  rw [Fintype.prod_prod_type]
  rfl

omit hG [Fintype W] [DecidableEq W] [DecidableRel G.Adj] in
private lemma one_sub_cexp (θ : ℝ) : (1 : ℂ) - Complex.exp (2 * θ * Complex.I) =
    -2 * Complex.I * Real.sin θ * Complex.exp (θ * Complex.I) := by
  have h : -2 * Complex.I * Real.sin θ = Complex.exp (-θ * Complex.I) -
      Complex.exp (θ * Complex.I) := by
    rw [Complex.ofReal_sin, show ∀ z : ℂ, -2 * Complex.I * z = -(Complex.I * (2 * z)) by
      intro z; ring, Complex.two_sin, show ∀ z : ℂ, -(Complex.I * (z * Complex.I)) =
        -(Complex.I * Complex.I) * z by intro z; ring, Complex.I_mul_I, neg_neg, one_mul]
  rw [h, sub_mul, ← Complex.exp_add, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero,
    two_mul, add_mul]

omit [DecidableEq W] in
/-- The factor of a vertex of degree three at `exp (2 π i / r)` is a negative real number. -/
private lemma vertex_factor_exp (hodd : ∀ x, Odd (G.degree x)) {r : ℕ} (hr : 2 ≤ r)
    (hcard : Fintype.card W = 2 * r) {v : W} (o : Fin 3 ≃ {e : G.edgeSet // v ∈ e.val}) :
    ∃ c : ℝ, 0 < c ∧ -2 * (1 - Complex.exp (2 * Real.pi * Complex.I / r)) *
      (∏ w ∈ G.neighborFinset v,
        (1 - Complex.exp (2 * Real.pi * Complex.I / r) ^ ((#(G.branch w v) + 1) / 2)))⁻¹ =
      -(c : ℂ) := by
  classical
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by lia)
  have hsin (k : ℕ) (h0 : 0 < k) (hk : k < r) : 0 < Real.sin (Real.pi * k / r) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ hr0]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hk) Real.pi_pos
  have hfac (k : ℕ) : (1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I / r) ^ k =
      -2 * Complex.I * Real.sin (Real.pi * k / r) *
        Complex.exp ((Real.pi * k / r : ℝ) * Complex.I) := by
    rw [← one_sub_cexp, ← Complex.exp_natCast_mul]
    push_cast
    ring_nf
  set t : Fin 3 → ℕ := fun j ↦ halfBranch v (o j) with ht
  have hden : ∏ w ∈ G.neighborFinset v,
      (1 - Complex.exp (2 * Real.pi * Complex.I / r) ^ ((#(G.branch w v) + 1) / 2)) =
      ∏ j, (1 - Complex.exp (2 * Real.pi * Complex.I / r) ^ t j) := by
    rw [← map_other_eq_neighborFinset o, prod_map]
    rfl
  have hexp : ∏ j, Complex.exp ((Real.pi * t j / r : ℝ) * Complex.I) =
      -Complex.exp ((Real.pi * (1 : ℕ) / r : ℝ) * Complex.I) := by
    have hsum : (t 0 : ℂ) + t 1 + t 2 = r + 1 := by
      have := hG.sum_halfBranch hodd hcard o
      rw [Fin.sum_univ_three] at this
      exact_mod_cast this
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    rw [← Complex.exp_sum, Fin.sum_univ_three, ← Complex.exp_add_pi_mul_I]
    congr 1
    push_cast
    field_simp
    linear_combination hsum
  have ht' (j) : 0 < Real.sin (Real.pi * t j / r) :=
    hsin _ (hG.halfBranch_pos_lt hodd hcard o j).1 (hG.halfBranch_pos_lt hodd hcard o j).2
  have h1 := hsin 1 one_pos (by lia)
  refine ⟨Real.sin (Real.pi * (1 : ℕ) / r) / (2 * ∏ j, Real.sin (Real.pi * t j / r)),
    div_pos h1 (mul_pos two_pos (prod_pos fun j _ ↦ ht' j)), ?_⟩
  have h0 : (∏ j, (Real.sin (Real.pi * t j / r) : ℂ)) ≠ 0 :=
    prod_ne_zero_iff.2 fun j _ ↦ by exact_mod_cast (ht' j).ne'
  have hf1 := hfac 1
  rw [pow_one] at hf1
  rw [hden, hf1]
  simp only [hfac, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, hexp]
  push_cast at h0 ⊢
  field_simp
  rw [Complex.I_sq]
  ring

/-- **The sign of the tree amplitudes** (Li, Li, Qi and Sun, equation (A.6)): at
`exp (2 π i / r)` the amplitude of a tree with `2 r` vertices, all of degree one or three, is a
nonzero real number of sign `(-1) ^ (r - 1)`. -/
theorem exists_pos_treeAmplitude_exp (hodd : ∀ x, G.degree x = 1 ∨ G.degree x = 3) {r : ℕ}
    (hr : 2 ≤ r) (hcard : Fintype.card W = 2 * r) :
    ∃ c : ℝ, 0 < c ∧ G.treeAmplitude (Complex.exp (2 * Real.pi * Complex.I / r)) =
      (-1) ^ (r - 1) * (c : ℂ) := by
  classical
  have hodd' (x : W) : Odd (G.degree x) := by rcases hodd x with h | h <;> rw [h] <;> decide
  have hn : Fintype.card {v : W // G.degree v = 3} = r - 1 := by
    have h := card_cubic (G := G) hodd
    have h' := hG.card_edgeFinset
    lia
  have h3 (c : {v : W // G.degree v = 3}) : Fintype.card {e : G.edgeSet // c.val ∈ e.val} = 3 := by
    rw [Fintype.card_subtype, card_incident, c.property]
  choose f hf0 hf using fun c : {v : W // G.degree v = 3} ↦
    hG.vertex_factor_exp hodd' hr hcard (Fintype.equivFinOfCardEq (h3 c)).symm
  refine ⟨∏ c, f c, prod_pos fun c _ ↦ hf0 c, ?_⟩
  rw [hG.treeAmplitude_eq_prod hodd hr hcard (Complex.isPrimitiveRoot_exp r (by lia))]
  simp only [hf, prod_neg, card_univ, hn, Complex.ofReal_prod]

end IsTree

end SimpleGraph
