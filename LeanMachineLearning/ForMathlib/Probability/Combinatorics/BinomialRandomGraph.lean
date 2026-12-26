/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.InvNat
public import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.SumEdgeFinset
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.EqOffSet
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormSubLe
public import LeanMachineLearning.ForMathlib.Probability.Combinatorics.LocallyTreeLike
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Binomial
public import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePiCompInjective
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic

/-!
# Degrees and local structure of the binomial random graph

Facts about `G(V, p)` (`SimpleGraph.binomialRandom`), used for the cavity method on sparse random
graphs (Krzakala–Zdeborová, Section 4.3.1).

## Main results

* `SimpleGraph.map_mem_edgeSet_binomialRandom`: distinct pairs of vertices are joined
  independently;
* `SimpleGraph.map_adj_comap_binomialRandom`: the edges from a set of roots to the rest and the
  graph on the rest are independent;
* `SimpleGraph.binomialRandom_real_edist_le`: two given vertices are rarely close, so that in the
  sparse regime their distance tends to infinity in probability
  (`SimpleGraph.tendsto_binomialRandom_real_edist_le`);
* `ProbabilityTheory.map_inter_setBernoulli`: the trace of a Bernoulli random set on a set `s`
  is a Bernoulli random set;
* `SimpleGraph.binomialRandom_real_edgeSet_superset`: a given set of `k` edges is present with
  probability `p ^ k`;
* `SimpleGraph.integral_ncard_edgeSet_binomialRandom`: the expected number of edges;
* `SimpleGraph.map_degree_binomialRandom_singleton` and
  `SimpleGraph.tendsto_map_degree_binomialRandom`: the degree of a vertex is binomial, and
  Poisson in the limit `|V| p → c`;
* `SimpleGraph.tendsto_binomialRandom_not_isTree_ball`: if `|V| p` stays bounded, the ball of a
  fixed radius around a vertex is a tree with probability tending to `1`.
-/

@[expose] public section

open MeasureTheory Filter unitInterval Finset Function
open scoped Topology ENNReal

namespace ProbabilityTheory

variable {ι : Type*}

/-- **The trace of a Bernoulli random set** on `s` is a Bernoulli random set on `u ∩ s`. -/
theorem map_inter_setBernoulli (u s : Set ι) (p : I) :
    (setBer(u, p)).map (· ∩ s) = setBer(u ∩ s, p) := by
  have hm : Measurable fun q : ι → Prop => fun i => q i ∧ i ∈ s :=
    .of_eval fun i =>
      (Measurable.of_discrete (f := fun P : Prop => P ∧ i ∈ s)).comp (measurable_pi_apply i)
  have hof : Measurable fun q : ι → Prop => {i | q i} := MeasurableEquiv.setOfPred.measurable
  have hint : Measurable fun t : Set ι => t ∩ s :=
    measurable_inter.comp (measurable_id.prodMk measurable_const)
  have hcomp : (fun t : Set ι => t ∩ s) ∘ (fun q : ι → Prop => {i | q i}) =
      (fun q : ι → Prop => {i | q i}) ∘ fun q i => q i ∧ i ∈ s := rfl
  simp only [setBernoulli_eq_map]
  rw [Measure.map_map hint hof, hcomp, ← Measure.map_map hof hm,
    Measure.infinitePi_map_pi _ (f := fun i (P : Prop) => P ∧ i ∈ s) fun i => .of_discrete]
  congr 2
  funext i
  rw [map_bernoulliMeasure' _ _ .of_discrete]
  simp [Set.mem_inter_iff]

end ProbabilityTheory

namespace SimpleGraph

open ProbabilityTheory

variable {V : Type*}

/-- A given finite set of edges is present in the random graph with probability `p ^ |E|`. -/
theorem binomialRandom_real_edgeSet_superset [Countable V] {p : I} {E : Finset (Sym2 V)}
    (hE : (E : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ) :
    G(V, p).real {G | (E : Set (Sym2 V)) ⊆ G.edgeSet} = (p : ℝ) ^ #E := by
  classical
  simpa using binomialRandom_real_setOf_subset_and_disjoint_edgeSet p (B := ∅) hE (by simp)
    (disjoint_empty_right _)

variable [Finite V] {p : I}

/-- **The expected number of edges** of `G(V, p)` is `p` times the number of pairs. -/
theorem integral_ncard_edgeSet_binomialRandom :
    ∫ G, (G.edgeSet.ncard : ℝ) ∂G(V, p) = (Nat.card V).choose 2 * (p : ℝ) := by
  classical
  have := Fintype.ofFinite V
  set P : Finset (Sym2 V) := univ.filter fun e => ¬e.IsDiag with hP
  have hcount : ∀ G : SimpleGraph V, (G.edgeSet.ncard : ℝ) =
      ∑ e ∈ P, {G : SimpleGraph V | e ∈ G.edgeSet}.indicator (fun _ => (1 : ℝ)) G := fun G => by
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, sum_boole]
    rw [← Set.ncard_coe_finset]
    congr 2
    ext e
    simp only [coe_filter, hP, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨G.not_isDiag_of_mem_edgeSet h, h⟩, fun h => h.2⟩
  have hprob : ∀ e ∈ P, G(V, p).real {G | e ∈ G.edgeSet} = p := fun e he => by
    simpa using binomialRandom_real_edgeSet_superset (p := p) (E := {e}) (by simpa [hP] using he)
  have hPcard : #P = (Nat.card V).choose 2 := by
    rw [Nat.card_eq_fintype_card, ← Sym2.card_subtype_not_diag, Fintype.card_subtype]
  have hmeas : ∀ s : Set (SimpleGraph V), MeasurableSet s := fun s => (Set.toFinite s).measurableSet
  simp only [hcount]
  rw [integral_finsetSum _ fun e _ => .of_finite]
  simp only [integral_indicator_const _ (hmeas _), smul_eq_mul, mul_one]
  rw [sum_congr rfl hprob, sum_const, hPcard, nsmul_eq_mul]

/-- **The degree of a vertex of `G(V, p)` is binomial** of parameters `|V| - 1` and `p`. -/
theorem map_degree_binomialRandom_singleton (v : V) (k : ℕ) :
    (G(V, p).map fun G => (G.neighborSet v).ncard) {k} =
      ENNReal.ofReal ((Nat.card V - 1).choose k * (p : ℝ) ^ k *
        (1 - p) ^ (Nat.card V - 1 - k)) := by
  classical
  have := Fintype.ofFinite V
  set s := (⊤ : SimpleGraph V).incidenceSet v with hs
  have hcard : ∀ G : SimpleGraph V, (G.neighborSet v).ncard = (G.incidenceSet v).ncard :=
    fun G => (Set.ncard_congr' (G.incidenceSetEquivNeighborSet v)).symm
  have hsn : s.ncard = Nat.card V - 1 := by
    have : (⊤ : SimpleGraph V).neighborSet v = {v}ᶜ := by
      ext w
      simp [eq_comm]
    rw [hs, ← hcard, this]
    exact (Set.ncard_compl _).trans (by rw [Set.ncard_singleton])
  have hinc : ∀ G : SimpleGraph V, G.incidenceSet v = G.edgeSet ∩ s := fun G => by
    ext e
    simp only [incidenceSet, hs, Set.mem_ofPred_eq, Set.mem_inter_iff, edgeSet_top,
      Set.mem_compl_iff]
    exact ⟨fun h => ⟨h.1, G.not_isDiag_of_mem_edgeSet h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have hlaw : (G(V, p).map fun G => (G.neighborSet v).ncard) =
      (setBer(s, p)).map Set.ncard := by
    have hu : (Sym2.diagSetᶜ : Set (Sym2 V)) ∩ s = s := by
      refine Set.inter_eq_right.2 fun e he => ?_
      exact (⊤ : SimpleGraph V).edgeSet_subset_compl_diagSet he.1
    have hfun : (fun G : SimpleGraph V => (G.neighborSet v).ncard) =
        (Set.ncard ∘ (· ∩ s)) ∘ edgeSet := funext fun G => by rw [hcard, hinc]; rfl
    rw [hfun, ← Measure.map_map .of_discrete measurable_edgeSet, binomialRandom_map_edgeSet,
      ← Measure.map_map .of_discrete .of_discrete]
    congr 1
    conv_rhs => rw [← hu, ← map_inter_setBernoulli]
  rw [hlaw, map_ncard_setBernoulli_singleton (Set.toFinite s), hsn]

/-- The probability that the ball of radius `ℓ` around `v` is not a tree, bounded by the expected
number of small dense subgraphs through `v`. -/
theorem binomialRandom_real_not_isTree_ball_le (v : V) (ℓ : ℕ) :
    G(V, p).real {G | ¬(G.induce {w | G.edist v w ≤ ℓ}).IsTree} ≤
      ∑ j ∈ range (2 * ℓ + 1),
        (Nat.card V - 1).choose j * (((j + 1).choose 2).choose (j + 1) * (p : ℝ) ^ (j + 1)) := by
  exact measureReal_not_isTree_ball_le _ id v ℓ p.property.1 fun E hE _ =>
    (binomialRandom_real_edgeSet_superset hE).le

section Sparse

variable {ι : Type*} {l : Filter ι} {V : ι → Type*} [∀ i, Finite (V i)] {p : ι → I} {c : ℝ}

/-- If `N i → ∞` and `N i p i` stays bounded, then `p i → 0`. -/
private theorem tendsto_zero_of_natCast_mul_le {N : ι → ℕ} (hN : Tendsto N l atTop)
    (hp : ∀ᶠ i in l, N i * (p i : ℝ) ≤ c) : Tendsto (fun i => (p i : ℝ)) l (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun i => (p i).property.1) ?_
    ((tendsto_const_div_atTop_nhds_zero_nat c).comp hN)
  filter_upwards [hp, hN.eventually_gt_atTop 0] with i hi hi0
  exact (le_div_iff₀ (Nat.cast_pos.2 hi0)).2 ((mul_comm _ _).trans_le hi)

/-- **Poisson degrees**: along any filter, if `|V i| → ∞` and `|V i| p i → c`, the probability that
a vertex of `G(V i, p i)` has degree `k` tends to `e^{-c} c^k / k!`. -/
theorem tendsto_map_degree_binomialRandom (hV : Tendsto (fun i => Nat.card (V i)) l atTop)
    (hp : Tendsto (fun i => Nat.card (V i) * (p i : ℝ)) l (𝓝 c)) (v : ∀ i, V i) (k : ℕ) :
    Tendsto (fun i => (G(V i, p i).map fun G => (G.neighborSet (v i)).ncard).real {k}) l
      (𝓝 (Real.exp (-c) * c ^ k / k.factorial)) := by
  have hp0 := tendsto_zero_of_natCast_mul_le hV (hp.eventually_le_const (lt_add_one c))
  have hp' : Tendsto (fun i => ((Nat.card (V i) - 1 : ℕ) : ℝ) * p i) l (𝓝 c) := by
    refine (sub_zero c ▸ hp.sub hp0).congr' ?_
    filter_upwards [hV.eventually_ge_atTop 1] with i hi
    rw [Nat.cast_sub hi, Nat.cast_one, sub_one_mul]
  refine (tendsto_choose_mul_pow_of_tendsto_natCast_mul ((tendsto_sub_atTop_nat 1).comp hV) hp'
    k).congr fun i => ?_
  have h0 : 0 ≤ (p i : ℝ) := (p i).property.1
  have h1 : 0 ≤ 1 - (p i : ℝ) := sub_nonneg.2 (p i).property.2
  rw [measureReal_def, map_degree_binomialRandom_singleton, ENNReal.toReal_ofReal (by positivity)]
  rfl

/-- **Sparse random graphs are locally tree-like** (Krzakala--Zdeborová, Section 4.3.1): along any
filter, if `|V i| → ∞` and `|V i| p i` stays bounded, then in `G(V i, p i)` the ball of radius `ℓ`
around a vertex is a tree with probability tending to `1`. -/
theorem tendsto_binomialRandom_not_isTree_ball (hV : Tendsto (fun i => Nat.card (V i)) l atTop)
    (hp : ∀ᶠ i in l, Nat.card (V i) * (p i : ℝ) ≤ c) (v : ∀ i, V i) (ℓ : ℕ) :
    Tendsto (fun i => G(V i, p i).real {G | ¬(G.induce {w | G.edist (v i) w ≤ ℓ}).IsTree}) l
      (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have h := eventually_forall_measureReal_not_isTree_ball_lt (fun i => G(V i, p i))
    (fun _ => id) ℓ (.of_forall fun i => (p i).property.1) (tendsto_zero_of_natCast_mul_le hV hp)
    hp (.of_forall fun i E hE _ => (binomialRandom_real_edgeSet_superset hE).le) hε
  filter_upwards [h] with i hi
  rw [Real.dist_0_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact hi (v i)

end Sparse

section Independence

omit [Finite V] in
/-- **The edges of `G(V, p)` are independent**: the presence of distinct pairs of vertices is an
i.i.d. Bernoulli family. -/
theorem map_mem_edgeSet_binomialRandom [Countable V] {κ : Type*} {f : κ → Sym2 V}
    (hf : Injective f) (hd : ∀ k, ¬(f k).IsDiag) :
    G(V, p).map (fun G k => f k ∈ G.edgeSet) =
      Measure.infinitePi fun _ : κ => Ber(True, False, p) := by
  have hr : Measurable fun (q : Sym2 V → Prop) (k : κ) => q (f k) :=
    .of_eval fun k => measurable_pi_apply (f k)
  have hcomp : (fun (G : SimpleGraph V) (k : κ) => f k ∈ G.edgeSet) =
      (fun (q : Sym2 V → Prop) k => q (f k)) ∘ fun G e => e ∈ G.edgeSet := rfl
  rw [hcomp, ← Measure.map_map hr measurable_mem_edgeSet, binomialRandom_map_mem_edgeSet,
    Measure.map_infinitePi_infinitePi_of_inj hf]
  refine congrArg Measure.infinitePi (funext fun k => ?_)
  rw [eq_true (hd k)]

/-- **The edges from a set of roots are independent of the graph on the other vertices.** -/
theorem map_adj_comap_binomialRandom {α β : Type*} [Finite α] [Finite β] :
    G(α ⊕ β, p).map (fun G => (fun ab : α × β => G.Adj (.inl ab.1) (.inr ab.2),
        G.comap Sum.inr)) =
      (Measure.infinitePi fun _ : α × β => Ber(True, False, p)).prod G(β, p) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  classical
  set build : ({e : Sym2 β // ¬e.IsDiag} → Prop) → SimpleGraph β :=
    fun q => fromEdgeSet {e | ∃ h : ¬e.IsDiag, q ⟨e, h⟩} with hbuild
  have hb : Measurable build := measurable_of_countable _
  have hbuildG : ∀ G : SimpleGraph β, build (fun e => e.val ∈ G.edgeSet) = G := fun G => by
    ext a b
    simp only [hbuild, fromEdgeSet_adj, Set.mem_ofPred_eq, Sym2.mk_isDiag_iff, mem_edgeSet]
    exact ⟨fun h => h.1.2, fun h => ⟨⟨h.ne, h⟩, h.ne⟩⟩
  have hβ : (Measure.infinitePi fun _ : {e : Sym2 β // ¬e.IsDiag} => Ber(True, False, p)).map
      build = G(β, p) := by
    rw [← map_mem_edgeSet_binomialRandom (V := β) (f := fun e : {e : Sym2 β // ¬e.IsDiag} => e.val)
      Subtype.val_injective fun e => e.property,
      Measure.map_map hb (.of_eval fun _ => measurable_of_countable _)]
    exact (congrArg (fun F => Measure.map F G(β, p)) (funext hbuildG)).trans Measure.map_id
  set f : (α × β) ⊕ {e : Sym2 β // ¬e.IsDiag} → Sym2 (α ⊕ β) :=
    Sum.elim (fun ab => s(.inl ab.1, .inr ab.2)) (fun e => Sym2.map Sum.inr e.val) with hf
  have hfinj : Injective f := by
    refine Injective.sumElim ?_ ((Sym2.map.injective Sum.inr_injective).comp
      Subtype.val_injective) fun ab e h => ?_
    · rintro ⟨a, b⟩ ⟨a', b'⟩ h
      simpa [Sym2.eq_iff] using h
    · have : (Sum.inl ab.1 : α ⊕ β) ∈ Sym2.map Sum.inr e.val := by
        rw [← h]
        exact Sym2.mem_mk_left _ _
      obtain ⟨x, -, hx⟩ := Sym2.mem_map.1 this
      exact Sum.inr_ne_inl hx
  have hfd : ∀ k, ¬(f k).IsDiag := by
    rintro (ab | e)
    · simp [hf]
    · simpa [hf, Sym2.isDiag_map Sum.inr_injective] using e.property
  have hsplit := measurePreserving_sumPiEquivProdPi
    (X := fun _ : (α × β) ⊕ {e : Sym2 β // ¬e.IsDiag} => Prop) fun _ => Ber(True, False, p)
  have hlaw := map_mem_edgeSet_binomialRandom (p := p) hfinj hfd
  rw [Measure.infinitePi_eq_pi] at hlaw ⊢
  rw [← hβ, Measure.infinitePi_eq_pi]
  conv_rhs => rw [← Measure.map_id (μ := Measure.pi fun _ : α × β => Ber(True, False, p))]
  have hm : Measurable fun (G : SimpleGraph (α ⊕ β)) k => f k ∈ G.edgeSet :=
    .of_eval fun _ => measurable_of_countable _
  rw [Measure.map_prod_map _ _ measurable_id hb, ← hsplit.map_eq, ← hlaw]
  refine Eq.trans ?_ ((congrArg _ (Measure.map_map hsplit.measurable hm)).trans
    (Measure.map_map (measurable_id.prodMap hb) (hsplit.measurable.comp hm))).symm
  refine congrArg (fun F => Measure.map F G(α ⊕ β, p)) (funext fun G => ?_)
  have h (e : Sym2 β) : (e ∈ (G.comap Sum.inr).edgeSet) = (Sym2.map Sum.inr e ∈ G.edgeSet) := by
    induction e using Sym2.ind with
    | mk a b => rfl
  exact Prod.ext (funext fun ab => rfl)
    ((hbuildG (G.comap Sum.inr)).symm.trans (congrArg build (funext fun e => h e.val)))

/-- The edges of a list are pairwise distinct and all present in `G(V, p)` with probability at most
`p` to the length of the list. -/
theorem binomialRandom_real_nodup_and_forall_mem_le (E : List (Sym2 V)) :
    G(V, p).real {G | E.Nodup ∧ ∀ e ∈ E, e ∈ G.edgeSet} ≤ (p : ℝ) ^ E.length := by
  classical
  by_cases hd : E.Nodup ∧ ∀ e ∈ E, ¬e.IsDiag
  · have hE : {G : SimpleGraph V | E.Nodup ∧ ∀ e ∈ E, e ∈ G.edgeSet} =
        {G | (E.toFinset : Set (Sym2 V)) ⊆ G.edgeSet} := by
      ext G
      simp [hd.1, Set.subset_def]
    have hsd : (E.toFinset : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := fun e he =>
      hd.2 e (List.mem_toFinset.1 he)
    rw [hE, binomialRandom_real_edgeSet_superset hsd, List.toFinset_card_of_nodup hd.1]
  · have : {G : SimpleGraph V | E.Nodup ∧ ∀ e ∈ E, e ∈ G.edgeSet} = ∅ :=
      Set.eq_empty_of_forall_notMem fun G hG =>
        hd ⟨hG.1, fun e he => G.not_isDiag_of_mem_edgeSet (hG.2 e he)⟩
    rw [this, measureReal_empty]
    exact pow_nonneg p.property.1 _

/-- **Two given vertices of a sparse random graph are rarely close**: the expected number of paths
of length at most `L` between them. -/
theorem binomialRandom_real_edist_le {v w : V} (hvw : v ≠ w) (L : ℕ) :
    G(V, p).real {G | G.edist v w ≤ L} ≤
      ∑ k ∈ range L, (Nat.card V : ℝ) ^ k * (p : ℝ) ^ (k + 1) := by
  have := Fintype.ofFinite V
  set l : (k : ℕ) → (Fin k → V) → List V := fun k x => v :: (List.ofFn x ++ [w]) with hl
  set E : (k : ℕ) → (Fin k → V) → List (Sym2 V) :=
    fun k x => List.zipWith (fun a b => s(a, b)) (l k x) (l k x).tail with hE
  set A : (k : ℕ) → (Fin k → V) → Set (SimpleGraph V) :=
    fun k x => {G | (E k x).Nodup ∧ ∀ e ∈ E k x, e ∈ G.edgeSet} with hA
  have hsub : {G : SimpleGraph V | G.edist v w ≤ L} ⊆ ⋃ k ∈ range L, ⋃ x, A k x := by
    intro G hG
    have hne : G.edist v w ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top L) hG
    obtain ⟨q, hq⟩ := exists_walk_of_edist_ne_top hne
    have hqp : q.IsPath := q.isPath_of_length_eq_dist <| by
      rw [dist, ← hq, ENat.toNat_natCast]
    have hqL : q.length ≤ L := by
      rw [Set.mem_ofPred_eq, ← hq, Nat.cast_le] at hG
      exact hG
    have hq0 : q.length ≠ 0 := fun h => hvw (Walk.eq_of_length_eq_zero h)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hq0
    set x : Fin k → V := fun i => q.getVert (i + 1) with hx
    have hsupp : q.support = l k x := by
      refine List.ext_getElem (by simp [hl, hk, Walk.length_support]) fun i h1 h2 => ?_
      rw [Walk.support_getElem_eq_getVert]
      rw [Walk.length_support, hk] at h1
      rcases i with _ | i
      · simp [hl]
      simp only [hl, List.getElem_cons_succ]
      rw [List.getElem_append]
      split_ifs with hi
      · simp [hx]
      · rw [List.length_ofFn] at hi
        rw [List.getElem_singleton, show i + 1 = q.length by omega, Walk.getVert_length]
    have hedges : q.edges = E k x := by
      rw [Walk.edges_eq_zipWith_support, hsupp]
    refine Set.mem_iUnion₂.2 ⟨k, mem_range.2 (by omega), Set.mem_iUnion.2 ⟨x, ?_, ?_⟩⟩
    · rw [← hedges]
      exact hqp.isTrail.edges_nodup
    · rw [← hedges]
      exact fun e he => q.edges_subset_edgeSet he
  have hterm : ∀ k (x : Fin k → V), G(V, p).real (A k x) ≤ (p : ℝ) ^ (k + 1) := fun k x =>
    (binomialRandom_real_nodup_and_forall_mem_le (E k x)).trans_eq (by simp [hE, hl])
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun k _ => ?_))
  refine (measureReal_iUnion_fintype_le _).trans ((sum_le_sum fun x _ => hterm k x).trans_eq ?_)
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.card_eq_fintype_card]

/-- Along any filter, if `|V i| → ∞` and `|V i| p i` stays bounded, then two distinct vertices of
`G(V i, p i)` are within distance `L` with vanishing probability. -/
theorem tendsto_binomialRandom_real_edist_le {ι : Type*} {l : Filter ι} {V : ι → Type*}
    [∀ i, Finite (V i)] {p : ι → I} {c : ℝ} (hV : Tendsto (fun i => Nat.card (V i)) l atTop)
    (hp : ∀ᶠ i in l, Nat.card (V i) * (p i : ℝ) ≤ c) (v w : ∀ i, V i)
    (hvw : ∀ᶠ i in l, v i ≠ w i) (L : ℕ) :
    Tendsto (fun i => G(V i, p i).real {G | G.edist (v i) (w i) ≤ L}) l (𝓝 0) := by
  have hlim : Tendsto (fun i => ∑ t ∈ range L, c ^ t * (p i : ℝ)) l (𝓝 0) := by
    simpa using tendsto_finsetSum (range L) fun t _ =>
      (tendsto_zero_of_natCast_mul_le hV hp).const_mul (c ^ t)
  refine squeeze_zero' (.of_forall fun i => measureReal_nonneg) ?_ hlim
  filter_upwards [hvw, hp] with i hi hpi
  refine (binomialRandom_real_edist_le hi L).trans (sum_le_sum fun t _ => ?_)
  have hp0 := (p i).property.1
  rw [pow_succ, ← mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hp0) hpi t) hp0

end Independence

section Integral

variable [Fintype V]

open Classical in
/-- **Expectations in `G(V, p)` are sums over the sets of edges.** -/
theorem integral_binomialRandom_eq_sum (F : SimpleGraph V → ℝ) :
    ∫ G, F G ∂G(V, p) = ∑ S ∈ (⊤ : SimpleGraph V).edgeFinset.powerset,
      (p : ℝ) ^ #S * (1 - p) ^ ((Fintype.card V).choose 2 - #S) * F (fromEdgeSet ↑S) := by
  rw [integral_fintype .of_finite, ← sum_edgeFinset_eq_sum_powerset]
  refine sum_congr rfl fun G _ => ?_
  have hG : G.edgeSet.ncard = #G.edgeFinset := by rw [← coe_edgeFinset, Set.ncard_coe_finset]
  rw [measureReal_def, binomialRandom_singleton, hG, Nat.card_eq_fintype_card]
  simp

omit [Fintype V] in
open Classical in
/-- **An edge of `G(V, p)` is independent of the graph without it.** -/
theorem integral_indicator_mem_edgeSet_binomialRandom {e : Sym2 V} (he : ¬e.IsDiag)
    (f : SimpleGraph V → ℝ) :
    ∫ G, {G : SimpleGraph V | e ∈ G.edgeSet}.indicator
        (fun G => f (G \ fromEdgeSet {e})) G ∂G(V, p) =
      p * ∫ G, f (G \ fromEdgeSet {e}) ∂G(V, p) := by
  have := Fintype.ofFinite V
  set E := (⊤ : SimpleGraph V).edgeFinset with hE
  have heE : e ∈ E := by simpa [hE] using he
  set E' := E.erase e with hE'
  have hins : insert e E' = E := insert_erase heE
  have hcard : #E = (Fintype.card V).choose 2 := card_edgeFinset_top_eq_card_choose_two
  have hcard' : #E' + 1 = (Fintype.card V).choose 2 := by
    rw [hE', card_erase_of_mem heE, ← hcard, Nat.sub_add_cancel (card_pos.2 ⟨e, heE⟩)]
  have heS : ∀ S ∈ E'.powerset, e ∉ S := fun S hS he' =>
    notMem_erase e E (mem_powerset.1 hS he')
  have hmem : ∀ S : Finset (Sym2 V),
      e ∈ (fromEdgeSet (S : Set (Sym2 V))).edgeSet ↔ e ∈ S := fun S => by
    simp [he]
  have hdiff : ∀ S ∈ E'.powerset, fromEdgeSet (S : Set (Sym2 V)) \ fromEdgeSet {e} =
      fromEdgeSet ↑S := fun S hS => by
    rw [← fromEdgeSet_sdiff, Set.sdiff_singleton_eq_self (by simpa using heS S hS)]
  have hdiff' : ∀ S ∈ E'.powerset, fromEdgeSet (↑(insert e S) : Set (Sym2 V)) \
      fromEdgeSet {e} = fromEdgeSet ↑S := fun S hS => by
    rw [← fromEdgeSet_sdiff, coe_insert, Set.insert_sdiff_self_of_notMem (by simpa using heS S hS)]
  simp only [integral_binomialRandom_eq_sum, ← hE]
  rw [← hins, sum_powerset_insert (notMem_erase e E), sum_powerset_insert (notMem_erase e E)]
  have h0 : ∑ S ∈ E'.powerset, (p : ℝ) ^ #S * (1 - p) ^ ((Fintype.card V).choose 2 - #S) *
      {G : SimpleGraph V | e ∈ G.edgeSet}.indicator (fun G => f (G \ fromEdgeSet {e}))
        (fromEdgeSet ↑S) = 0 := sum_eq_zero fun S hS => by
    rw [Set.indicator_of_notMem (s := {G : SimpleGraph V | e ∈ G.edgeSet})
      (fun h => heS S hS ((hmem S).1 h)), mul_zero]
  rw [h0, zero_add, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  have hS' := mem_powerset.1 hS
  have hle : #S + 1 ≤ (Fintype.card V).choose 2 := by
    rw [← hcard']
    exact Nat.succ_le_succ (card_le_card hS')
  rw [card_insert_of_notMem (heS S hS),
    Set.indicator_of_mem (s := {G : SimpleGraph V | e ∈ G.edgeSet})
      ((hmem _).2 (mem_insert_self _ _)), hdiff' S hS, hdiff S hS]
  have h1 : (Fintype.card V).choose 2 - #S = ((Fintype.card V).choose 2 - (#S + 1)) + 1 := by
    omega
  rw [h1]
  generalize (Fintype.card V).choose 2 - (#S + 1) = m
  have key : (1 - (p : ℝ)) + p = 1 := by ring
  linear_combination (-(p : ℝ) ^ (#S + 1) * (1 - p) ^ m * f (fromEdgeSet ↑S)) * key

open Classical in
/-- **The mean of a sum over the edges of `G(V, p)`.** If `F e G` does not see whether the pair
`e` is an edge of `G`, then the mean of `∑_{e ∈ E(G)} F e G` is `p ∑_e 𝔼 F e G`, the sum over all
pairs of distinct vertices. -/
theorem integral_sum_edgeFinset_binomialRandom [DecidableEq V] (F : Sym2 V → SimpleGraph V → ℝ)
    (hF : ∀ e G, F e (G ⊔ fromEdgeSet {e}) = F e G) :
    ∫ G, ∑ e ∈ G.edgeFinset, F e G ∂G(V, p) =
      p * ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset, ∫ G, F e G ∂G(V, p) := by
  have hF' : ∀ e G, F e (G \ fromEdgeSet {e}) = F e G := fun e G => by
    rw [← hF e (G \ fromEdgeSet {e}), ← hF e G, sdiff_sup_self]
  have hfilter : ∀ G : SimpleGraph V,
      G.edgeFinset = (⊤ : SimpleGraph V).edgeFinset.filter (· ∈ G.edgeSet) := fun G => by
    ext e
    simp only [mem_edgeFinset, mem_filter, edgeSet_top]
    exact ⟨fun h => ⟨G.not_isDiag_of_mem_edgeSet h, h⟩, fun h => h.2⟩
  have hpt : ∀ G : SimpleGraph V, ∑ e ∈ G.edgeFinset, F e G = ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset,
      {G : SimpleGraph V | e ∈ G.edgeSet}.indicator (fun G => F e (G \ fromEdgeSet {e})) G :=
    fun G => by
    rw [hfilter G, sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases h : e ∈ G.edgeSet
    · simp only [h, ↓reduceIte,
        Set.indicator_of_mem (s := {G : SimpleGraph V | e ∈ G.edgeSet}) h, hF']
    · simp only [h, ↓reduceIte,
        Set.indicator_of_notMem (s := {G : SimpleGraph V | e ∈ G.edgeSet}) h]
  calc ∫ G, ∑ e ∈ G.edgeFinset, F e G ∂G(V, p)
      = ∫ G, ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset,
        {G : SimpleGraph V | e ∈ G.edgeSet}.indicator (fun G => F e (G \ fromEdgeSet {e})) G
          ∂G(V, p) := integral_congr_ae (ae_of_all _ hpt)
    _ = ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset,
        ∫ G, {G : SimpleGraph V | e ∈ G.edgeSet}.indicator
          (fun G => F e (G \ fromEdgeSet {e})) G ∂G(V, p) :=
      integral_finsetSum _ fun e _ => .of_finite
    _ = ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset, p * ∫ G, F e G ∂G(V, p) := by
      refine sum_congr rfl fun e he => ?_
      rw [integral_indicator_mem_edgeSet_binomialRandom (by simpa using he) (F e)]
      simp only [hF']
    _ = _ := (mul_sum _ _ _).symm

/-- **Exchangeability of the random graph with i.i.d. marks**: relabelling the vertices along a
bijection `τ` changes neither the law of the graph nor that of the marks. -/
theorem integral_integral_comap_equiv {Ω W : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    [IsProbabilityMeasure ρ] [Fintype W] (τ : W ≃ V) (p : I)
    (Y : SimpleGraph W → (W → Ω) → ℝ) (hY : ∀ H, Measurable (Y H)) :
    ∫ G, ∫ ω : V → Ω, Y (G.comap τ.toEmbedding) (fun w => ω (τ w)) ∂(Measure.pi fun _ => ρ)
        ∂G(V, p) = ∫ H, ∫ ξ : W → Ω, Y H ξ ∂(Measure.pi fun _ => ρ) ∂G(W, p) := by
  have hmarks := Measure.pi_map_comp_of_injective (fun _ : V => ρ) τ.injective
  have hm : Measurable fun ω : V → Ω => fun w => ω (τ w) :=
    .of_eval fun w => measurable_pi_apply (τ w)
  have hinner : ∀ G : SimpleGraph V, ∫ ω : V → Ω, Y (G.comap τ.toEmbedding) (fun w => ω (τ w))
      ∂(Measure.pi fun _ => ρ) = ∫ ξ : W → Ω, Y (G.comap τ.toEmbedding) ξ
        ∂(Measure.pi fun _ => ρ) := fun G => by
    rw [← hmarks]
    exact (integral_map hm.aemeasurable (hY _).aestronglyMeasurable).symm
  simp only [hinner]
  rw [← binomialRandom_map_comap p τ.toEmbedding,
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]

omit [Fintype V] in
/-- **A function of the graph which differs only when a given pair is an edge**: if `A` and `B`
agree on the graphs without the pair `e` and differ by at most `C` everywhere, their means differ
by at most `C p`. -/
theorem abs_integral_sub_integral_le_of_forall_notMem {e : Sym2 V} (he : ¬e.IsDiag)
    {A B : SimpleGraph V → ℝ} {C : ℝ} (hAB : ∀ G : SimpleGraph V, e ∉ G.edgeSet → A G = B G)
    (hC : ∀ G, |A G - B G| ≤ C) :
    |∫ G, A G ∂G(V, p) - ∫ G, B G ∂G(V, p)| ≤ C * p := by
  have hP : G(V, p).real {G | e ∈ G.edgeSet} = p := by
    simpa using binomialRandom_real_edgeSet_superset (p := p) (E := {e}) (by simpa using he)
  rw [← hP, ← Real.norm_eq_abs]
  exact norm_integral_sub_integral_le_of_ae_eq_off .of_finite .of_finite (measure_lt_top _ _)
    (ae_of_all _ hAB) (ae_of_all _ fun G _ => hC G)

end Integral

end SimpleGraph
