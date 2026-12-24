/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.InvNat
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.EqOffSet
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormSubLe
public import LeanMachineLearning.ForMathlib.Probability.Combinatorics.LocallyTreeLike
public import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePiCompInjective
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm

/-!
# Degrees and local structure of the binomial random graph

Facts about `G(V, p)` (`SimpleGraph.binomialRandom`), used for the cavity method on sparse random
graphs (Krzakala–Zdeborová, Section 4.3.1).

## Main results

* `SimpleGraph.map_mem_edgeSet_binomialRandom`: distinct pairs of vertices are joined
  independently;
* `SimpleGraph.map_comap_binomialRandom`: an induced subgraph of `G(V, p)` is `G(W, p)`;
* `SimpleGraph.map_adj_comap_binomialRandom`: the edges from a set of roots to the rest and the
  graph on the rest are independent;
* `SimpleGraph.binomialRandom_real_edist_le`: two given vertices are rarely close, so that in the
  sparse regime their distance tends to infinity in probability
  (`SimpleGraph.tendsto_binomialRandom_real_edist_le`);
* `ProbabilityTheory.map_inter_setBernoulli`: the trace of a Bernoulli random set on a set `s`
  is a Bernoulli random set;
* `SimpleGraph.binomialRandom_edgeSet_superset`: a given set of `k` edges is present with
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
  rw [setBernoulli_eq_map, setBernoulli_eq_map, Measure.map_map hint hof,
    show (fun t : Set ι => t ∩ s) ∘ (fun q : ι → Prop => {i | q i}) =
      (fun q : ι → Prop => {i | q i}) ∘ fun q i => q i ∧ i ∈ s from rfl,
    ← Measure.map_map hof hm,
    Measure.infinitePi_map_pi _ (f := fun i (P : Prop) => P ∧ i ∈ s) fun i => .of_discrete]
  congr 2
  funext i
  rw [map_bernoulliMeasure' _ _ .of_discrete]
  simp [Set.mem_inter_iff]

/-- A given finite set of elements of `u` belongs to a Bernoulli random subset of `u` with
probability `p ^ |s|`. -/
theorem setBernoulli_superset [Countable ι] {u s : Set ι} (hs : s.Finite) (hsu : s ⊆ u) (p : I) :
    setBer(u, p) {t | s ⊆ t} = (toNNReal p : ℝ≥0∞) ^ s.ncard := by
  have hpre : {t : Set ι | s ⊆ t} = (· ∩ s) ⁻¹' {s} := by
    ext t
    simp
  have hint : Measurable fun t : Set ι => t ∩ s :=
    measurable_inter.comp (measurable_id.prodMk measurable_const)
  rw [hpre, ← Measure.map_apply hint (.singleton _), map_inter_setBernoulli,
    Set.inter_eq_right.2 hsu, setBernoulli_singleton p subset_rfl hs]
  simp

end ProbabilityTheory

namespace SimpleGraph

open ProbabilityTheory

variable {V : Type*}

/-- Graphs on a countable type of vertices are separated by the measurable sets. -/
instance instMeasurableSingletonClass [Countable V] :
    MeasurableSingletonClass (SimpleGraph V) where
  measurableSet_singleton G := by
    have : ({G} : Set (SimpleGraph V)) = edgeSet ⁻¹' {G.edgeSet} := by
      ext H
      simp
    rw [this]
    exact measurableEmbedding_edgeSet.measurable (.singleton _)

variable [Finite V] {p : I}

/-- A given set of edges is present in the random graph with probability `p ^ |E|`. -/
theorem binomialRandom_edgeSet_superset {E : Set (Sym2 V)} (hE : E ⊆ Sym2.diagSetᶜ) :
    G(V, p) {G | E ⊆ G.edgeSet} = (toNNReal p : ℝ≥0∞) ^ E.ncard := by
  have himage : edgeSet '' {G : SimpleGraph V | E ⊆ G.edgeSet} =
      {t | t ∈ {t | E ⊆ t} ∧ t ⊆ Sym2.diagSetᶜ} := by
    ext t
    constructor
    · rintro ⟨G, hG, rfl⟩
      exact ⟨hG, edgeSet_subset_compl_diagSet G⟩
    · rintro ⟨hE', ht⟩
      have : (fromEdgeSet t).edgeSet = t := by
        rw [edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
        exact fun e he => ht he
      exact ⟨fromEdgeSet t, by rwa [Set.mem_ofPred_eq, this], this⟩
  rw [binomialRandom_apply', himage, ← setBernoulli_apply_eq_apply_subsets,
    setBernoulli_superset (Set.toFinite E) hE]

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
    have h := binomialRandom_edgeSet_superset (V := V) (p := p) (E := {e})
      (by simpa [hP] using he)
    simp only [Set.singleton_subset_iff, Set.ncard_singleton, pow_one] at h
    simp [measureReal_def, h]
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
    rw [hs, ← hcard, this, Set.ncard_compl, Set.ncard_singleton]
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
    have hedge : (G(V, p)).map edgeSet = setBer((Sym2.diagSetᶜ : Set (Sym2 V)), p) := by
      rw [binomialRandom_eq_map, Measure.map_map .of_discrete measurable_fromEdgeSet]
      refine (Measure.map_congr ?_).trans Measure.map_id
      filter_upwards [setBernoulli_ae_subset] with t ht
      change (fromEdgeSet t).edgeSet = t
      rw [edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
      exact fun e he => ht he
    have hme : Measurable (edgeSet : SimpleGraph V → Set (Sym2 V)) := .of_discrete
    rw [hfun, ← Measure.map_map .of_discrete hme, hedge,
      ← Measure.map_map .of_discrete .of_discrete]
    congr 1
    conv_rhs => rw [← hu, ← map_inter_setBernoulli]
  rw [hlaw, map_ncard_setBernoulli_singleton (Set.toFinite s), hsn]

/-- **Poisson degrees**: in `G(n + 1, p n)` with `n p n → c`, the probability that a vertex has
degree `k` tends to `e^{-c} c^k / k!`. -/
theorem tendsto_map_degree_binomialRandom {p : ℕ → I} {c : ℝ}
    (hp : Tendsto (fun n : ℕ => n * (p n : ℝ)) atTop (𝓝 c)) (v : ∀ n, Fin (n + 1)) (k : ℕ) :
    Tendsto (fun n => ((G(Fin (n + 1), p n)).map fun G => (G.neighborSet (v n)).ncard).real {k})
      atTop (𝓝 (Real.exp (-c) * c ^ k / k.factorial)) := by
  refine (tendsto_choose_mul_pow_of_tendsto_mul_atTop k hp).congr fun n => ?_
  have h0 : 0 ≤ (p n : ℝ) := (p n).property.1
  have h1 : 0 ≤ 1 - (p n : ℝ) := sub_nonneg.2 (p n).property.2
  rw [measureReal_def, map_degree_binomialRandom_singleton, Nat.card_fin, add_tsub_cancel_right,
    ENNReal.toReal_ofReal (by positivity)]

/-- The probability that the ball of radius `ℓ` around `v` is not a tree, bounded by the expected
number of small dense subgraphs through `v`. -/
theorem binomialRandom_real_not_isTree_ball_le (v : V) (ℓ : ℕ) :
    G(V, p).real {G | ¬(G.induce {w | G.edist v w ≤ ℓ}).IsTree} ≤
      ∑ j ∈ range (2 * ℓ + 1),
        (Nat.card V - 1).choose j * (((j + 1).choose 2).choose (j + 1) * (p : ℝ) ^ (j + 1)) := by
  refine measureReal_not_isTree_ball_le _ id v ℓ p.property.1 fun E hE _ => le_of_eq ?_
  rw [measureReal_def]
  exact (congrArg ENNReal.toReal (binomialRandom_edgeSet_superset hE)).trans (by simp)

/-- **Sparse random graphs are locally tree-like** (Krzakala--Zdeborová, Section 4.3.1): if
`n p n` stays bounded, then in `G(n + 1, p n)` the ball of radius `ℓ` around a vertex is a tree
with probability tending to `1`. -/
theorem tendsto_binomialRandom_not_isTree_ball {p : ℕ → I} {c : ℝ}
    (hp : ∀ᶠ n : ℕ in atTop, n * (p n : ℝ) ≤ c) (v : ∀ n, Fin (n + 1)) (ℓ : ℕ) :
    Tendsto (fun n => (G(Fin (n + 1), p n)).real
        {G | ¬(G.induce {w | G.edist (v n) w ≤ ℓ}).IsTree}) atTop (𝓝 0) := by
  have hp0 : Tendsto (fun n => (p n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => (p n).property.1) ?_
      (tendsto_const_div_atTop_nhds_zero_nat c)
    filter_upwards [hp, eventually_gt_atTop 0] with n hn hn0
    rwa [le_div_iff₀ (Nat.cast_pos.2 hn0), mul_comm]
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have h := eventually_forall_measureReal_not_isTree_ball_lt (l := atTop)
    (fun n => G(Fin (n + 1), p n)) (fun _ => id) ℓ (q := fun n => (p n : ℝ)) (c := c + 1)
    (Eventually.of_forall fun n => (p n).property.1) hp0 ?_
    (Eventually.of_forall fun n E hE _ => le_of_eq ?_) hε
  · filter_upwards [h] with n hn
    rw [Real.dist_0_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact hn (v n)
  · filter_upwards [hp] with n hn
    rw [Nat.card_fin, Nat.cast_add_one, add_one_mul]
    exact add_le_add hn (p n).property.2
  · rw [measureReal_def]
    exact (congrArg ENNReal.toReal (binomialRandom_edgeSet_superset hE)).trans (by simp)

section Independence

/-- **The edges of `G(V, p)` are independent**: the presence of distinct pairs of vertices is an
i.i.d. Bernoulli family. -/
theorem map_mem_edgeSet_binomialRandom {κ : Type*} {f : κ → Sym2 V} (hf : Injective f)
    (hd : ∀ k, ¬(f k).IsDiag) :
    G(V, p).map (fun G k => f k ∈ G.edgeSet) =
      Measure.infinitePi fun _ : κ => Ber(True, False, p) := by
  have hm : Measurable fun (G : SimpleGraph V) (k : κ) => f k ∈ G.edgeSet :=
    .of_eval fun k => (measurable_of_countable fun G : SimpleGraph V => f k ∈ G.edgeSet)
  have hset : Measurable fun q : Sym2 V → Prop => {e | q e} := MeasurableEquiv.setOfPred.measurable
  rw [binomialRandom_eq_map, setBernoulli_eq_map, Measure.map_map measurable_fromEdgeSet hset,
    Measure.map_map hm (measurable_fromEdgeSet.comp hset)]
  have hfun : (fun (G : SimpleGraph V) (k : κ) => f k ∈ G.edgeSet) ∘
      (fromEdgeSet ∘ fun q : Sym2 V → Prop => {e | q e}) = fun q k => q (f k) := by
    funext q k
    have h := hd k
    rw [Function.comp_apply, Function.comp_apply, edgeSet_fromEdgeSet]
    exact propext ⟨fun h' => h'.1, fun h' => ⟨h', h⟩⟩
  rw [hfun, Measure.map_infinitePi_infinitePi_of_inj hf]
  refine congrArg Measure.infinitePi (funext fun k => ?_)
  congr 1
  exact eq_true (hd k)

/-- The induced subgraph on `W`, built from the i.i.d. indicators of the edges between the images
of the pairs of `W`. -/
private theorem map_comap_binomialRandom_eq_map {W U : Type*} [Finite W] [Finite U] (τ : W ↪ U) :
    G(U, p).map (fun G => G.comap τ) =
      (Measure.infinitePi fun _ : {e : Sym2 W // ¬e.IsDiag} => Ber(True, False, p)).map
        fun q => fromEdgeSet {e | ∃ h : ¬e.IsDiag, q ⟨e, h⟩} := by
  have hf : Injective fun e : {e : Sym2 W // ¬e.IsDiag} => Sym2.map τ e.val :=
    (Sym2.map.injective τ.injective).comp Subtype.val_injective
  rw [← map_mem_edgeSet_binomialRandom (V := U) (p := p) hf
    fun e => by rw [Sym2.isDiag_map τ.injective]; exact e.property,
    Measure.map_map (measurable_of_countable _) (.of_eval fun _ => measurable_of_countable _)]
  refine congrArg (fun F => Measure.map F G(U, p)) (funext fun G => ?_)
  ext a b
  simp only [comap_adj, Function.comp_apply, fromEdgeSet_adj, Set.mem_ofPred_eq,
    Sym2.mk_isDiag_iff, Sym2.map_mk, mem_edgeSet]
  exact ⟨fun h => ⟨⟨fun hab => h.ne (congrArg τ hab), h⟩,
    fun hab => h.ne (congrArg τ hab)⟩, fun h => h.1.2⟩

/-- **Induced subgraphs of the binomial random graph** are binomial random graphs. -/
theorem map_comap_binomialRandom {W : Type*} [Finite W] (τ : W ↪ V) :
    G(V, p).map (fun G => G.comap τ) = G(W, p) := by
  rw [map_comap_binomialRandom_eq_map τ,
    ← map_comap_binomialRandom_eq_map (Function.Embedding.refl W)]
  exact (congrArg (fun F => Measure.map F G(W, p)) (funext fun G => G.comap_id)).trans
    Measure.map_id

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
    rw [hbuild, ← map_comap_binomialRandom_eq_map (Function.Embedding.refl β)]
    exact map_comap_binomialRandom _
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
  rw [Measure.map_prod_map _ _ measurable_id hb, ← hsplit.map_eq, ← hlaw,
    Measure.map_map hsplit.measurable (.of_eval fun _ => measurable_of_countable _),
    Measure.map_map (measurable_id.prodMap hb)
      (hsplit.measurable.comp (.of_eval fun _ => measurable_of_countable _))]
  refine congrArg (fun F => Measure.map F G(α ⊕ β, p)) (funext fun G => ?_)
  refine Prod.ext (funext fun ab => rfl) ?_
  refine (hbuildG (G.comap Sum.inr)).symm.trans ?_
  change build (fun e => e.val ∈ (G.comap Sum.inr).edgeSet) =
    build fun e => Sym2.map Sum.inr e.val ∈ G.edgeSet
  have h : ∀ e : Sym2 β, (e ∈ (G.comap Sum.inr).edgeSet) = (Sym2.map Sum.inr e ∈ G.edgeSet) :=
    fun e => by
      induction e using Sym2.ind with
      | mk a b => rfl
  simp only [h]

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
    have hcard : (E.toFinset : Set (Sym2 V)).ncard = E.length := by
      rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hd.1]
    rw [hE, measureReal_def, binomialRandom_edgeSet_superset hsd, hcard]
    simp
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
  classical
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
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.card_eq_fintype_card]

/-- In `G(n + 1, p (n + 1))` with `n p n → c`, two distinct vertices are within distance `L` with
vanishing probability. -/
theorem tendsto_binomialRandom_real_edist_le {p : ℕ → I} {c : ℝ}
    (hp : Filter.Tendsto (fun n : ℕ => (n : ℝ) * p n) Filter.atTop (nhds c))
    (v w : ∀ n, Fin (n + 1)) (hvw : ∀ᶠ n in Filter.atTop, v n ≠ w n) (L : ℕ) :
    Filter.Tendsto (fun n => (G(Fin (n + 1), p (n + 1))).real {G | G.edist (v n) (w n) ≤ L})
      Filter.atTop (nhds 0) := by
  have hp0 : Filter.Tendsto (fun n => (p n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_zero_of_tendsto_natCast_mul hp
  have hlim : Filter.Tendsto (fun n : ℕ => ∑ t ∈ Finset.range L,
      (((n + 1 : ℕ) : ℝ) * p (n + 1)) ^ t * p (n + 1)) Filter.atTop (nhds 0) := by
    simpa using tendsto_finsetSum (Finset.range L) fun t _ =>
      ((hp.comp (Filter.tendsto_add_atTop_nat 1)).pow t).mul
        (hp0.comp (Filter.tendsto_add_atTop_nat 1))
  refine squeeze_zero' (.of_forall fun n => MeasureTheory.measureReal_nonneg) ?_ hlim
  filter_upwards [hvw] with n hn
  refine (binomialRandom_real_edist_le hn L).trans_eq (Finset.sum_congr rfl fun t _ => ?_)
  rw [Nat.card_fin, pow_succ, mul_pow, mul_assoc]

end Independence

section Integral

variable [Fintype V]

open Classical in
/-- **Expectations in `G(V, p)` are sums over the sets of edges.** -/
theorem integral_binomialRandom_eq_sum (F : SimpleGraph V → ℝ) :
    ∫ G, F G ∂G(V, p) = ∑ S ∈ (⊤ : SimpleGraph V).edgeFinset.powerset,
      (p : ℝ) ^ #S * (1 - p) ^ ((Fintype.card V).choose 2 - #S) * F (fromEdgeSet ↑S) := by
  set E := (⊤ : SimpleGraph V).edgeFinset with hE
  have hsub : ∀ S ⊆ E, ∀ {_ : Fintype (fromEdgeSet (S : Set (Sym2 V))).edgeSet},
      (fromEdgeSet (S : Set (Sym2 V))).edgeFinset = S := fun S hS _ => by
    rw [← coe_inj, coe_edgeFinset, edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
    intro e he
    have := hS (mem_coe.1 he)
    rwa [hE, mem_edgeFinset, edgeSet_top] at this
  have hfrom : ∀ G : SimpleGraph V, fromEdgeSet (G.edgeFinset : Set (Sym2 V)) = G := fun G => by
    rw [coe_edgeFinset, fromEdgeSet_edgeSet]
  have hncard : ∀ G : SimpleGraph V, G.edgeSet.ncard = #G.edgeFinset := fun G => by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
  rw [integral_fintype .of_finite]
  refine sum_bij' (fun G _ => G.edgeFinset) (fun S _ => fromEdgeSet ↑S)
    (fun G _ => mem_powerset.2 (edgeFinset_mono le_top)) (fun _ _ => mem_univ _)
    (fun G _ => hfrom G) (fun S hS => hsub S (mem_powerset.1 hS)) fun G _ => ?_
  rw [smul_eq_mul, hfrom, measureReal_def, binomialRandom_singleton, hncard,
    Nat.card_eq_fintype_card]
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
  rw [integral_binomialRandom_eq_sum, integral_binomialRandom_eq_sum, ← hE, ← hins,
    sum_powerset_insert (notMem_erase e E), sum_powerset_insert (notMem_erase e E)]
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
  rw [← map_comap_binomialRandom (p := p) τ.toEmbedding,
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
    have hs : ({e} : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := by simpa using he
    simpa [measureReal_def, Set.singleton_subset_iff] using
      congrArg ENNReal.toReal (binomialRandom_edgeSet_superset (p := p) hs)
  rw [← hP, ← Real.norm_eq_abs]
  exact norm_integral_sub_integral_le_of_ae_eq_off .of_finite .of_finite (measure_lt_top _ _)
    (ae_of_all _ hAB) (ae_of_all _ fun G _ => hC G)

/-- **Comparing two quenched averages** on `G(V, p)` with i.i.d. marks, through a bound on the
integrands. -/
theorem abs_integral_integral_sub_le {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsProbabilityMeasure ρ] {V : Type*} [Finite V] (p : I)
    {F F' H : SimpleGraph V → (V → Ω) → ℝ} (hF : ∀ G, Measurable (F G))
    (hF' : ∀ G, Measurable (F' G)) (hH : ∀ G, Measurable (H G)) {C : ℝ}
    (hFC : ∀ G ω, |F G ω| ≤ C) (hF'C : ∀ G ω, |F' G ω| ≤ C) (hHC : ∀ G ω, |H G ω| ≤ C)
    [Fintype V] (h : ∀ G ω, |F G ω - F' G ω| ≤ H G ω) :
    |(∫ G, ∫ ω, F G ω ∂(Measure.pi fun _ => ρ) ∂G(V, p)) -
        ∫ G, ∫ ω, F' G ω ∂(Measure.pi fun _ => ρ) ∂G(V, p)| ≤
      ∫ G, ∫ ω, H G ω ∂(Measure.pi fun _ => ρ) ∂G(V, p) := by
  have hint : ∀ {g : (V → Ω) → ℝ}, Measurable g → (∀ ω, |g ω| ≤ C) →
      Integrable g (Measure.pi fun _ => ρ) := fun hg hgC =>
    .of_bound hg.aestronglyMeasurable C (.of_forall hgC)
  exact norm_integral_sub_integral_le_of_norm_sub_le .of_finite .of_finite .of_finite
    (.of_forall fun G => norm_integral_sub_integral_le_of_norm_sub_le (hint (hF G) (hFC G))
      (hint (hF' G) (hF'C G)) (hint (hH G) (hHC G)) (.of_forall (h G)))

end Integral

end SimpleGraph
