/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.BallTree
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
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
* `SimpleGraph.binomialRandom_real_edist_le`: two given vertices are rarely close;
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
  have h0 : 0 ≤ (p n : ℝ) := (p n).2.1
  have h1 : 0 ≤ 1 - (p n : ℝ) := sub_nonneg.2 (p n).2.2
  rw [measureReal_def, map_degree_binomialRandom_singleton, Nat.card_fin, add_tsub_cancel_right,
    ENNReal.toReal_ofReal (by positivity)]

/-- The probability that the ball of radius `ℓ` around `v` is not a tree, bounded by the expected
number of small dense subgraphs through `v`. -/
theorem binomialRandom_real_not_isTree_ball_le (v : V) (ℓ : ℕ) :
    G(V, p).real {G | ¬(G.induce {w | G.edist v w ≤ ℓ}).IsTree} ≤
      ∑ j ∈ range (2 * ℓ + 1),
        (Nat.card V - 1).choose j * (((j + 1).choose 2).choose (j + 1) * (p : ℝ) ^ (j + 1)) := by
  classical
  have := Fintype.ofFinite V
  set 𝒯 := (univ.erase v).powerset.filter fun T => #T ≤ 2 * ℓ with h𝒯
  set 𝓔 := fun T : Finset V => ((insert v T).offDiag.image (uncurry Sym2.mk)).powersetCard
    (#(insert v T)) with h𝓔
  have hsub : {G : SimpleGraph V | ¬(G.induce {w | G.edist v w ≤ ℓ}).IsTree} ⊆
      ⋃ T ∈ 𝒯, ⋃ E ∈ 𝓔 T, {G | (E : Set (Sym2 V)) ⊆ G.edgeSet} := fun G hG => by
    obtain ⟨S, hvS, hS, E, hE, hEG, hES⟩ := exists_finset_of_not_isTree_induce_edist hG
    have hins : insert v (S.erase v) = S := insert_erase hvS
    refine Set.mem_iUnion₂.2 ⟨S.erase v, ?_, Set.mem_iUnion₂.2 ⟨E, ?_, hEG⟩⟩
    · rw [h𝒯, mem_filter, mem_powerset, card_erase_of_mem hvS]
      exact ⟨erase_subset_erase _ (subset_univ _), by omega⟩
    · simp only [h𝓔, mem_powersetCard, hins]
      exact ⟨hES, hE⟩
  have hterm : ∀ T ∈ 𝒯, G(V, p).real (⋃ E ∈ 𝓔 T, {G | (E : Set (Sym2 V)) ⊆ G.edgeSet}) ≤
      ((#T + 1).choose 2).choose (#T + 1) * (p : ℝ) ^ (#T + 1) := fun T hT => by
    have hvT : v ∉ T := fun h =>
      notMem_erase v univ (mem_powerset.1 (mem_filter.1 hT).1 h)
    have hc : #(insert v T) = #T + 1 := card_insert_of_notMem hvT
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hE : ∀ E ∈ 𝓔 T, G(V, p).real {G | (E : Set (Sym2 V)) ⊆ G.edgeSet} =
        (p : ℝ) ^ (#T + 1) := fun E hE => by
      rw [h𝓔, mem_powersetCard] at hE
      have hd : (E : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := fun e he => by
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.1 (hE.1 he)
        exact (mem_offDiag.1 hab).2.2
      rw [measureReal_def, binomialRandom_edgeSet_superset hd, Set.ncard_coe_finset, hE.2, hc]
      simp
    rw [sum_congr rfl hE, sum_const, nsmul_eq_mul, h𝓔, card_powersetCard,
      Sym2.card_image_offDiag, hc]
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans
    ((sum_le_sum hterm).trans ?_))
  set f : ℕ → ℝ := fun j => ((j + 1).choose 2).choose (j + 1) * (p : ℝ) ^ (j + 1) with hf
  have hf0 : ∀ j, 0 ≤ f j := fun j => by
    have := p.2.1
    positivity
  have hcard : #(univ.erase v) = Nat.card V - 1 := by
    rw [card_erase_of_mem (mem_univ v), card_univ, Nat.card_eq_fintype_card]
  calc ∑ T ∈ 𝒯, f #T = ∑ T ∈ (univ.erase v).powerset, if #T ≤ 2 * ℓ then f #T else 0 := by
        rw [h𝒯, sum_filter]
    _ = ∑ j ∈ range (#(univ.erase v) + 1),
          (#(univ.erase v)).choose j • (if j ≤ 2 * ℓ then f j else 0) :=
        sum_powerset_apply_card (fun j => if j ≤ 2 * ℓ then f j else 0)
    _ ≤ ∑ j ∈ range (2 * ℓ + 1), (Nat.card V - 1).choose j * f j := by
        simp only [nsmul_eq_mul, mul_ite, mul_zero, hcard]
        rw [← sum_filter]
        exact sum_le_sum_of_subset_of_nonneg (fun j hj => by
          rw [mem_filter] at hj
          exact mem_range.2 (by omega)) fun j _ _ => mul_nonneg (Nat.cast_nonneg _) (hf0 j)

/-- **Sparse random graphs are locally tree-like** (Krzakala--Zdeborová, Section 4.3.1): if
`n p n` stays bounded, then in `G(n + 1, p n)` the ball of radius `ℓ` around a vertex is a tree
with probability tending to `1`. -/
theorem tendsto_binomialRandom_not_isTree_ball {p : ℕ → I} {c : ℝ}
    (hp : ∀ᶠ n : ℕ in atTop, n * (p n : ℝ) ≤ c) (v : ∀ n, Fin (n + 1)) (ℓ : ℕ) :
    Tendsto (fun n => (G(Fin (n + 1), p n)).real
        {G | ¬(G.induce {w | G.edist (v n) w ≤ ℓ}).IsTree}) atTop (𝓝 0) := by
  have hp0 : Tendsto (fun n => (p n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => (p n).2.1) ?_
      (tendsto_const_div_atTop_nhds_zero_nat c)
    filter_upwards [hp, eventually_gt_atTop 0] with n hn hn0
    rwa [le_div_iff₀ (Nat.cast_pos.2 hn0), mul_comm]
  have hlim : Tendsto (fun n => ∑ j ∈ range (2 * ℓ + 1),
      (((j + 1).choose 2).choose (j + 1) : ℝ) * c ^ j * (p n : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (range (2 * ℓ + 1)) fun j _ => hp0.const_mul
      ((((j + 1).choose 2).choose (j + 1) : ℝ) * c ^ j)
  refine squeeze_zero' (Eventually.of_forall fun n => measureReal_nonneg) ?_ hlim
  filter_upwards [hp] with n hn
  refine (binomialRandom_real_not_isTree_ball_le (v n) ℓ).trans (sum_le_sum fun j _ => ?_)
  have h0 : 0 ≤ (p n : ℝ) := (p n).2.1
  have hchoose : (n.choose j : ℝ) * (p n : ℝ) ^ j ≤ c ^ j := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hn j)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow n j) (by positivity)
  rw [Nat.card_fin, add_tsub_cancel_right]
  calc (n.choose j : ℝ) * ((((j + 1).choose 2).choose (j + 1) : ℝ) * (p n : ℝ) ^ (j + 1))
      = (((j + 1).choose 2).choose (j + 1) : ℝ) * ((n.choose j : ℝ) * (p n : ℝ) ^ j) *
          (p n : ℝ) := by ring
    _ ≤ _ := by gcongr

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
  have hf : Injective fun e : {e : Sym2 W // ¬e.IsDiag} => Sym2.map τ e.1 :=
    (Sym2.map.injective τ.injective).comp Subtype.val_injective
  rw [← map_mem_edgeSet_binomialRandom (V := U) (p := p) hf
    fun e => by rw [Sym2.isDiag_map τ.injective]; exact e.2,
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
  have hbuildG : ∀ G : SimpleGraph β, build (fun e => e.1 ∈ G.edgeSet) = G := fun G => by
    ext a b
    simp only [hbuild, fromEdgeSet_adj, Set.mem_ofPred_eq, Sym2.mk_isDiag_iff, mem_edgeSet]
    exact ⟨fun h => h.1.2, fun h => ⟨⟨h.ne, h⟩, h.ne⟩⟩
  have hβ : (Measure.infinitePi fun _ : {e : Sym2 β // ¬e.IsDiag} => Ber(True, False, p)).map
      build = G(β, p) := by
    rw [← map_mem_edgeSet_binomialRandom (V := β) (p := p)
      (f := fun e : {e : Sym2 β // ¬e.IsDiag} => e.1) Subtype.val_injective fun e => e.2,
      Measure.map_map hb (.of_eval fun _ => measurable_of_countable _)]
    exact (congrArg (fun F => Measure.map F G(β, p)) (funext hbuildG)).trans Measure.map_id
  set f : (α × β) ⊕ {e : Sym2 β // ¬e.IsDiag} → Sym2 (α ⊕ β) :=
    Sum.elim (fun ab => s(.inl ab.1, .inr ab.2)) (fun e => Sym2.map Sum.inr e.1) with hf
  have hfinj : Injective f := by
    refine Injective.sumElim ?_ ((Sym2.map.injective Sum.inr_injective).comp
      Subtype.val_injective) fun ab e h => ?_
    · rintro ⟨a, b⟩ ⟨a', b'⟩ h
      simpa [Sym2.eq_iff] using h
    · have : (Sum.inl ab.1 : α ⊕ β) ∈ Sym2.map Sum.inr e.1 := by
        rw [← h]
        exact Sym2.mem_mk_left _ _
      obtain ⟨x, -, hx⟩ := Sym2.mem_map.1 this
      exact Sum.inr_ne_inl hx
  have hfd : ∀ k, ¬(f k).IsDiag := by
    rintro (ab | e)
    · simp [hf]
    · simpa [hf, Sym2.isDiag_map Sum.inr_injective] using e.2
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
  change build (fun e => e.1 ∈ (G.comap Sum.inr).edgeSet) =
    build fun e => Sym2.map Sum.inr e.1 ∈ G.edgeSet
  have h : ∀ e : Sym2 β, (e ∈ (G.comap Sum.inr).edgeSet) = (Sym2.map Sum.inr e ∈ G.edgeSet) :=
    fun e => by
      induction e using Sym2.ind with
      | h a b => rfl
  simp only [h]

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
  have hterm : ∀ k (x : Fin k → V), G(V, p).real (A k x) ≤ (p : ℝ) ^ (k + 1) := by
    intro k x
    have h0 : 0 ≤ (p : ℝ) := p.2.1
    by_cases hd : (E k x).Nodup ∧ ∀ e ∈ E k x, ¬e.IsDiag
    · have hlen : (E k x).length = k + 1 := by simp [hE, hl]
      have hAe : A k x = {G | ((E k x).toFinset : Set (Sym2 V)) ⊆ G.edgeSet} := by
        ext G
        simp [hA, hd.1, Set.subset_def]
      have hsd : ((E k x).toFinset : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := fun e he =>
        hd.2 e (List.mem_toFinset.1 he)
      rw [hAe, measureReal_def, binomialRandom_edgeSet_superset hsd, Set.ncard_coe_finset,
        List.toFinset_card_of_nodup hd.1, hlen]
      simp
    · have : A k x = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun G hG => hd ⟨hG.1, fun e he => ?_⟩
        exact G.not_isDiag_of_mem_edgeSet (hG.2 e he)
      rw [this, measureReal_empty]
      exact pow_nonneg h0 _
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun k _ => ?_))
  refine (measureReal_iUnion_fintype_le _).trans ((sum_le_sum fun x _ => hterm k x).trans_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.card_eq_fintype_card]

end Independence

end SimpleGraph
