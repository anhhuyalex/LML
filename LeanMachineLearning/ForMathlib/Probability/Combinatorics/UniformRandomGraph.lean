/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Combinatorics.BinomialRandomGraph
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.HypergeometricLimit
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Probability.UniformOn

/-!
# The random graph with a given number of edges, and the end of a random edge

The Erdős–Rényi graph `G(V, M)` is uniformly distributed among the graphs on `V` with `M` edges;
here it is `uniformOn {G | G.edgeSet.ncard = M}`. (Krzakala–Zdeborová, Exercise 4.1.)

## Main results

* `Finset.card_filter_powersetCard_card_inter`: how many `M`-subsets of `E` meet `T ⊆ E` in
  exactly `k` points;
* `SimpleGraph.real_uniformOn_adj`: two vertices are adjacent with probability `M / C(|V|, 2)`;
* `SimpleGraph.real_uniformOn_degree` and `SimpleGraph.tendsto_real_uniformOn_degree`: the degree
  of a vertex is hypergeometric, and Poisson of mean `c` when `2 M / |V| → c`;
* `SimpleGraph.real_uniformOn_dart_fst_mem`: the first end of a uniformly random dart of a finite
  graph is a vertex sampled with probability proportional to its degree.
-/

@[expose] public section

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Topology Nat

namespace Finset

/-- The number of `M`-subsets of `E` which meet `T ⊆ E` in exactly `k` points. -/
theorem card_filter_powersetCard_card_inter {α : Type*} [DecidableEq α] {E T : Finset α}
    (hT : T ⊆ E) {M k : ℕ} (hk : k ≤ M) :
    #{S ∈ E.powersetCard M | #(S ∩ T) = k} = (#T).choose k * (#E - #T).choose (M - k) := by
  rw [← card_sdiff_of_subset hT, ← card_powersetCard, ← card_powersetCard, ← card_product]
  have hdisj : ∀ {B : Finset α}, B ⊆ E \ T → Disjoint B T := fun hB =>
    sdiff_disjoint.mono_left hB
  refine card_nbij' (fun S => (S ∩ T, S \ T)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq] at hS
    obtain ⟨⟨hSE, hSM⟩, hSk⟩ := hS
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard]
    refine ⟨⟨inter_subset_right, hSk⟩, sdiff_subset_sdiff hSE subset_rfl, ?_⟩
    rw [card_sdiff, inter_comm, hSk, hSM]
  · rintro ⟨A, B⟩ hp
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at hp
    obtain ⟨⟨hA, hAk⟩, hB, hBk⟩ := hp
    simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq]
    refine ⟨⟨union_subset (hA.trans hT) (hB.trans sdiff_subset), ?_⟩, ?_⟩
    · rw [card_union_of_disjoint ((hdisj hB).symm.mono_left hA), hAk, hBk, Nat.add_sub_cancel' hk]
    · rw [union_inter_distrib_right, inter_eq_left.2 hA,
        disjoint_iff_inter_eq_empty.1 (hdisj hB), union_empty, hAk]
  · intro S _
    dsimp only
    rw [union_comm, sdiff_union_inter]
  · rintro ⟨A, B⟩ hp
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at hp
    obtain ⟨⟨hA, -⟩, hB, -⟩ := hp
    refine Prod.ext ?_ ?_ <;> dsimp only
    · rw [union_inter_distrib_right, inter_eq_left.2 hA,
        disjoint_iff_inter_eq_empty.1 (hdisj hB), union_empty]
    · rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.2 hA, empty_union,
        (hdisj hB).sdiff_eq_left]

end Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

section Dart

omit [DecidableEq V]

variable (G : SimpleGraph V) [DecidableRel G.Adj] [MeasurableSpace G.Dart]
  [MeasurableSingletonClass G.Dart]

/-- **The end of a random edge is a vertex sampled proportionally to its degree**
(Krzakala–Zdeborová, (4.11)): the first end of a uniformly random dart of `G` lies in `s` with
probability `∑_{v ∈ s} deg v / (2 |E|)`. -/
theorem real_uniformOn_dart_fst_mem (s : Finset V) :
    (uniformOn (Set.univ : Set G.Dart)).real {d | d.fst ∈ s} =
      (∑ v ∈ s, G.degree v : ℕ) / (2 * #G.edgeFinset : ℕ) := by
  classical
  have hcard : #{d : G.Dart | d.fst ∈ s} = ∑ v ∈ s, G.degree v := by
    refine (card_eq_sum_card_fiberwise (f := fun d : G.Dart => d.fst) (t := s)
      fun d hd => by simpa using hd).trans ?_
    refine sum_congr rfl fun v hv => ?_
    rw [← G.dart_fst_fiber_card_eq_degree v, filter_filter]
    exact congrArg card (filter_congr fun d _ => and_iff_right_of_imp fun h => h ▸ hv)
  rw [measureReal_def, uniformOn_univ, ← hcard, ← G.dart_card_eq_twice_card_edges,
    show {d : G.Dart | d.fst ∈ s} = ↑({d : G.Dart | d.fst ∈ s} : Finset G.Dart) by simp,
    Measure.count_apply_finset, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]

/-- **The degree of the end of a random edge** (Krzakala–Zdeborová, (4.12)): it equals `k` with
probability `k · #{v | deg v = k} / (2 |E|)`, the size-biased degree law. -/
theorem real_uniformOn_dart_degree_fst (k : ℕ) :
    (uniformOn (Set.univ : Set G.Dart)).real {d | G.degree d.fst = k} =
      (k * #{v | G.degree v = k} : ℕ) / (2 * #G.edgeFinset : ℕ) := by
  classical
  have h := G.real_uniformOn_dart_fst_mem {v | G.degree v = k}
  simp only [mem_filter, mem_univ, true_and] at h
  rw [h, sum_congr rfl (g := fun _ => k) fun v hv => (mem_filter.1 hv).2, sum_const,
    smul_eq_mul, mul_comm]

end Dart

open scoped Classical in
/-- Graphs with `M` edges are the same as `M`-subsets of the edges of the complete graph. -/
private theorem card_filter_edgeSet (M : ℕ) (P : Set (Sym2 V) → Prop)
    [DecidablePred fun S : Finset (Sym2 V) => P ↑S] :
    #{G : SimpleGraph V | G.edgeSet.ncard = M ∧ P G.edgeSet} =
      #(((⊤ : SimpleGraph V).edgeFinset.powersetCard M).filter
        fun S : Finset (Sym2 V) => P ↑S) := by
  have hsub : ∀ S ∈ (⊤ : SimpleGraph V).edgeFinset.powersetCard M,
      (fromEdgeSet (S : Set (Sym2 V))).edgeSet = S := fun S hS => by
    rw [edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
    intro e he
    have := (mem_powersetCard.1 hS).1 (mem_coe.1 he)
    rwa [mem_edgeFinset, edgeSet_top] at this
  refine card_bij' (fun G _ => G.edgeFinset) (fun S _ => fromEdgeSet ↑S) ?_ ?_ ?_ ?_
  · intro G hG
    obtain ⟨hGM, hGP⟩ := (mem_filter.1 hG).2
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨edgeFinset_mono le_top, ?_⟩, ?_⟩
    · rw [← hGM, ← coe_edgeFinset, Set.ncard_coe_finset]
    · rwa [coe_edgeFinset]
  · intro S hS
    obtain ⟨hS, hSP⟩ := mem_filter.1 hS
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [hsub S hS, Set.ncard_coe_finset]
    exact ⟨(mem_powersetCard.1 hS).2, hSP⟩
  · exact fun G _ => by simp
  · intro S hS
    rw [← coe_inj, coe_edgeFinset, hsub S (mem_filter.1 hS).1]

variable [MeasurableSpace (SimpleGraph V)] [MeasurableSingletonClass (SimpleGraph V)]

/-- **Probabilities in `G(V, M)`** are proportions among the `M`-subsets of the possible edges. -/
theorem real_uniformOn_ncard_edgeSet (M : ℕ) (P : Set (Sym2 V) → Prop)
    [DecidablePred fun S : Finset (Sym2 V) => P ↑S] :
    (uniformOn {G : SimpleGraph V | G.edgeSet.ncard = M}).real {G | P G.edgeSet} =
      #(((⊤ : SimpleGraph V).edgeFinset.powersetCard M).filter
        fun S : Finset (Sym2 V) => P ↑S) /
        ((Fintype.card V).choose 2).choose M := by
  classical
  set A := univ.filter fun G : SimpleGraph V => G.edgeSet.ncard = M with hA
  set B := univ.filter fun G : SimpleGraph V => P G.edgeSet with hB
  have hAB : A ∩ B = univ.filter fun G : SimpleGraph V => G.edgeSet.ncard = M ∧ P G.edgeSet :=
    (filter_and ..).symm
  have hAcard : #A = ((Fintype.card V).choose 2).choose M := by
    have h := card_filter_edgeSet (V := V) M fun _ => True
    simp only [and_true, filter_true, card_powersetCard, card_edgeFinset_top_eq_card_choose_two]
      at h
    exact h
  rw [show {G : SimpleGraph V | G.edgeSet.ncard = M} = ↑A by simp [hA],
    show {G : SimpleGraph V | P G.edgeSet} = ↑B by simp [hB], measureReal_def,
    uniformOn_apply_finset, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    hAB, card_filter_edgeSet, hAcard]

omit [DecidableEq V] in
/-- **The edge probability of `G(V, M)`** is `M / C(|V|, 2)`. -/
theorem real_uniformOn_adj {u v : V} (huv : u ≠ v) {M : ℕ}
    (hM : M ≤ (Fintype.card V).choose 2) :
    (uniformOn {G : SimpleGraph V | G.edgeSet.ncard = M}).real {G | G.Adj u v} =
      M / (Fintype.card V).choose 2 := by
  classical
  have h := real_uniformOn_ncard_edgeSet (V := V) M fun s => s(u, v) ∈ s
  simp only [mem_edgeSet] at h
  rw [h]
  rcases M.eq_zero_or_pos with rfl | hM0
  · simp [filter_singleton]
  set E := (⊤ : SimpleGraph V).edgeFinset with hE
  have hcardE : #E = (Fintype.card V).choose 2 := card_edgeFinset_top_eq_card_choose_two
  have hfilter : ((E.powersetCard M).filter fun S : Finset (Sym2 V) => s(u, v) ∈ (S : Set _)) =
      (E.powersetCard M).filter fun S => {s(u, v)} ⊆ S := filter_congr fun S _ => by simp
  rw [hfilter, card_filter_powersetCard_subset _ _ _ (by simpa [hE] using huv)
    (by rw [card_singleton]; omega), card_singleton, hcardE]
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n, (Fintype.card V).choose 2 = n + 1 :=
    ⟨(Fintype.card V).choose 2 - 1, by omega⟩
  rw [hn, Nat.add_sub_cancel, Nat.add_sub_cancel]
  have hpos : ((n + 1).choose (m + 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : m + 1 ≤ n + 1)).ne'
  rw [div_eq_div_iff hpos (by positivity)]
  exact_mod_cast ((mul_comm _ _).trans (Nat.add_one_mul_choose_eq n m)).trans (mul_comm _ _)

omit [DecidableEq V] in
/-- **The degree of a vertex in `G(V, M)` is hypergeometric**: among the `C(|V|, 2)` possible
edges, `|V| - 1` touch the vertex, and `M` are drawn. -/
theorem real_uniformOn_degree (v : V) {M k : ℕ} (hk : k ≤ M) :
    (uniformOn {G : SimpleGraph V | G.edgeSet.ncard = M}).real
        {G | (G.neighborSet v).ncard = k} =
      (Fintype.card V - 1).choose k *
          ((Fintype.card V).choose 2 - (Fintype.card V - 1)).choose (M - k) /
        ((Fintype.card V).choose 2).choose M := by
  classical
  have hinc : ∀ G : SimpleGraph V,
      (G.neighborSet v).ncard = (G.edgeSet ∩ (⊤ : SimpleGraph V).incidenceSet v).ncard := by
    intro G
    have h : G.edgeSet ∩ (⊤ : SimpleGraph V).incidenceSet v = G.incidenceSet v := by
      ext e
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, edgeSet_mono le_top h.1, h.2⟩⟩
    rw [h, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
      Nat.card_congr (G.incidenceSetEquivNeighborSet v)]
  simp_rw [hinc]
  rw [real_uniformOn_ncard_edgeSet M
    fun s => (s ∩ (⊤ : SimpleGraph V).incidenceSet v).ncard = k]
  set E := (⊤ : SimpleGraph V).edgeFinset with hE
  set T := (⊤ : SimpleGraph V).incidenceFinset v with hT
  have hTE : T ⊆ E := fun e he => by
    rw [hT, mem_incidenceFinset] at he
    exact mem_edgeFinset.2 he.1
  have hcardT : #T = Fintype.card V - 1 := by
    rw [hT, card_incidenceFinset_eq_degree]
    exact IsRegularOfDegree.top v
  have hfilter : ((E.powersetCard M).filter fun S : Finset (Sym2 V) =>
        ((S : Set (Sym2 V)) ∩ (⊤ : SimpleGraph V).incidenceSet v).ncard = k) =
      (E.powersetCard M).filter fun S => #(S ∩ T) = k := filter_congr fun S _ => by
    rw [show (S : Set (Sym2 V)) ∩ (⊤ : SimpleGraph V).incidenceSet v = ↑(S ∩ T) by
      rw [coe_inter, hT, coe_incidenceFinset], Set.ncard_coe_finset]
  rw [hfilter, card_filter_powersetCard_card_inter hTE hk, hcardT,
    card_edgeFinset_top_eq_card_choose_two, Nat.cast_mul]

end SimpleGraph

namespace SimpleGraph

/-- **The degrees of a sparse `G(V, M)` are asymptotically Poisson** (Krzakala–Zdeborová,
Exercise 4.1): along finite vertex sets with `|V| → ∞` and `2 M / |V| → c > 0`, the probability
that a vertex has `k` neighbours tends to `e^{-c} c^k / k!`. -/
theorem tendsto_real_uniformOn_degree {ι : Type*} {l : Filter ι} {V : ι → Type*}
    [∀ i, Fintype (V i)] [∀ i, MeasurableSpace (SimpleGraph (V i))]
    [∀ i, MeasurableSingletonClass (SimpleGraph (V i))] {M : ι → ℕ} {c : ℝ} (hc : 0 < c)
    (hV : Tendsto (fun i => Fintype.card (V i)) l atTop)
    (h : Tendsto (fun i => (2 * M i : ℝ) / Fintype.card (V i)) l (𝓝 c)) (v : ∀ i, V i)
    (k : ℕ) :
    Tendsto (fun i => (uniformOn {G : SimpleGraph (V i) | G.edgeSet.ncard = M i}).real
        {G | (G.neighborSet (v i)).ncard = k}) l (𝓝 (Real.exp (-c) * c ^ k / k !)) := by
  set N : ι → ℕ := fun i => Fintype.card (V i) with hN
  have hNR : Tendsto (fun i => (N i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hV
  have hcast : ∀ i, (((N i).choose 2 : ℕ) : ℝ) = N i * (N i - 1) / 2 := fun i =>
    Nat.cast_choose_two ℝ (N i)
  have hM : Tendsto M l atTop := by
    refine (tendsto_natCast_atTop_iff (R := ℝ)).1 ?_
    refine (h.pos_mul_atTop hc (hNR.atTop_div_const two_pos)).congr' ?_
    filter_upwards [hNR.eventually_gt_atTop 0] with i hi
    have : (Fintype.card (V i) : ℝ) ≠ 0 := hi.ne'
    simp only [hN]
    field_simp
  have hKL : ∀ i, N i - 1 ≤ (N i).choose 2 := fun i => by
    cases N i with
    | zero => simp
    | succ n => simp [Nat.choose_succ_succ']
  have hML : ∀ᶠ i in l, M i ≤ (N i).choose 2 := by
    filter_upwards [h.eventually_le_const (lt_add_one c), hNR.eventually_ge_atTop (c + 2)]
      with i h1 h2
    have hn : (0 : ℝ) < N i := by linarith
    rw [div_le_iff₀ hn] at h1
    have h3 : (M i : ℝ) ≤ (((N i).choose 2 : ℕ) : ℝ) := by
      rw [hcast]
      nlinarith [mul_le_mul_of_nonneg_left (by linarith : c + 1 ≤ (N i : ℝ) - 1) hn.le]
    exact_mod_cast h3
  have hratio : Tendsto (fun i => ((N i - 1 : ℕ) : ℝ) * M i / ((N i).choose 2 : ℕ)) l (𝓝 c) := by
    refine h.congr' ?_
    filter_upwards [hNR.eventually_gt_atTop 1] with i hi
    have h0 : (N i : ℝ) ≠ 0 := by positivity
    have h1 : (N i : ℝ) - 1 ≠ 0 := (sub_pos.2 hi).ne'
    have h2 : 1 ≤ N i := by exact_mod_cast hi.le
    rw [hcast, Nat.cast_sub h2, Nat.cast_one]
    simp only [hN] at h0 h1 ⊢
    field_simp
  refine (tendsto_choose_mul_choose_div_choose ((tendsto_sub_atTop_nat 1).comp hV) hM
    (.of_forall hKL) hML hratio k).congr' ?_
  filter_upwards [hM.eventually_ge_atTop k] with i hi
  rw [real_uniformOn_degree (v i) hi]
  rfl

end SimpleGraph
