/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.BallTree
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm

/-!
# Degrees and local structure of the binomial random graph

Facts about `G(V, p)` (`SimpleGraph.binomialRandom`), used for the cavity method on sparse random
graphs (Krzakala–Zdeborová, Section 4.3.1).

## Main results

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

end SimpleGraph
