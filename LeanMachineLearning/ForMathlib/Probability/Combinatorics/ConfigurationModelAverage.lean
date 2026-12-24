/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.SubfamilyAverage
public import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.BallCard
public import LeanMachineLearning.ForMathlib.Probability.Combinatorics.ConfigurationModelGraph

/-!
# Averages of local quantities in the configuration model

The graph of a uniform pairing of a `d`-regular configuration model looks, around most vertices,
like the `d`-regular tree. Consequently the average over the vertices of any bounded quantity which
is nearly determined by a tree-like regular ball converges to its value on the tree. The statement
holds for the average over any family of pairings of density bounded below, so that it applies to
the pairings conditioned to give a simple graph.

## Main results

* `Finpartition.Pairing.tendsto_sum_card_degree_graph_lt_div`: the graph of a uniform pairing has
  `o(n)` vertices of degree less than `d`;
* `Finpartition.Pairing.eventually_card_pos`: eventually there is a pairing and a vertex;
* `Finpartition.Pairing.tendsto_sum_sum_graph_div`: the limit of the average of a local quantity.
-/

@[expose] public section

open Finset Filter
open scoped Topology

namespace Finpartition.Pairing

variable {I : Type*} {l : Filter I} {V H : I → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]

/-- **The graph of a pairing is nearly regular**: for `d`-regular configuration models with
`n → ∞` vertices, the expected proportion of vertices of degree less than `d` in the graph of a
uniform pairing tends to `0`, since there are `O(1)` loops and double edges. -/
theorem tendsto_sum_card_degree_graph_lt_div (vert : ∀ i, H i → V i) {d : ℕ}
    (hd : ∀ i v, #{h | vert i h = v} = d) (hd1 : 1 ≤ d)
    (hn : Tendsto (fun i => Fintype.card (V i)) l atTop)
    (hH : ∀ᶠ i in l, Even (Fintype.card (H i))) :
    Tendsto (fun i => (∑ P : Pairing (univ : Finset (H i)),
          (#{v | (graph (vert i) P).degree v < d} : ℝ)) /
        (Fintype.card (Pairing (univ : Finset (H i))) * Fintype.card (V i))) l (𝓝 0) := by
  have h1 := tendsto_sum_card_loops_div_card (vert := vert) (n := fun i => Fintype.card (V i)) hd
    (fun _ => rfl) hn hd1 hH
  have h2 := tendsto_sum_card_parallel_div_card (vert := vert) (n := fun i => Fintype.card (V i)) hd
    (fun _ => rfl) hn hd1 hH
  have hinv : Tendsto (fun i => (Fintype.card (V i) : ℝ)⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn)
  have h3 := (h1.add (h2.const_mul 2)).mul hinv
  rw [mul_zero] at h3
  refine squeeze_zero (fun i => by positivity) (fun i => ?_) h3
  rw [← mul_div_assoc, ← add_div, ← div_eq_mul_inv, div_div, mul_sum, ← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun P _ => ?_) (by positivity)
  have h := card_filter_degree_graph_lt_le (vert i) P
  simp only [hd] at h
  exact_mod_cast h

omit [∀ i, DecidableEq (V i)] in
/-- For an even number of half-edges and a growing number of vertices, eventually there is a
pairing and a vertex. -/
theorem eventually_card_pos (hn : Tendsto (fun i => Fintype.card (V i)) l atTop)
    (hH : ∀ᶠ i in l, Even (Fintype.card (H i))) :
    ∀ᶠ i in l, (0 : ℝ) < Fintype.card (Pairing (univ : Finset (H i))) ∧
      (0 : ℝ) < Fintype.card (V i) := by
  filter_upwards [hH, hn.eventually_gt_atTop 0] with i hi hni
  exact ⟨Nat.cast_pos.2 (Nat.pos_of_ne_zero (card_ne_zero_of_even (by rwa [card_univ]))),
    Nat.cast_pos.2 hni⟩

open scoped Classical in
/-- The sum over the vertices of the deviations of a local quantity: a vertex with a large deviation
has a ball which is not a tree, or is within distance `k` of a vertex of degree less than `d`. -/
private theorem sum_abs_sub_le_of_isTree_ball {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] {d k : ℕ} (hdeg : ∀ w, G.degree w ≤ d) {F : W → ℝ} {m C ε : ℝ}
    (hC0 : 0 ≤ C) (hε : 0 ≤ ε)
    (hC : ∀ v, |F v - m| ≤ C)
    (hloc : ∀ v, (G.induce {w | G.edist v w ≤ ((k + 1 : ℕ) : ℕ∞)}).IsTree →
      (∀ w, G.edist v w ≤ (k : ℕ∞) → G.degree w = d) → |F v - m| ≤ ε) :
    ∑ v, |F v - m| ≤ Fintype.card W * ε +
      C * #{v | ¬(G.induce {w | G.edist v w ≤ ((k + 1 : ℕ) : ℕ∞)}).IsTree} +
        C * ((∑ j ∈ range (k + 1), d ^ j : ℕ) * #{v | G.degree v < d}) := by
  set B : Finset W := {v | G.degree v < d} with hB
  have hite (p : Prop) [Decidable p] : (0 : ℝ) ≤ C * if p then 1 else 0 :=
    mul_nonneg hC0 (by split_ifs <;> norm_num)
  have hv (v : W) : |F v - m| ≤ ε +
      C * (if ¬(G.induce {w | G.edist v w ≤ ((k + 1 : ℕ) : ℕ∞)}).IsTree then 1 else 0) +
      C * (if ∃ w ∈ B, G.edist w v ≤ (k : ℕ∞) then 1 else 0) := by
    by_cases htree : (G.induce {w | G.edist v w ≤ ((k + 1 : ℕ) : ℕ∞)}).IsTree
    swap
    · rw [ite_eq_left htree, mul_one]
      linarith [hite (∃ w ∈ B, G.edist w v ≤ (k : ℕ∞)), hC v]
    by_cases hw : ∃ w ∈ B, G.edist w v ≤ (k : ℕ∞)
    · rw [ite_eq_left hw, mul_one]
      linarith [hite (¬(G.induce {w | G.edist v w ≤ ((k + 1 : ℕ) : ℕ∞)}).IsTree), hC v]
    rw [ite_eq_right (not_not_intro htree), ite_eq_right hw, mul_zero, add_zero, add_zero]
    exact hloc v htree fun w hw' => le_antisymm (hdeg w) (not_lt.1 fun h =>
      hw ⟨w, mem_filter.2 ⟨mem_univ _, h⟩, by rwa [SimpleGraph.edist_comm]⟩)
  refine (sum_le_sum fun v _ => hv v).trans ?_
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, sum_boole]
  rw [mul_comm ((_ : ℕ) : ℝ) (#B : ℝ)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (by exact_mod_cast G.card_filter_exists_edist_le_le hdeg B k) hC0)

open scoped Classical in
/-- In `d`-regular configuration models with `n → ∞` vertices, the expected proportion of vertices
whose ball of radius `r` is not a tree tends to `0`. -/
private theorem tendsto_sum_card_not_isTree_ball_div (vert : ∀ i, H i → V i) {d : ℕ}
    (hd : ∀ i v, #{h | vert i h = v} = d) (hd1 : 1 ≤ d)
    (hn : Tendsto (fun i => Fintype.card (V i)) l atTop)
    (hH : ∀ᶠ i in l, Even (Fintype.card (H i))) (r : ℕ) :
    Tendsto (fun i => (∑ P : Pairing (univ : Finset (H i)), (#{v | ¬((graph (vert i) P).induce
        {w | (graph (vert i) P).edist v w ≤ (r : ℕ∞)}).IsTree} : ℝ)) /
      (Fintype.card (Pairing (univ : Finset (H i))) * Fintype.card (V i))) l (𝓝 0) := by
  have hHn (i : I) : Fintype.card (V i) ≤ Fintype.card (H i) := by
    rw [card_eq_mul_of_regular (vert i) (hd i)]
    exact Nat.le_mul_of_pos_right _ hd1
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  have htree := eventually_forall_ncard_not_isTree_ball_div_card_lt (l := l) vert
    (fun i v => (hd i v).le) r (C := 1) (.of_forall fun i => by
      rw [one_mul, Nat.card_eq_fintype_card]
      exact_mod_cast hHn i) (tendsto_atTop_mono hHn hn) (half_pos hδ)
  filter_upwards [htree, eventually_card_pos hn hH] with i hi ⟨hN, hni⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (sum_nonneg fun _ _ =>
    Nat.cast_nonneg _) (mul_pos hN hni).le), div_lt_iff₀ (mul_pos hN hni)]
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right (half_lt_self hδ) (mul_pos hN hni))
  calc _ = ∑ v, ({P : Pairing (univ : Finset (H i)) | ¬((graph (vert i) P).induce
          {w | (graph (vert i) P).edist v w ≤ (r : ℕ∞)}).IsTree}.ncard : ℝ) := by
        simp only [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, card_filter, Nat.cast_sum]
        exact sum_comm
    _ ≤ _ := (sum_le_card_nsmul _ _ (δ / 2 * Fintype.card (Pairing (univ : Finset (H i))))
      fun v _ => ((div_lt_iff₀ hN).1 (hi v)).le).trans_eq (by
        rw [card_univ, nsmul_eq_mul]
        ring)

/-- **Averages of local quantities in the configuration model**: take `d`-regular models, `d ≥ 1`,
with `n → ∞` vertices, sets `S i` of pairings of density at least `c > 0`, and vertex quantities
`f i G v` with `|f i G v - m| ≤ C` on the graphs of pairings.  Suppose that for every `ε > 0` there
is a radius `k` such that `|f i G v - m| ≤ ε` whenever the degrees of `G` are at most `d`, the ball
of radius `k + 1` around `v` is a tree, and the degrees are `d` within distance `k`.  Then the
average of `f` over the vertices and the pairings in `S i` tends to `m`.

Informal proof: a vertex for which the condition fails either has a ball which is not a tree, or is
within distance `k` of one of the `o(n)` vertices of degree less than `d`; both have vanishing
proportion on average over all pairings, hence also over `S i`. -/
theorem tendsto_sum_sum_graph_div (vert : ∀ i, H i → V i) {d : ℕ}
    (hd : ∀ i v, #{h | vert i h = v} = d) (hd1 : 1 ≤ d)
    (hn : Tendsto (fun i => Fintype.card (V i)) l atTop)
    (hH : ∀ᶠ i in l, Even (Fintype.card (H i)))
    (S : ∀ i, Finset (Pairing (univ : Finset (H i)))) {c : ℝ} (hc : 0 < c)
    (hS : ∀ᶠ i in l, c * Fintype.card (Pairing (univ : Finset (H i))) ≤ #(S i))
    (f : ∀ i, SimpleGraph (V i) → V i → ℝ) {m C : ℝ}
    (hC : ∀ i (P : Pairing (univ : Finset (H i))) v, |f i (graph (vert i) P) v - m| ≤ C)
    (hloc : ∀ ε > 0, ∃ k : ℕ, ∀ i (G : SimpleGraph (V i)) [DecidableRel G.Adj] (v : V i),
      (∀ w, G.degree w ≤ d) → (G.induce {w | G.edist v w ≤ ((k + 1 : ℕ) : ℕ∞)}).IsTree →
      (∀ w, G.edist v w ≤ (k : ℕ∞) → G.degree w = d) → |f i G v - m| ≤ ε) :
    Tendsto (fun i => (∑ P ∈ S i, ∑ v, f i (graph (vert i) P) v) /
      (#(S i) * Fintype.card (V i))) l (𝓝 m) := by
  classical
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨k, hk⟩ := hloc (ε / 2) (by positivity)
  set s : ℕ := ∑ j ∈ range (k + 1), d ^ j with hs
  set C' : ℝ := max C 0 with hC'
  -- the two kinds of vertices where the tree value may fail
  set nt : ∀ i, Pairing (univ : Finset (H i)) → ℝ := fun i P =>
    #{v | ¬((graph (vert i) P).induce
      {w | (graph (vert i) P).edist v w ≤ ((k + 1 : ℕ) : ℕ∞)}).IsTree} with hnt
  set bad : ∀ i, Pairing (univ : Finset (H i)) → ℝ := fun i P =>
    #{v | (graph (vert i) P).degree v < d} with hbad
  have hpoint (i : I) (P : Pairing (univ : Finset (H i))) :
      ∑ v, |f i (graph (vert i) P) v - m| ≤
        Fintype.card (V i) * (ε / 2) + C' * nt i P + C' * (s * bad i P) := by
    have hdeg (v : V i) : (graph (vert i) P).degree v ≤ d :=
      (degree_graph_le (vert i) P v).trans_eq (hd i v)
    exact sum_abs_sub_le_of_isTree_ball (graph (vert i) P) hdeg (le_max_right C 0)
      (half_pos hε).le (fun v => (hC i P v).trans (le_max_left _ _))
      fun v htree h => hk i _ v hdeg htree h
  -- both proportions vanish over all pairings, hence over `S i`
  have hbad0 := tendsto_sum_div_card_mul_of_mul_card_le (l := l) (h := bad)
    (fun _ _ => Nat.cast_nonneg _) (a := fun i => (Fintype.card (V i) : ℝ))
    (fun _ => Nat.cast_nonneg _) hc hS (tendsto_sum_card_degree_graph_lt_div vert hd hd1 hn hH)
  have hnt1 := tendsto_sum_div_card_mul_of_mul_card_le (l := l) (h := nt)
    (fun _ _ => Nat.cast_nonneg _) (a := fun i => (Fintype.card (V i) : ℝ))
    (fun _ => Nat.cast_nonneg _) hc hS
    (tendsto_sum_card_not_isTree_ball_div vert hd hd1 hn hH (k + 1))
  have herr := (hnt1.const_mul C').add (hbad0.const_mul (C' * s))
  rw [mul_zero, mul_zero, add_zero] at herr
  filter_upwards [herr.eventually_lt_const (half_pos hε), hS, eventually_card_pos hn hH]
    with i hi hSi ⟨hN, hni⟩
  have hSpos : (0 : ℝ) < #(S i) := (mul_pos hc hN).trans_le hSi
  have hpos := mul_pos hSpos hni
  have hsum : |∑ P ∈ S i, ∑ v, f i (graph (vert i) P) v - #(S i) * Fintype.card (V i) * m| ≤
      #(S i) * (Fintype.card (V i) * (ε / 2)) + C' * ∑ P ∈ S i, nt i P +
        C' * s * ∑ P ∈ S i, bad i P := by
    have heq : ∑ P ∈ S i, ∑ v, f i (graph (vert i) P) v - #(S i) * Fintype.card (V i) * m =
        ∑ P ∈ S i, ∑ v, (f i (graph (vert i) P) v - m) := by
      simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
      ring
    rw [heq]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun P _ =>
      (abs_sum_le_sum_abs _ _).trans (hpoint i P)).trans_eq ?_)
    rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum, mul_sum]
    exact congrArg _ (sum_congr rfl fun P _ => by ring)
  simp only [Real.dist_eq, div_sub' hpos.ne', abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_lt_iff₀ hpos] at hi
  linarith

end Finpartition.Pairing
