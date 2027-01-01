/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Clique.Triangle.Count
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Clique
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.TriangleCount

/-!
# A lower bound for the upper tail of the number of triangles in a random graph

Let `Z` be the number of triangles in the binomial random graph `G(V, p)` with `n` vertices. A
clique with `k` vertices contains `C(k, 3)` triangles, and it is present with probability
`p ^ C(k, 2)`. If `k` is a large multiple of `n p`, then the clique alone has more than
`E Z + a (n p)³` triangles. So this event has probability at least `exp (-c (n p)² log (1 / p))`.

The clique must fit into the graph, so `n` must be at least a multiple of `n p`. Without such a
condition the bound fails: for `6 a p³ ≥ 1` the graph never has more than `a (n p)³` triangles.

## Main results

* `SimpleGraph.IsClique.choose_le_card_cliqueFinset`: a clique with `k` vertices contains `C(k, r)`
  cliques with `r` vertices.
* `SimpleGraph.exp_le_measureReal_integral_triangleCount_add_lt`: the lower bound.
* `SimpleGraph.not_mul_pow_lt_triangleCount`: the condition on `p` cannot be omitted.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 6.15.
-/

public section

open MeasureTheory ProbabilityTheory unitInterval Real Finset
open scoped SimpleGraph

namespace SimpleGraph

variable {V : Type*} [Fintype V] {p : I}

/-- A clique with `k` vertices contains `C(k, r)` cliques with `r` vertices. -/
theorem IsClique.choose_le_card_cliqueFinset [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {s : Finset V} (hs : G.IsClique (s : Set V)) (r : ℕ) :
    (#s).choose r ≤ #(G.cliqueFinset r) := by
  rw [← card_powersetCard]
  refine card_le_card fun t ht ↦ ?_
  obtain ⟨hts, hr⟩ := mem_powersetCard.1 ht
  exact mem_cliqueFinset_iff.2 ((isNClique_iff _).2 ⟨hs.subset (coe_subset.2 hts), hr⟩)

/-- The number of triangles is at most `n³ / 6`. -/
private theorem choose_three_le (n : ℕ) : (n.choose 3 : ℝ) ≤ n ^ 3 / 6 := by
  simpa [Nat.factorial] using Nat.choose_le_pow_div (α := ℝ) 3 n

/-- `C(j + 2, 3) > j³ / 6`. -/
private theorem pow_div_lt_choose_three (j : ℕ) (hj : 0 < j) :
    (j : ℝ) ^ 3 / 6 < ((j + 2).choose 3 : ℝ) := by
  have h : j ^ 3 < 6 * (j + 2).choose 3 := by
    have h1 := Nat.pow_sub_lt_descFactorial (n := j + 2) (k := 3) (by norm_num) (by omega)
    rwa [Nat.descFactorial_eq_factorial_mul_choose] at h1
  rw [div_lt_iff₀' (by norm_num)]
  exact mod_cast h

/-- **A lower bound for the upper tail of the number of triangles** in `G(V, p)` with `n`
vertices. Let `n p ≥ 1`, let `b³ ≥ 1 + 6 a` with `a ≥ 0`, and let `⌈b n p⌉ + 2 ≤ n`. Then
`P (Z > E Z + a (n p)³) ≥ exp (-((b + 3)² / 2) (n p)² log (1 / p))`. -/
theorem exp_le_measureReal_integral_triangleCount_add_lt {a b : ℝ} (ha : 0 ≤ a)
    (hb : 1 + 6 * a ≤ b ^ 3) (hp : 1 ≤ Fintype.card V * (p : ℝ))
    (hn : ⌈b * (Fintype.card V * p)⌉₊ + 2 ≤ Fintype.card V) :
    exp (-((b + 3) ^ 2 / 2 * (Fintype.card V * (p : ℝ)) ^ 2 * log (1 / p))) ≤
      G(V, p).real {G : SimpleGraph V |
        (∫ H : SimpleGraph V, (H.triangleCount : ℝ) ∂G(V, p)) +
          a * (Fintype.card V * (p : ℝ)) ^ 3 < G.triangleCount} := by
  classical
  set x : ℝ := Fintype.card V * p with hx
  have hb0 : 0 < b := by
    by_contra! h
    linarith [Odd.pow_nonpos (by decide : Odd 3) h]
  have hx0 : 0 < x := one_pos.trans_le hp
  have hp0 : 0 < (p : ℝ) := by
    refine p.property.1.lt_of_ne fun h ↦ hx0.ne' ?_
    rw [hx, ← h, mul_zero]
  have hj : 0 < ⌈b * x⌉₊ := Nat.ceil_pos.2 (mul_pos hb0 hx0)
  obtain ⟨s, -, hs⟩ := exists_subset_card_eq (s := (univ : Finset V)) (hn.trans_eq card_univ.symm)
  -- The clique is present with a probability of at least the left-hand side.
  have hk : (((⌈b * x⌉₊ + 2).choose 2 : ℕ) : ℝ) ≤ (b + 3) ^ 2 / 2 * x ^ 2 := by
    have h1 : ((⌈b * x⌉₊ + 2 : ℕ) : ℝ) ≤ (b + 3) * x := by
      push_cast
      linarith [Nat.ceil_lt_add_one (mul_pos hb0 hx0).le]
    have h2 := Nat.choose_le_pow_div (α := ℝ) 2 (⌈b * x⌉₊ + 2)
    refine h2.trans ?_
    rw [Nat.factorial_two, Nat.cast_ofNat, div_mul_eq_mul_div, ← mul_pow]
    gcongr
  have hclique := binomialRandom_real_setOf_isClique p s
  rw [hs, ← exp_log hp0, ← exp_natCast_mul] at hclique
  refine (exp_le_exp.2 ?_).trans (hclique.symm.le.trans (measureReal_mono fun G hG ↦ ?_))
  · rw [one_div, log_inv, mul_neg, neg_neg]
    exact mul_le_mul_of_nonpos_right hk (log_nonpos hp0.le p.property.2)
  -- The clique has enough triangles.
  have h1 : (((⌈b * x⌉₊ + 2).choose 3 : ℕ) : ℝ) ≤ G.triangleCount := by
    rw [triangleCount_eq_card_cliqueFinset, ← hs]
    exact Nat.cast_le.2 (IsClique.choose_le_card_cliqueFinset hG 3)
  refine lt_of_lt_of_le ?_ h1
  refine lt_of_le_of_lt ?_ (pow_div_lt_choose_three _ hj)
  have h2 : (b * x) ^ 3 ≤ (⌈b * x⌉₊ : ℝ) ^ 3 := by
    gcongr
    exact Nat.le_ceil _
  have h3 : ∫ H : SimpleGraph V, (H.triangleCount : ℝ) ∂G(V, p) ≤ x ^ 3 / 6 := by
    rw [integral_triangleCount, hx, mul_pow, mul_div_right_comm]
    gcongr
    exact choose_three_le _
  have h4 : (1 + 6 * a) * x ^ 3 ≤ b ^ 3 * x ^ 3 := by gcongr
  rw [mul_pow] at h2
  linarith

/-- **The edge probability must be small.** If `6 a p³ ≥ 1`, then a graph with `n` vertices never
has more than `a (n p)³` triangles. So the lower bound
`SimpleGraph.exp_le_measureReal_integral_triangleCount_add_lt` does not hold for all `p ≥ 1 / n`. -/
theorem not_mul_pow_lt_triangleCount {a : ℝ} (ha : 1 ≤ 6 * a * (p : ℝ) ^ 3) (G : SimpleGraph V) :
    ¬a * (Fintype.card V * (p : ℝ)) ^ 3 < G.triangleCount := by
  classical
  have h1 : (G.triangleCount : ℝ) ≤ (Fintype.card V : ℝ) ^ 3 / 6 := by
    refine le_trans (Nat.cast_le.2 ?_) (choose_three_le _)
    rw [triangleCount_eq_card_cliqueFinset]
    exact card_cliqueFinset_le
  have h2 : (Fintype.card V : ℝ) ^ 3 * 1 ≤ (Fintype.card V : ℝ) ^ 3 * (6 * a * (p : ℝ) ^ 3) := by
    gcongr
  rw [mul_pow]
  linarith

end SimpleGraph
