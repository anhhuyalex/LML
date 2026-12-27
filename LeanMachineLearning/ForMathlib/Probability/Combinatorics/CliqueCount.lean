/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
import LeanMachineLearning.ForMathlib.Probability.Independence.IntegralIndepFun
import LeanMachineLearning.ForMathlib.Probability.Moments.OverlappingProducts
import TauCeti.Data.Finset.Powerset
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic

/-!
# The number of cliques of the binomial random graph

The number of cliques with `r` vertices is the sum, over the sets of `r` vertices, of the product
of the indicators of their `r.choose 2` edges. In the binomial random graph `G(V, p)` this gives its
mean and its variance.

## Main results

* `SimpleGraph.ncard_cliqueSet_eq_sum_prod`: the number of cliques as a sum of products.
* `SimpleGraph.integral_ncard_cliqueSet_binomialRandom`,
  `SimpleGraph.variance_ncard_cliqueSet_binomialRandom`: the mean and the variance, for all `r`.
* `SimpleGraph.variance_ncard_cliqueSet_three_binomialRandom`: the variance of the number of
  triangles.

## References

* R. van Handel, *Probability in High Dimension*, Problem 9.8(a).
-/

open MeasureTheory ProbabilityTheory Finset unitInterval

public section

namespace Finset

variable {V : Type*} [DecidableEq V]

/-- A finite set of `n` elements has `n.choose 2` pairs of different elements. -/
theorem card_filter_not_isDiag_sym2 (s : Finset V) :
    #{e ∈ s.sym2 | ¬e.IsDiag} = (#s).choose 2 := by
  rw [← Sym2.card_image_offDiag]
  congr 1
  ext e
  induction e with
  | _ a b => simp [and_comm, and_assoc]; grind

/-- The pairs of elements of `s ∩ t` are the pairs that belong to both `s` and `t`. -/
theorem filter_not_isDiag_sym2_inter (s t : Finset V) :
    ({e ∈ (s ∩ t).sym2 | ¬e.IsDiag} : Finset (Sym2 V)) =
      {e ∈ s.sym2 | ¬e.IsDiag} ∩ {e ∈ t.sym2 | ¬e.IsDiag} := by
  ext e
  simp only [mem_filter, mem_inter, mem_sym2_iff]
  grind

end Finset

namespace SimpleGraph

variable {V : Type*}

open scoped Classical in
/-- The number of cliques with `r` vertices, as a sum over the sets of `r` vertices. -/
theorem ncard_cliqueSet_eq_sum_prod [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    ((G.cliqueSet r).ncard : ℝ) = ∑ τ ∈ powersetCard r univ, ∏ e ∈ τ.sym2 with ¬e.IsDiag,
      G.edgeSet.indicator 1 e := by
  have h (τ : Finset V) : ∏ e ∈ τ.sym2 with ¬e.IsDiag, G.edgeSet.indicator (1 : Sym2 V → ℝ) e =
      if G.IsClique τ then 1 else 0 := by
    have hiff : G.IsClique τ ↔ ∀ e ∈ ({e ∈ τ.sym2 | ¬e.IsDiag} : Finset _), e ∈ G.edgeSet := by
      refine ⟨fun h e ↦ ?_, fun h a ha b hb hab ↦ ?_⟩
      · induction e with
        | _ a b => simpa using fun ha hb hab ↦ h ha hb hab
      · exact h s(a, b) (by simp_all)
    simp only [Set.indicator_apply, Pi.one_apply, prod_boole, hiff]
    congr
  simp only [h, sum_boole]
  rw [← Set.ncard_coe_finset]
  congr 2
  ext τ
  simp [mem_cliqueSet_iff, isNClique_iff, and_comm]

variable [Finite V] {p : I}

/-- The indicators of the edges of `G(V, p)` are independent. -/
theorem iIndepFun_indicator_edgeSet_binomialRandom :
    iIndepFun (fun (e : Sym2 V) (G : SimpleGraph V) ↦ G.edgeSet.indicator (1 : Sym2 V → ℝ) e)
      G(V, p) := by
  classical
  have h := (iIndepFun_mem_edgeSet_binomialRandom (V := V) p).comp
    (fun _ q ↦ if q then (1 : ℝ) else 0) fun _ ↦ .of_discrete
  convert h using 3 with e
  simp [Set.indicator_apply]

/-- The probability of an edge, as the mean of its indicator; it vanishes on the diagonal. -/
theorem integral_indicator_edgeSet_binomialRandom {e : Sym2 V} (he : ¬e.IsDiag) :
    ∫ G, G.edgeSet.indicator (1 : Sym2 V → ℝ) e ∂G(V, p) = p := by
  induction e with
  | _ u v =>
    have h : (fun G : SimpleGraph V ↦ G.edgeSet.indicator (1 : Sym2 V → ℝ) s(u, v)) =
        {G : SimpleGraph V | G.Adj u v}.indicator 1 := by
      ext G
      by_cases h : G.Adj u v <;> simp [h]
    rw [h, integral_indicator_one (Set.toFinite _).measurableSet,
      binomialRandom_real_setOf_adj p (by simpa using he)]

/-- The probability that all pairs in a finite set of edges are present. -/
theorem prod_integral_indicator_edgeSet_binomialRandom {F : Finset (Sym2 V)}
    (hF : ∀ e ∈ F, ¬e.IsDiag) :
    ∏ e ∈ F, ∫ G, G.edgeSet.indicator (1 : Sym2 V → ℝ) e ∂G(V, p) = (p : ℝ) ^ #F := by
  rw [prod_congr rfl fun e he ↦ integral_indicator_edgeSet_binomialRandom (hF e he), prod_const]

/-- **The expected number of cliques** with `r` vertices in `G(V, p)`. -/
theorem integral_ncard_cliqueSet_binomialRandom (r : ℕ) :
    ∫ G, ((G.cliqueSet r).ncard : ℝ) ∂G(V, p) =
      (Nat.card V).choose r * (p : ℝ) ^ r.choose 2 := by
  classical
  have := Fintype.ofFinite V
  simp only [ncard_cliqueSet_eq_sum_prod, Nat.card_eq_fintype_card]
  rw [integral_finsetSum _ fun _ _ ↦ .of_finite]
  rw [← card_univ, ← card_powersetCard, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun τ hτ ↦ ?_
  rw [iIndepFun_indicator_edgeSet_binomialRandom.integral_finsetProd _
    fun _ _ ↦ Measurable.of_discrete.aemeasurable,
    prod_integral_indicator_edgeSet_binomialRandom fun e he ↦ (mem_filter.1 he).2,
    card_filter_not_isDiag_sym2, (mem_powersetCard.1 hτ).2]

/-- **The variance of the number of cliques** with `r` vertices in `G(V, p)`: two cliques with `m`
common vertices have `m.choose 2` common edges. -/
theorem variance_ncard_cliqueSet_binomialRandom (r : ℕ) :
    Var[fun G ↦ ((G.cliqueSet r).ncard : ℝ); G(V, p)] =
      (Nat.card V).choose r * ∑ m ∈ range (r + 1),
        (r.choose m * (Nat.card V - r).choose (r - m) : ℕ) *
          ((p : ℝ) ^ (2 * r.choose 2 - m.choose 2) - (p : ℝ) ^ (2 * r.choose 2)) := by
  classical
  have := Fintype.ofFinite V
  simp only [ncard_cliqueSet_eq_sum_prod, Nat.card_eq_fintype_card]
  rw [iIndepFun_indicator_edgeSet_binomialRandom.variance_sum_prod_eq
    (fun _ ↦ Measurable.of_discrete.aemeasurable)
    (fun e ↦ .of_forall fun G ↦ by by_cases h : e ∈ G.edgeSet <;> simp [h])]
  rw [← card_univ, ← card_powersetCard, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun τ hτ ↦ ?_
  have hτr := (mem_powersetCard.1 hτ).2
  have hterm : ∀ τ' ∈ powersetCard r (univ : Finset V),
      ∏ e ∈ {e ∈ τ.sym2 | ¬e.IsDiag} ∪ {e ∈ τ'.sym2 | ¬e.IsDiag},
          ∫ G, G.edgeSet.indicator (1 : Sym2 V → ℝ) e ∂G(V, p) -
        (∏ e ∈ τ.sym2 with ¬e.IsDiag, ∫ G, G.edgeSet.indicator (1 : Sym2 V → ℝ) e ∂G(V, p)) *
          ∏ e ∈ τ'.sym2 with ¬e.IsDiag, ∫ G, G.edgeSet.indicator (1 : Sym2 V → ℝ) e ∂G(V, p) =
      (p : ℝ) ^ (2 * r.choose 2 - (#(τ' ∩ τ)).choose 2) - (p : ℝ) ^ (2 * r.choose 2) := by
    intro τ' hτ'
    have h : ∀ e ∈ ({e ∈ τ.sym2 | ¬e.IsDiag} : Finset (Sym2 V)) ∪ {e ∈ τ'.sym2 | ¬e.IsDiag},
        ¬e.IsDiag := fun e he ↦ by
      rcases mem_union.1 he with he | he <;> exact (mem_filter.1 he).2
    rw [prod_integral_indicator_edgeSet_binomialRandom h,
      prod_integral_indicator_edgeSet_binomialRandom fun e he ↦ h e (mem_union_left _ he),
      prod_integral_indicator_edgeSet_binomialRandom fun e he ↦ h e (mem_union_right _ he)]
    rw [card_union, ← filter_not_isDiag_sym2_inter, inter_comm]
    simp only [card_filter_not_isDiag_sym2, hτr, (mem_powersetCard.1 hτ').2, ← pow_add, two_mul]
  rw [sum_congr rfl hterm, ← sum_fiberwise_of_maps_to (g := fun τ' ↦ #(τ' ∩ τ))
    (t := range (r + 1)) fun τ' _ ↦ mem_range_succ_iff.2
      ((card_le_card inter_subset_right).trans hτr.le)]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [sum_congr rfl fun τ' hτ' ↦ by rw [(mem_filter.1 hτ').2], sum_const, nsmul_eq_mul]
  rw [card_filter_powersetCard_card_inter _ _ (mem_range_succ_iff.1 hm), univ_inter, hτr]
  rw [card_sdiff_of_subset (subset_univ τ), hτr]

/-- **The variance of the number of triangles** of `G(V, p)` (van Handel, Problem 9.8(a)). -/
theorem variance_ncard_cliqueSet_three_binomialRandom :
    Var[fun G ↦ ((G.cliqueSet 3).ncard : ℝ); G(V, p)] =
      (Nat.card V).choose 3 * ((p : ℝ) ^ 3 - (p : ℝ) ^ 6 +
        3 * (Nat.card V - 3 : ℕ) * ((p : ℝ) ^ 5 - (p : ℝ) ^ 6)) := by
  rw [variance_ncard_cliqueSet_binomialRandom]
  congr 1
  simp [sum_range_succ, Nat.choose]
  ring

end SimpleGraph
