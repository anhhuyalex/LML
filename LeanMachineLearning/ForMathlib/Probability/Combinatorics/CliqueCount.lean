/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
import LeanMachineLearning.ForMathlib.Probability.Concentration.Janson
import LeanMachineLearning.ForMathlib.Probability.Independence.IntegralIndepFun
import LeanMachineLearning.ForMathlib.Probability.Moments.OverlappingProducts
import TauCeti.Data.Finset.Powerset
import TauCeti.Data.Finset.Sym
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Clique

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
* `SimpleGraph.measureReal_ncard_cliqueSet_le_sub_le`, `SimpleGraph.measureReal_cliqueFree_le`: the
  lower tail of the number of cliques, and the probability that there is no clique.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Example 6.32.
* R. van Handel, *Probability in High Dimension*, Problem 9.8(a).
-/

open MeasureTheory ProbabilityTheory Finset unitInterval

public section

namespace Finset

variable {V : Type*} [DecidableEq V]

/-- A sum over the pairs of subsets with `r` elements, of a function of the number of common
elements. -/
theorem sum_powersetCard_sum_powersetCard_card_inter {M : Type*} [Semiring M] (s : Finset V)
    (r : ℕ) (f : ℕ → M) :
    ∑ τ ∈ powersetCard r s, ∑ τ' ∈ powersetCard r s, f #(τ' ∩ τ) =
      (#s).choose r * ∑ m ∈ range (r + 1), (r.choose m * (#s - r).choose (r - m) : ℕ) * f m := by
  rw [← card_powersetCard, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun τ hτ ↦ ?_
  obtain ⟨hτs, hτr⟩ := mem_powersetCard.1 hτ
  rw [← sum_fiberwise_of_maps_to (g := fun τ' ↦ #(τ' ∩ τ)) (t := range (r + 1)) fun τ' _ ↦
    mem_range_succ_iff.2 ((card_le_card inter_subset_right).trans hτr.le)]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [sum_congr rfl fun τ' hτ' ↦ by rw [(mem_filter.1 hτ').2], sum_const, nsmul_eq_mul]
  rw [card_filter_powersetCard_card_inter _ _ (mem_range_succ_iff.1 hm), inter_eq_right.2 hτs,
    card_sdiff_of_subset hτs, hτr]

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
      · exact h s(a, b) (by simpa using ⟨⟨ha, hb⟩, hab⟩)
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

open scoped Classical in
/-- The probability that two sets with `r` vertices are cliques, as a product of the probabilities
of the edges. -/
private theorem prod_union_integral_indicator_edgeSet_binomialRandom {r : ℕ} {τ τ' : Finset V}
    (hτ : #τ = r) (hτ' : #τ' = r) :
    ∏ e ∈ {e ∈ τ.sym2 | ¬e.IsDiag} ∪ {e ∈ τ'.sym2 | ¬e.IsDiag},
        ∫ G, G.edgeSet.indicator (1 : Sym2 V → ℝ) e ∂G(V, p) =
      (p : ℝ) ^ (2 * r.choose 2 - (#(τ' ∩ τ)).choose 2) := by
  rw [prod_integral_indicator_edgeSet_binomialRandom fun e he ↦ ?_, card_union,
    ← filter_sym2_not_isDiag_inter, inter_comm]
  · simp only [card_sym2_filter_not_isDiag, hτ, hτ', two_mul]
  · exact (mem_union.1 he).elim (fun he ↦ (mem_filter.1 he).2) fun he ↦ (mem_filter.1 he).2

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
    card_sym2_filter_not_isDiag, (mem_powersetCard.1 hτ).2]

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
  rw [← card_univ, ← sum_powersetCard_sum_powersetCard_card_inter _ _ fun m ↦
    (p : ℝ) ^ (2 * r.choose 2 - m.choose 2) - (p : ℝ) ^ (2 * r.choose 2)]
  refine sum_congr rfl fun τ hτ ↦ sum_congr rfl fun τ' hτ' ↦ ?_
  have hτr := (mem_powersetCard.1 hτ).2
  have hτr' := (mem_powersetCard.1 hτ').2
  rw [prod_union_integral_indicator_edgeSet_binomialRandom hτr hτr',
    prod_integral_indicator_edgeSet_binomialRandom fun e he ↦ (mem_filter.1 he).2,
    prod_integral_indicator_edgeSet_binomialRandom fun e he ↦ (mem_filter.1 he).2]
  simp only [card_sym2_filter_not_isDiag, hτr, hτr', ← pow_add, two_mul]

/-- **The variance of the number of triangles** of `G(V, p)` (van Handel, Problem 9.8(a)). -/
theorem variance_ncard_cliqueSet_three_binomialRandom :
    Var[fun G ↦ ((G.cliqueSet 3).ncard : ℝ); G(V, p)] =
      (Nat.card V).choose 3 * ((p : ℝ) ^ 3 - (p : ℝ) ^ 6 +
        3 * (Nat.card V - 3 : ℕ) * ((p : ℝ) ^ 5 - (p : ℝ) ^ 6)) := by
  rw [variance_ncard_cliqueSet_binomialRandom]
  congr 1
  simp [sum_range_succ, Nat.choose]
  ring

/-- **The lower tail of the number of cliques** with `r` vertices in `G(V, p)`, from Janson's
inequality: with the mean `m = C(n, r) p ^ C(r, 2)`, the probability that the number is at most
`m - s` is at most `exp (-s² / (2 Δ))`, where `Δ` is the sum, over the pairs of sets of `r` vertices
with a common edge, of the probabilities that both are cliques. -/
theorem measureReal_ncard_cliqueSet_le_sub_le (r : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    G(V, p).real {G | ((G.cliqueSet r).ncard : ℝ) ≤
        (Nat.card V).choose r * (p : ℝ) ^ r.choose 2 - s} ≤
      Real.exp (-s ^ 2 / (2 * ((Nat.card V).choose r * ∑ m ∈ Icc 2 r,
        (r.choose m * (Nat.card V - r).choose (r - m) : ℕ) *
          (p : ℝ) ^ (2 * r.choose 2 - m.choose 2)))) := by
  classical
  have := Fintype.ofFinite V
  have hind := iIndepFun_indicator_edgeSet_binomialRandom (V := V) (p := p)
  have hm (e : Sym2 V) : AEMeasurable (fun G ↦ G.edgeSet.indicator (1 : Sym2 V → ℝ) e) G(V, p) :=
    Measurable.of_discrete.aemeasurable
  have h01 (e : Sym2 V) : ∀ᵐ G ∂G(V, p), G.edgeSet.indicator (1 : Sym2 V → ℝ) e = 0 ∨
      G.edgeSet.indicator (1 : Sym2 V → ℝ) e = 1 :=
    .of_forall fun G ↦ by by_cases h : e ∈ G.edgeSet <;> simp [h]
  have hmean := integral_ncard_cliqueSet_binomialRandom (V := V) (p := p) r
  simp only [ncard_cliqueSet_eq_sum_prod] at hmean ⊢
  rw [integral_finsetSum _ fun _ _ ↦ .of_finite, ← sum_coe_sort] at hmean
  simp only [← sum_coe_sort (powersetCard r (univ : Finset V))]
  refine hind.measureReal_sum_prod_le_sub_le_of_nonneg hm
    (fun e ↦ (h01 e).mono fun G h ↦ by rcases h with h | h <;> simp [h])
    (fun τ ↦ .of_discrete) hmean.symm ?_ hs
  let f (m : ℕ) : ℝ := if m.choose 2 = 0 then 0 else (p : ℝ) ^ (2 * r.choose 2 - m.choose 2)
  have hsum : ∑ m ∈ Icc 2 r, (r.choose m * (Nat.card V - r).choose (r - m) : ℕ) *
      (p : ℝ) ^ (2 * r.choose 2 - m.choose 2) =
      ∑ m ∈ range (r + 1), (r.choose m * (Nat.card V - r).choose (r - m) : ℕ) * f m := by
    refine sum_subset_zero_on_sdiff (fun m hm ↦ by simp at hm ⊢; lia) (fun m hm ↦ ?_)
      fun m hm ↦ ?_
    · have : m < 2 := by simp at hm; lia
      simp [f, Nat.choose_eq_zero_of_lt this]
    · simp only [f, ite_eq_right (Nat.choose_pos (mem_Icc.1 hm).1).ne']
  rw [hsum, Nat.card_eq_fintype_card, ← card_univ]
  rw [← sum_powersetCard_sum_powersetCard_card_inter, ← sum_coe_sort]
  refine sum_congr rfl fun τ _ ↦ ?_
  rw [sum_filter, ← sum_coe_sort]
  refine sum_congr rfl fun τ' _ ↦ ?_
  have hτ := (mem_powersetCard.1 τ.property).2
  have hτ' := (mem_powersetCard.1 τ'.property).2
  rw [hind.integral_prod_mul_prod_eq (fun e _ ↦ hm e) fun e _ ↦ h01 e,
    prod_union_integral_indicator_edgeSet_binomialRandom hτ hτ']
  simp only [f, disjoint_iff_inter_eq_empty, ← filter_sym2_not_isDiag_inter, ← card_eq_zero,
    card_sym2_filter_not_isDiag, inter_comm τ'.val, ite_not]

/-- **The probability that `G(V, p)` has no clique** with `r` vertices, from Janson's inequality. -/
theorem measureReal_cliqueFree_le (r : ℕ) :
    G(V, p).real {G | G.CliqueFree r} ≤
      Real.exp (-((Nat.card V).choose r * (p : ℝ) ^ (2 * r.choose 2)) / (2 * ∑ m ∈ Icc 2 r,
        (r.choose m * (Nat.card V - r).choose (r - m) : ℕ) *
          (p : ℝ) ^ (2 * r.choose 2 - m.choose 2))) := by
  have hp : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have h0 : 0 ≤ ((Nat.card V).choose r : ℝ) * (p : ℝ) ^ r.choose 2 := by positivity
  refine (measureReal_mono fun G hG ↦ ?_).trans
    ((measureReal_ncard_cliqueSet_le_sub_le r h0).trans_eq ?_)
  · change ((G.cliqueSet r).ncard : ℝ) ≤ _
    rw [cliqueSet_eq_empty_iff.2 hG, Set.ncard_empty, Nat.cast_zero, sub_self]
  · rcases eq_or_ne ((Nat.card V).choose r : ℝ) 0 with h | h
    · simp [h]
    · have h2 : -((Nat.card V).choose r * (p : ℝ) ^ r.choose 2) ^ 2 =
          (Nat.card V).choose r * -((Nat.card V).choose r * (p : ℝ) ^ (2 * r.choose 2)) := by ring
      rw [h2, mul_left_comm 2, mul_div_mul_left _ _ h]

/-- **The probability that `G(V, p)` has no triangle** is at most
`exp (-C(n, 3) p³ / (2 (1 + 3 (n - 3) p²)))`. -/
theorem measureReal_cliqueFree_three_le :
    G(V, p).real {G | G.CliqueFree 3} ≤ Real.exp (-((Nat.card V).choose 3 * (p : ℝ) ^ 3) /
      (2 * (1 + 3 * (Nat.card V - 3 : ℕ) * (p : ℝ) ^ 2))) := by
  refine (measureReal_cliqueFree_le 3).trans_eq ?_
  rcases eq_or_ne (p : ℝ) 0 with hp | hp
  · simp [hp]
  have h : ∑ m ∈ Icc 2 3, (Nat.choose 3 m * (Nat.card V - 3).choose (3 - m) : ℕ) *
      (p : ℝ) ^ (2 * Nat.choose 3 2 - m.choose 2) =
      (p : ℝ) ^ 3 * (1 + 3 * (Nat.card V - 3 : ℕ) * (p : ℝ) ^ 2) := by
    rw [sum_Icc_succ_top (by norm_num), Icc_self, sum_singleton]
    simp [Nat.choose]
    ring
  rw [h, ← mul_div_mul_left _ (2 * (1 + _)) (pow_ne_zero 3 hp)]
  simp only [Nat.choose]
  congr 2 <;> ring

/-- With `p²` instead of `p³` in the numerator, the bound
`SimpleGraph.measureReal_cliqueFree_three_le` is false, also with the larger denominator
`2 (1 + 2 n p²)`: for `n = 3` and `p = 1 / 10` the probability is `1 - p³`. -/
theorem exists_exp_lt_measureReal_cliqueFree_three :
    ∃ p : I, Real.exp (-(Nat.choose 3 3 * (p : ℝ) ^ 2) / (2 * (1 + 2 * 3 * (p : ℝ) ^ 2))) <
      G(Fin 3, p).real {G | G.CliqueFree 3} := by
  refine ⟨⟨1 / 10, by norm_num, by norm_num⟩, ?_⟩
  set p : I := ⟨1 / 10, _⟩
  have hset : {G : SimpleGraph (Fin 3) | G.CliqueFree 3} =
      {G | G.IsClique ((univ : Finset (Fin 3)) : Set (Fin 3))}ᶜ := by
    ext G
    refine ⟨fun h hG ↦ h univ ⟨hG, rfl⟩, fun h t ht ↦ h ?_⟩
    rw [← eq_univ_of_card t ht.card_eq]
    exact ht.isClique
  rw [hset, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet,
    binomialRandom_real_setOf_isClique]
  have h := Real.add_one_lt_exp (x := (1 / 212 : ℝ)) (by norm_num)
  have he : -(Nat.choose 3 3 * (p : ℝ) ^ 2) / (2 * (1 + 2 * 3 * (p : ℝ) ^ 2)) = -(1 / 212 : ℝ) := by
    norm_num [p]
  rw [he, Real.exp_neg]
  refine (inv_strictAnti₀ (by norm_num) h).trans ?_
  norm_num [p, Nat.choose]

end SimpleGraph
