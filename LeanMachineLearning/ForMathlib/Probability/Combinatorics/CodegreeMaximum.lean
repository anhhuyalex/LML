/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.TriangleEdgeDeletion
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.ExtensionWitness
public import TauCeti.Probability.Moments.Poisson.MGF
import LeanMachineLearning.ForMathlib.Probability.Moments.PoissonMaximum
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Binomial.Chernoff

/-!
# The largest number of common neighbours in a random graph

In the binomial random graph `G(V, p)` with `n` vertices, the number of common neighbours of two
different vertices has the binomial law with `n - 2` trials and the success probability `p²`. The
maximal inequality for variables with Poisson tails then bounds the expectation of the largest
codegree by `(2 log n + n p² (e ^ l - 1)) / l` for every `l > 0`, and so by `2 (log n + n p²)`.

## Main results

* `SimpleGraph.hasLaw_ncard_commonNeighbors_binomialRandom`: the law of a codegree.
* `SimpleGraph.integral_maxCodegree_binomialRandom_le`: the expectation of the largest codegree.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Example 6.30.
-/

public section

open MeasureTheory ProbabilityTheory unitInterval Finset Real TauCeti.Probability
open scoped SimpleGraph

namespace SimpleGraph

variable {V : Type*} [Fintype V] {p : I}

/-- **The law of a codegree.** The number of common neighbours of two different vertices of
`G(V, p)` has the binomial law with `|V| - 2` trials and the success probability `p²`. -/
theorem hasLaw_ncard_commonNeighbors_binomialRandom {u v : V} (huv : u ≠ v) :
    HasLaw (fun G : SimpleGraph V ↦ (G.commonNeighbors u v).ncard)
      Bin(Fintype.card V - 2, p ^ 2) G(V, p) := by
  classical
  have h := hasLaw_witnessCount (p := p) (s := {u, v}) (t := ∅) (c := univ \ {u, v})
    (disjoint_empty_right _) sdiff_disjoint (disjoint_empty_right _)
  have hc : #((univ : Finset V) \ {u, v}) = Fintype.card V - 2 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, card_pair huv]
  simp only [hc, card_pair huv, card_empty, witnessProbability_def, pow_zero, mul_one] at h
  refine h.congr (ae_of_all _ fun G ↦ ?_)
  simp only
  rw [witnessCount_eq_card_filter, ← Set.ncard_coe_finset]
  congr 1
  ext w
  simp only [mem_commonNeighbors, coe_filter, mem_sdiff, mem_univ, true_and, Set.mem_ofPred_eq,
    isExtensionWitness_def, mem_insert, mem_singleton, notMem_empty]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ ⟨(h.2.2.1 u (.inl rfl)).symm, (h.2.2.1 v (.inr rfl)).symm⟩⟩
  · rintro (rfl | rfl)
    exacts [h.1.ne rfl, h.2.ne rfl]
  · refine ⟨not_false, ?_, fun _ h ↦ h.elim⟩
    rintro a (rfl | rfl)
    exacts [h.1.symm, h.2.symm]

/-- A codegree in `G(V, p)` has Poisson tails with the mean `|V| p²`. -/
private theorem hasPoissonUpperMGF_ncard_commonNeighbors {u v : V} (huv : u ≠ v) :
    HasPoissonUpperMGF (fun G : SimpleGraph V ↦ ((G.commonNeighbors u v).ncard : ℝ))
      (Fintype.card V * (p : ℝ) ^ 2) G(V, p) := by
  have h : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, Fintype.card V - 2, p ^ 2)
      Bin(Fintype.card V - 2, p ^ 2) := ⟨measurable_from_nat.aemeasurable, rfl⟩
  refine HasPoissonUpperMGF.mono
    (h.comp (hasLaw_ncard_commonNeighbors_binomialRandom huv)).hasPoissonUpperMGF_map_cast_binomial
    ?_
  rw [Set.Icc.coe_pow]
  gcongr
  exact Nat.sub_le _ _

/-- **The expectation of the largest codegree**, for one value `l > 0` of the parameter:
`E max_{u ≠ v} |N(u) ∩ N(v)| ≤ (2 log n + n p² (e ^ l - 1)) / l` in `G(V, p)` with `n`
vertices. -/
theorem integral_maxCodegree_binomialRandom_le_div {l : ℝ} (hl : 0 < l) :
    ∫ G : SimpleGraph V, (G.maxCodegree : ℝ) ∂G(V, p) ≤
      (2 * log (Fintype.card V) + Fintype.card V * (p : ℝ) ^ 2 * (exp l - 1)) / l := by
  classical
  have hm : 0 ≤ Fintype.card V * (p : ℝ) ^ 2 * (exp l - 1) :=
    mul_nonneg (by positivity) (sub_nonneg.2 (one_le_exp hl.le))
  rcases (univ : Finset {q : V × V // q.1 ≠ q.2}).eq_empty_or_nonempty with h0 | hne
  · have : IsEmpty {q : V × V // q.1 ≠ q.2} := univ_eq_empty_iff.1 h0
    have h (G : SimpleGraph V) : G.maxCodegree = 0 := by
      rw [maxCodegree_def, iSup_of_empty']
      exact sSup_empty
    simp only [h, Nat.cast_zero, integral_zero]
    exact div_nonneg (add_nonneg (mul_nonneg zero_le_two (log_natCast_nonneg _)) hm) hl.le
  have hsup (G : SimpleGraph V) : (G.maxCodegree : ℝ) ≤
      univ.sup' hne fun q ↦ ((G.commonNeighbors q.val.1 q.val.2).ncard : ℝ) := by
    have : Nonempty {q : V × V // q.1 ≠ q.2} := univ_nonempty_iff.1 hne
    obtain ⟨q, hq⟩ := exists_eq_ciSup_of_finite
      (f := fun q : {q : V × V // q.1 ≠ q.2} ↦ (G.commonNeighbors q.val.1 q.val.2).ncard)
    rw [maxCodegree_def, ← hq]
    exact le_sup' (fun q : {q : V × V // q.1 ≠ q.2} ↦
      ((G.commonNeighbors q.val.1 q.val.2).ncard : ℝ)) (mem_univ q)
  refine (integral_mono .of_finite .of_finite hsup).trans
    ((integral_sup'_le_of_hasPoissonUpperMGF hne (fun _ _ ↦ .of_finite)
      (fun q _ ↦ hasPoissonUpperMGF_ncard_commonNeighbors q.property) hl).trans ?_)
  have hcard : log #(univ : Finset {q : V × V // q.1 ≠ q.2}) ≤ 2 * log (Fintype.card V) := by
    rw [← Nat.cast_ofNat, ← log_pow]
    refine log_le_log (Nat.cast_pos.2 hne.card_pos) ?_
    rw [card_univ, sq]
    exact mod_cast (Fintype.card_subtype_le _).trans_eq (Fintype.card_prod V V)
  gcongr

/-- **The expectation of the largest codegree**: `E max_{u ≠ v} |N(u) ∩ N(v)| ≤ 2 (log n + n p²)`
in `G(V, p)` with `n` vertices. -/
theorem integral_maxCodegree_binomialRandom_le :
    ∫ G : SimpleGraph V, (G.maxCodegree : ℝ) ∂G(V, p) ≤
      2 * (log (Fintype.card V) + Fintype.card V * (p : ℝ) ^ 2) := by
  refine (integral_maxCodegree_binomialRandom_le_div one_pos).trans ?_
  have h : Fintype.card V * (p : ℝ) ^ 2 * (exp 1 - 1) ≤ Fintype.card V * (p : ℝ) ^ 2 * 2 := by
    gcongr
    linarith [exp_one_lt_d9]
  linarith

end SimpleGraph
