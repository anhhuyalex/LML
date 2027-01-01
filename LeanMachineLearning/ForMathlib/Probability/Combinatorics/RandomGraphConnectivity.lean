/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.AtMostOneNontrivialComponent

/-!
# An explicit bound for the connectivity of a random graph

If a graph on `n` vertices is not connected, it has a component with at most `n / 2` vertices, and
no edge leaves this component. So the random graph `G(n, p)` is not connected with probability at
most `∑ k ≤ n / 2, n.choose k (1 - p) ^ (k (n - k))`. For `p ≥ c log n / n` and `c > 1` the sum is
small: for small `k` the terms are at most `n ^ ((1 - c) k / 2) / k!`, and for the other `k` they
are at most `n.choose k n ^ (-(c - 1) n / 4)`.

The limit law at the threshold is in Tau Ceti, in
`TauCeti.Probability.Combinatorics.BinomialRandomGraph.ConnectivityThreshold`.

## Main results

* `SimpleGraph.binomialRandom_real_setOf_not_connected_le`: the bound by a sum over cuts.
* `SimpleGraph.binomialRandom_real_setOf_not_connected_le_exp`: the explicit bound.

## References

* P. Erdős and A. Rényi, *On the evolution of random graphs*, Publ. Math. Inst. Hungar. Acad. Sci.
  5 (1960).
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 3.12.
-/

open Finset MeasureTheory Real
open scoped unitInterval

public section

namespace SimpleGraph

variable {V : Type*} [Finite V]

/-- A graph on a nonempty finite vertex set that is not connected has a component with at most half
of the vertices. -/
theorem exists_connectedComponent_ncard_supp_le_half [Nonempty V] {G : SimpleGraph V}
    (hG : ¬ G.Connected) :
    ∃ C : G.ConnectedComponent, C.supp.Nonempty ∧ C.supp.ncard ≤ Nat.card V / 2 := by
  have hp : ¬ G.Preconnected := fun h ↦ hG (.mk h)
  obtain ⟨u, v, huv⟩ : ∃ u v, ¬ G.Reachable u v := by
    simpa only [Preconnected, not_forall] using hp
  have hd : Disjoint (G.connectedComponentMk u).supp (G.connectedComponentMk v).supp := by
    refine Set.disjoint_left.2 fun x hu hv ↦ huv ?_
    exact ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).1 hu ▸
      (ConnectedComponent.mem_supp_iff _ _).1 hv)
  have hc := Set.ncard_union_eq hd
  have hle := Set.ncard_le_card ((G.connectedComponentMk u).supp ∪ (G.connectedComponentMk v).supp)
  rcases le_total (G.connectedComponentMk u).supp.ncard (G.connectedComponentMk v).supp.ncard
    with h | h
  · exact ⟨_, ⟨u, rfl⟩, by omega⟩
  · exact ⟨_, ⟨v, rfl⟩, by omega⟩

/-- **The cut bound for connectivity**: the probability that `G(V, p)` on `n` vertices is not
connected is at most `∑ k ≤ n / 2, n.choose k (1 - p) ^ (k (n - k))`. -/
theorem binomialRandom_real_setOf_not_connected_le [Nonempty V] (p : I) :
    G(V, p).real {G | ¬ G.Connected} ≤ ∑ k ∈ Icc 1 (Nat.card V / 2),
      ((Nat.card V).choose k : ℝ) * (1 - p : ℝ) ^ (k * (Nat.card V - k)) := by
  classical
  have := Fintype.ofFinite V
  have hp := unitInterval.one_sub_nonneg p
  have hcover : {G : SimpleGraph V | ¬ G.Connected} ⊆
      ⋃ k ∈ Icc 1 (Nat.card V / 2), ⋃ A ∈ (univ : Finset V).powersetCard k,
        {G | ∃ C : G.ConnectedComponent, C.supp = (A : Set V)} := by
    intro G hG
    obtain ⟨C, hC₁, hC⟩ := exists_connectedComponent_ncard_supp_le_half hG
    refine Set.mem_iUnion₂.2 ⟨_, mem_Icc.2 ⟨(Set.ncard_pos (Set.toFinite _)).2 hC₁, hC⟩,
      Set.mem_iUnion₂.2
        ⟨C.supp.toFinset, mem_powersetCard.2 ⟨subset_univ _, ?_⟩, C, by simp⟩⟩
    rw [Set.ncard_eq_toFinset_card']
  refine (measureReal_mono hcover (measure_ne_top _ _)).trans <|
    (measureReal_biUnion_finset_le _ _).trans ?_
  refine sum_le_sum fun k _ ↦ (measureReal_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ _A ∈ (univ : Finset V).powersetCard k, (1 - p : ℝ) ^ (k * (Nat.card V - k)) := by
      refine sum_le_sum fun A hA ↦ ?_
      rw [binomialRandom_real_setOf_exists_supp_eq, (mem_powersetCard.1 hA).2]
      exact mul_le_of_le_one_right (pow_nonneg hp _) measureReal_le_one
    _ = _ := by simp [card_powersetCard]

/-- The bound for one term of the cut sum. The first term on the right is used for sets of at most
`(c - 1) n / (2 c)` vertices, and the second one for larger sets. -/
private theorem choose_mul_pow_le {n k : ℕ} (hk : k ∈ Icc 1 (n / 2)) {q c : ℝ} (hc : 0 ≤ c)
    (hq0 : 0 ≤ q) (hq : q ≤ exp (-(c * log n / n))) :
    (n.choose k : ℝ) * q ^ (k * (n - k)) ≤
      ((n : ℝ) ^ ((1 - c) / 2)) ^ k / k.factorial +
        n.choose k * (n : ℝ) ^ (-((c - 1) * n / 4)) := by
  obtain ⟨hk1, hk2⟩ := mem_Icc.1 hk
  have hkn : 2 * k ≤ n := by omega
  have hn : 0 < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hn1 : 1 ≤ (n : ℝ) := Nat.one_le_cast.2 (by omega)
  have hkn' : 2 * (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have hpow : q ^ (k * (n - k)) ≤ (n : ℝ) ^ (-(c * k * (n - k) / n)) := by
    refine (pow_le_pow_left₀ hq0 hq _).trans_eq ?_
    rw [← exp_natCast_mul, rpow_def_of_pos hn, Nat.cast_mul, Nat.cast_sub (by omega)]
    congr 1
    ring
  by_cases h : 2 * c * k ≤ (c - 1) * n
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have he : (k : ℝ) + -(c * k * (n - k) / n) ≤ (1 - c) / 2 * k := by
      have h1 : c * k / n ≤ (c - 1) / 2 := by
        rw [div_le_iff₀ hn]
        linarith
      have h2 : c * k * (n - k) / n = k * (c - c * k / n) := by field_simp
      rw [h2]
      nlinarith
    calc (n.choose k : ℝ) * q ^ (k * (n - k))
        ≤ (n : ℝ) ^ k / k.factorial * (n : ℝ) ^ (-(c * k * (n - k) / n)) :=
          mul_le_mul (Nat.choose_le_pow_div k n) hpow (pow_nonneg hq0 _) (by positivity)
      _ = (n : ℝ) ^ ((k : ℝ) + -(c * k * (n - k) / n)) / k.factorial := by
          rw [rpow_add hn, rpow_natCast]
          ring
      _ ≤ _ := by
          rw [← rpow_natCast ((n : ℝ) ^ _), ← rpow_mul hn.le]
          gcongr
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    refine mul_le_mul_of_nonneg_left (hpow.trans ?_) (Nat.cast_nonneg _)
    refine rpow_le_rpow_of_exponent_le hn1 (neg_le_neg ?_)
    have h1 : c * k / 2 ≤ c * k * (n - k) / n := by
      rw [div_le_div_iff₀ two_pos hn]
      nlinarith [mul_nonneg hc hk0]
    linarith

/-- **An explicit bound for connectivity above the threshold**: if `c log n / n ≤ p`, then `G(V, p)`
on `n` vertices is not connected with probability at most
`exp (n ^ ((1 - c) / 2)) - 1 + 2 ^ n n ^ (-(c - 1) n / 4)`. For `c > 1` the bound tends to `0`. -/
theorem binomialRandom_real_setOf_not_connected_le_exp [Nonempty V] {p : I} {c : ℝ} (hc : 0 ≤ c)
    (hp : c * log (Nat.card V) / Nat.card V ≤ p) :
    G(V, p).real {G | ¬ G.Connected} ≤ exp ((Nat.card V : ℝ) ^ ((1 - c) / 2)) - 1 +
      2 ^ Nat.card V * (Nat.card V : ℝ) ^ (-((c - 1) * Nat.card V / 4)) := by
  set n := Nat.card V with hn
  have hq : (1 - p : ℝ) ≤ exp (-(c * log n / n)) :=
    (one_sub_le_exp_neg _).trans (exp_le_exp.2 (neg_le_neg hp))
  have hx : 0 ≤ (n : ℝ) ^ ((1 - c) / 2) := by positivity
  have hI : Icc 1 (n / 2) ⊆ (range (n + 1)).erase 0 := fun k hk ↦ by
    have := mem_Icc.1 hk
    exact mem_erase.2 ⟨by omega, mem_range.2 (by omega)⟩
  refine (binomialRandom_real_setOf_not_connected_le p).trans <| (sum_le_sum fun k hk ↦
    choose_mul_pow_le hk hc (unitInterval.one_sub_nonneg p) hq).trans ?_
  rw [sum_add_distrib, ← sum_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ (by positivity))
  · refine (sum_le_sum_of_subset_of_nonneg hI fun _ _ _ ↦ by positivity).trans ?_
    have h := add_sum_erase (range (n + 1))
      (fun k ↦ ((n : ℝ) ^ ((1 - c) / 2)) ^ k / k.factorial) (mem_range.2 n.succ_pos)
    have h' := sum_le_exp_of_nonneg hx (n + 1)
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h
    linarith
  · refine (sum_le_sum_of_subset_of_nonneg (hI.trans (erase_subset _ _))
      fun _ _ _ ↦ Nat.cast_nonneg _).trans_eq ?_
    exact_mod_cast Nat.sum_range_choose n

end SimpleGraph
