/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.BigOperators.PowersetProd
import LeanMachineLearning.ForMathlib.Probability.Combinatorics.UniformRandomGraph
import LeanMachineLearning.ForMathlib.Probability.UniformOn
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.SumEdgeFinset
import LeanMachineLearning.ForMathlib.Probability.Combinatorics.BinomialRandomGraph

/-!
# Independent choices and choices of a fixed number of elements

Let `F` be a function of the subsets of a finite set which changes by at most `L` when one element
is added. Then its average over the random subset which keeps each element independently with
probability `p` and its average over the subsets with exactly `M` elements differ by at most `L`
times the expected difference between the size of the random subset and `M`. For the random graphs
`G(V, p)` and `G(V, M)` with `|V| p → c` and `M / |V| → c / 2`, this is `o(|V|)`: extensive
quantities which change boundedly with each edge, such as a log partition function, have the same
limit per vertex in the two models.

## Main results

* `Finset.abs_expect_powersetCard_sub_le`: the average over the `m`-subsets is `L`-Lipschitz
  in `m`;
* `Finset.abs_sum_powerset_sub_expect_powersetCard_le`: independent choices and `M`-subsets;
* `SimpleGraph.abs_integral_binomialRandom_sub_integral_uniformOn_le`: `G(V, p)` and `G(V, M)`;
* `SimpleGraph.tendsto_integral_binomialRandom_sub_integral_uniformOn_div`: the sparse limit.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter unitInterval Real
open scoped Topology

namespace Finset

variable {α : Type*} [DecidableEq α] {E : Finset α} {F : Finset α → ℝ} {L : ℝ}

/-- Double counting the pairs of an `(m + 1)`-subset and one of its elements. -/
private theorem sum_powersetCard_succ_sum_erase (E : Finset α) (F : Finset α → ℝ) (m : ℕ) :
    ∑ T ∈ E.powersetCard (m + 1), ∑ x ∈ T, F (T.erase x) =
      (#E - m : ℕ) * ∑ S ∈ E.powersetCard m, F S := by
  rw [sum_powersetCard_succ_sum_erase_eq_sum_sdiff E (fun S _ => F S), mul_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [mem_powersetCard] at hS
  rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset hS.1, hS.2]

private theorem abs_expect_powersetCard_succ_sub_le
    (hF : ∀ S ⊆ E, ∀ x ∈ E, x ∉ S → |F (insert x S) - F S| ≤ L) {m : ℕ} (hm : m < #E) :
    |(∑ S ∈ E.powersetCard (m + 1), F S) / (#E).choose (m + 1) -
      (∑ S ∈ E.powersetCard m, F S) / (#E).choose m| ≤ L := by
  set N : ℕ := (#E).choose m * (#E - m) with hN
  have hN' : (#E).choose (m + 1) * (m + 1) = N := Nat.choose_succ_right_eq _ _
  have hN0 : (0 : ℝ) < N := by
    exact_mod_cast Nat.mul_pos (Nat.choose_pos hm.le) (Nat.sub_pos_of_lt hm)
  have h1 : (∑ S ∈ E.powersetCard (m + 1), F S) / (#E).choose (m + 1) =
      ((m + 1 : ℕ) * ∑ S ∈ E.powersetCard (m + 1), F S) / N := by
    rw [← hN', Nat.cast_mul, mul_comm (((#E).choose (m + 1) : ℕ) : ℝ),
      mul_div_mul_left _ _ (by positivity)]
  have h2 : (∑ S ∈ E.powersetCard m, F S) / (#E).choose m =
      ((#E - m : ℕ) * ∑ S ∈ E.powersetCard m, F S) / N := by
    rw [hN, Nat.cast_mul, mul_comm (((#E).choose m : ℕ) : ℝ), mul_div_mul_left]
    exact_mod_cast (Nat.sub_pos_of_lt hm).ne'
  have h3 : ((m + 1 : ℕ) : ℝ) * ∑ S ∈ E.powersetCard (m + 1), F S =
      ∑ T ∈ E.powersetCard (m + 1), ∑ _x ∈ T, F T := by
    rw [mul_sum]
    refine sum_congr rfl fun T hT => ?_
    rw [sum_const, nsmul_eq_mul, (mem_powersetCard.1 hT).2]
  rw [h1, h2, h3, ← sub_div]
  refine (abs_div _ _).trans_le ((div_le_iff₀ (abs_pos.2 hN0.ne')).2 ?_)
  rw [abs_of_pos hN0, ← sum_powersetCard_succ_sum_erase, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hcard : L * N = ∑ _T ∈ E.powersetCard (m + 1), ((m + 1 : ℕ) : ℝ) * L := by
    simp only [sum_const, card_powersetCard, nsmul_eq_mul, ← hN', Nat.cast_mul]
    ring
  rw [hcard]
  refine sum_le_sum fun T hT => ?_
  obtain ⟨hTE, hTc⟩ := mem_powersetCard.1 hT
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x hx => ?_).trans_eq
    (by rw [sum_const, nsmul_eq_mul, hTc]))
  simpa [insert_erase hx] using hF (T.erase x) ((erase_subset _ _).trans hTE) x (hTE hx)
    (notMem_erase _ _)

/-- **The average over the `m`-subsets is Lipschitz in `m`.** -/
theorem abs_expect_powersetCard_sub_le
    (hF : ∀ S ⊆ E, ∀ x ∈ E, x ∉ S → |F (insert x S) - F S| ≤ L) {m m' : ℕ} (hm : m ≤ #E)
    (hm' : m' ≤ #E) :
    |(∑ S ∈ E.powersetCard m, F S) / (#E).choose m -
      (∑ S ∈ E.powersetCard m', F S) / (#E).choose m'| ≤ L * |(m : ℝ) - m'| := by
  wlog h : m' ≤ m generalizing m m'
  · rw [abs_sub_comm, abs_sub_comm (m : ℝ)]
    exact this hm' hm (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.2 (Nat.cast_le (α := ℝ).2 h))]
  induction m, h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have h1 := abs_expect_powersetCard_succ_sub_le hF (m := k) (by omega)
    refine (abs_sub_le _ ((∑ S ∈ E.powersetCard k, F S) / (#E).choose k) _).trans
      ((add_le_add h1 (ih (by omega))).trans_eq ?_)
    push_cast
    ring

/-- **The mean absolute deviation of a binomial variable** is at most its standard deviation. -/
theorem _root_.bernstein.sum_mul_abs_sub_le (n : ℕ) (p : I) :
    ∑ k : Fin (n + 1), bernstein n k p * |(k : ℝ) - n * p| ≤ √(n * p * (1 - p)) := by
  rcases eq_or_ne n 0 with h0 | h0
  · have : ∀ k : Fin (n + 1), (k : ℝ) - n * p = 0 := fun k => by
      have : (k : ℕ) = 0 := by omega
      simp [this, h0]
    simp [this]
  have hvar : ∑ k : Fin (n + 1), bernstein n k p * ((k : ℝ) - n * p) ^ 2 = n * p * (1 - p) := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h0
    have : ∀ k : Fin (n + 1), bernstein n k p * ((k : ℝ) - n * p) ^ 2 =
        n ^ 2 * (((p : ℝ) - bernstein.z k) ^ 2 * bernstein n k p) := fun k => by
      simp only [bernstein.z]
      field_simp
      ring
    rw [sum_congr rfl fun k _ => this k, ← mul_sum, bernstein.variance h0 p]
    field_simp
  refine le_sqrt_of_sq_le ?_
  rw [← hvar]
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (r := fun k : Fin (n + 1) => bernstein n k p * |(k : ℝ) - n * p|)
    (f := fun k => bernstein n k p) (g := fun k => bernstein n k p * ((k : ℝ) - n * p) ^ 2)
    (fun k _ => bernstein_nonneg) (fun k _ => mul_nonneg bernstein_nonneg (sq_nonneg _))
    fun k _ => le_of_eq (by rw [mul_pow, sq_abs]; ring)
  rwa [bernstein.probability n p, one_mul] at h

/-- **Independent choices and `M`-subsets**: if `F` changes by at most `L` when an element of `E`
is added, its expectations over the subset keeping each element with probability `p` and over the
uniform `M`-subset differ by at most `L (√(#E p (1 - p)) + |#E p - M|)`. -/
theorem abs_sum_powerset_sub_expect_powersetCard_le (hL : 0 ≤ L)
    (hF : ∀ S ⊆ E, ∀ x ∈ E, x ∉ S → |F (insert x S) - F S| ≤ L) (p : I) {M : ℕ}
    (hM : M ≤ #E) :
    |∑ S ∈ E.powerset, (p : ℝ) ^ #S * (1 - p) ^ (#E - #S) * F S -
      (∑ S ∈ E.powersetCard M, F S) / (#E).choose M| ≤
      L * (√(#E * p * (1 - p)) + |#E * (p : ℝ) - M|) := by
  set n := #E with hn
  set w : Fin (n + 1) → ℝ := fun k => bernstein n k p with hw
  have hw0 : ∀ k, 0 ≤ w k := fun k => bernstein_nonneg
  have hw1 : ∑ k, w k = 1 := bernstein.probability n p
  have hp0 : (0 : ℝ) ≤ p := p.property.1
  have hp1 : (0 : ℝ) ≤ 1 - p := sub_nonneg.2 p.property.2
  set a : ℕ → ℝ := fun m => (∑ S ∈ E.powersetCard m, F S) / n.choose m with ha
  have hsum : ∑ S ∈ E.powerset, (p : ℝ) ^ #S * (1 - p) ^ (n - #S) * F S =
      ∑ k, w k * a k := by
    rw [sum_powerset, ← hn, Finset.sum_range fun m => ∑ S ∈ E.powersetCard m,
      (p : ℝ) ^ #S * (1 - p) ^ (n - #S) * F S]
    refine sum_congr rfl fun k _ => ?_
    have hk : (n.choose k : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.lt_succ_iff.1 k.isLt)).ne'
    rw [sum_congr rfl fun S hS => by rw [(mem_powersetCard.1 hS).2], ← mul_sum]
    simp only [hw, ha, bernstein_apply]
    field_simp
  have hdiff : ∑ k, w k * a k - a M = ∑ k, w k * (a k - a M) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hw1, one_mul]
  rw [hsum, show (∑ S ∈ E.powersetCard M, F S) / n.choose M = a M from rfl, hdiff]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hle : ∀ k : Fin (n + 1),
      |w k * (a k - a M)| ≤ L * (w k * |(k : ℝ) - n * p| + w k * |n * (p : ℝ) - M|) :=
    fun k => by
    rw [abs_mul, abs_of_nonneg (hw0 k), ← mul_add, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hw0 k)
    refine (abs_expect_powersetCard_sub_le hF (Nat.lt_succ_iff.1 k.isLt) hM).trans
      (mul_le_mul_of_nonneg_left ?_ hL)
    exact abs_sub_le _ _ _
  refine (sum_le_sum fun k _ => hle k).trans ?_
  simp only [← mul_sum, sum_add_distrib, ← sum_mul, hw1, one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (bernstein.sum_mul_abs_sub_le n p) le_rfl) hL

end Finset

namespace SimpleGraph

open Finset

variable {V : Type*} [Fintype V]

/-- **The random graphs `G(V, p)` and `G(V, M)`**: for a function of the graph which changes by at
most `L` when an edge is added, the two expectations differ by at most
`L (√(N p (1 - p)) + |N p - M|)`, `N` the number of pairs of vertices. -/
theorem abs_integral_binomialRandom_sub_integral_uniformOn_le {F : SimpleGraph V → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hF : ∀ G e, |F (G ⊔ fromEdgeSet {e}) - F G| ≤ L) (p : I) {M : ℕ}
    (hM : M ≤ (Fintype.card V).choose 2) :
    |∫ G, F G ∂G(V, p) - ∫ G, F G ∂uniformOn {G : SimpleGraph V | G.edgeSet.ncard = M}| ≤
      L * (√((Fintype.card V).choose 2 * p * (1 - p)) +
        |(Fintype.card V).choose 2 * (p : ℝ) - M|) := by
  classical
  set E := (⊤ : SimpleGraph V).edgeFinset with hE
  have hcard : #E = (Fintype.card V).choose 2 := card_edgeFinset_top_eq_card_choose_two
  have key := abs_sum_powerset_sub_expect_powersetCard_le (E := E)
    (F := fun S => F (fromEdgeSet S)) hL (fun S _ x _ _ => by
      rw [coe_insert, Set.insert_eq, Set.union_comm, fromEdgeSet_union]
      exact hF _ x) p (hcard ▸ hM)
  rw [hcard] at key
  have h2 : ∫ G, F G ∂uniformOn {G : SimpleGraph V | G.edgeSet.ncard = M} =
      (∑ S ∈ E.powersetCard M, F (fromEdgeSet S)) / ((Fintype.card V).choose 2).choose M := by
    set A : Finset (SimpleGraph V) := univ.filter fun G => G.edgeSet.ncard = M with hA
    have hsum : ∑ G ∈ A, F G = ∑ S ∈ E.powersetCard M, F (fromEdgeSet S) := by
      simpa only [coe_edgeFinset, fromEdgeSet_edgeSet] using
        sum_filter_ncard_edgeSet_eq_sum_powersetCard M
          fun S : Finset (Sym2 V) => F (fromEdgeSet ↑S)
    have hAcard : #A = ((Fintype.card V).choose 2).choose M := by
      rw [← hcard, ← card_powersetCard, card_eq_sum_ones, card_eq_sum_ones]
      exact sum_filter_ncard_edgeSet_eq_sum_powersetCard M fun _ => 1
    have hA' : {G : SimpleGraph V | G.edgeSet.ncard = M} = ↑A := by simp [hA]
    rw [hA', Finset.integral_uniformOn_finset, hsum, hAcard]
    exact inv_mul_eq_div _ _
  rw [integral_binomialRandom_eq_sum, h2]
  exact key

/-- **The sparse limit**: along finite vertex sets with `|V i| → ∞`, `|V i| p i → c` and
`M i / |V i| → c / 2`, extensive quantities which change boundedly with each edge have the same
limit per vertex in `G(V i, p i)` and `G(V i, M i)`. -/
theorem tendsto_integral_binomialRandom_sub_integral_uniformOn_div {ι : Type*} {l : Filter ι}
    {V : ι → Type*} [∀ i, Fintype (V i)] {F : ∀ i, SimpleGraph (V i) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hF : ∀ i G e, |F i (G ⊔ fromEdgeSet {e}) - F i G| ≤ L) {p : ι → I} {M : ι → ℕ} {c : ℝ}
    (hV : Tendsto (fun i => Fintype.card (V i)) l atTop)
    (hp : Tendsto (fun i => Fintype.card (V i) * (p i : ℝ)) l (𝓝 c))
    (hM : Tendsto (fun i => (M i : ℝ) / Fintype.card (V i)) l (𝓝 (c / 2))) :
    Tendsto (fun i => (∫ G, F i G ∂G(V i, p i) -
      ∫ G, F i G ∂uniformOn {G : SimpleGraph (V i) | G.edgeSet.ncard = M i}) /
        Fintype.card (V i)) l (𝓝 0) := by
  obtain ⟨n, hn⟩ : ∃ n : ι → ℕ, ∀ i, Fintype.card (V i) = n i := ⟨_, fun _ => rfl⟩
  simp only [hn] at hV hp hM ⊢
  have hnR : Tendsto (fun i => (n i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hV
  have hinv : Tendsto (fun i => (n i : ℝ)⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp hnR
  have hp0 : Tendsto (fun i => (p i : ℝ)) l (𝓝 0) := by
    refine (zero_mul c ▸ hinv.mul hp).congr' ?_
    filter_upwards [hnR.eventually_gt_atTop 0] with i hi
    exact inv_mul_cancel_left₀ hi.ne' _
  -- the number of pairs
  have hN : Tendsto (fun i => ((n i).choose 2 : ℝ) * p i / n i) l (𝓝 (c / 2)) := by
    have h := (hp.sub hp0).div_const 2
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hnR.eventually_gt_atTop 0] with i hi
    rw [Nat.cast_choose_two]
    field_simp
  have hMle : ∀ᶠ i in l, M i ≤ (n i).choose 2 := by
    filter_upwards [hM.eventually_le_const (lt_add_one (c / 2)),
      hnR.eventually_ge_atTop (2 * (c / 2 + 1) + 1), hnR.eventually_gt_atTop 0] with i h1 h2 hi
    rw [div_le_iff₀ hi] at h1
    have : (M i : ℝ) ≤ (n i).choose 2 := by
      rw [Nat.cast_choose_two]
      nlinarith
    exact_mod_cast this
  have hbound : Tendsto (fun i => L * (√(((n i).choose 2 : ℝ) * p i / n i * (n i : ℝ)⁻¹) +
      |((n i).choose 2 : ℝ) * p i / n i - M i / n i|)) l (𝓝 0) := by
    have h := (((hN.mul hinv).sqrt).add (hN.sub hM).abs).const_mul L
    simpa using h
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [hMle, hnR.eventually_gt_atTop 0] with i hi hi0
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hi0, div_le_iff₀ hi0]
  have h := abs_integral_binomialRandom_sub_integral_uniformOn_le hL (hF i) (p i) (M := M i)
    (by rwa [hn])
  rw [hn] at h
  refine h.trans ?_
  have hp1 : (0 : ℝ) ≤ p i := (p i).property.1
  have h1 : √(((n i).choose 2 : ℝ) * p i * (1 - p i)) ≤
      √(((n i).choose 2 : ℝ) * p i / n i * (n i : ℝ)⁻¹) * n i := by
    have h : ((n i).choose 2 : ℝ) * p i / n i * (n i : ℝ)⁻¹ = (n i).choose 2 * p i / n i ^ 2 := by
      field_simp
    rw [h, sqrt_div' _ (sq_nonneg _), sqrt_sq hi0.le, div_mul_cancel₀ _ hi0.ne']
    exact sqrt_le_sqrt (mul_le_of_le_one_right (by positivity) (by linarith))
  have h2 : |((n i).choose 2 : ℝ) * p i - M i| =
      |((n i).choose 2 : ℝ) * p i / n i - M i / n i| * n i := by
    rw [← sub_div, abs_div, abs_of_pos hi0, div_mul_cancel₀ _ hi0.ne']
  rw [mul_assoc L, add_mul, ← h2]
  exact mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl) hL

end SimpleGraph
