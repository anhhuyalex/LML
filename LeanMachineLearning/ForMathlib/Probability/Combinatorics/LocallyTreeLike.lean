/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.BallTree
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Sym.Card
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Sparse random graphs are locally tree-like

A random graph on `n` vertices in which every set of `k` edges is present with probability at most
`q ^ k`, with `n q` bounded and `q → 0`, has balls of bounded radius which are trees with
probability tending to `1`.  Neither independence of the edges nor any particular model is needed:
this covers the binomial random graph `G(n, p)` and the graph of a uniform pairing of half-edges.

## Main results

* `SimpleGraph.measureReal_not_isTree_ball_le`: the probability that the ball of radius `ℓ` around
  `v` is not a tree is at most the expected number of small dense subgraphs through `v`;
* `SimpleGraph.eventually_forall_measureReal_not_isTree_ball_lt`: the same probability tends to `0`,
  uniformly in the centre, along any family of models with `|V| q` bounded and `q → 0`.
-/

@[expose] public section

open Finset MeasureTheory Filter Function
open scoped Topology

namespace SimpleGraph

/-- The probability that the ball of radius `ℓ` around `v` is not a tree, for a random graph
`Gr ω` in which every set `E` of at most `2 ℓ + 1` edges is present with probability at most
`q ^ |E|`: a ball which is not a tree contains a set `S ∋ v` of `j + 1 ≤ 2 ℓ + 1` vertices spanning
`j + 1` edges. -/
theorem measureReal_not_isTree_ball_le {V Ω : Type*} [Finite V] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (Gr : Ω → SimpleGraph V) (v : V) (ℓ : ℕ) {q : ℝ}
    (hq : 0 ≤ q) (h : ∀ E : Finset (Sym2 V), ↑E ⊆ (Sym2.diagSet (α := V))ᶜ → #E ≤ 2 * ℓ + 1 →
      μ.real {ω | ↑E ⊆ (Gr ω).edgeSet} ≤ q ^ #E) :
    μ.real {ω | ¬((Gr ω).induce {w | (Gr ω).edist v w ≤ ℓ}).IsTree} ≤
      ∑ j ∈ range (2 * ℓ + 1),
        (Nat.card V - 1).choose j * (((j + 1).choose 2).choose (j + 1) * q ^ (j + 1)) := by
  classical
  have := Fintype.ofFinite V
  set 𝒯 := (univ.erase v).powerset.filter fun T => #T ≤ 2 * ℓ with h𝒯
  set 𝓔 := fun T : Finset V => ((insert v T).offDiag.image (uncurry Sym2.mk)).powersetCard
    (#(insert v T)) with h𝓔
  have hsub : {ω | ¬((Gr ω).induce {w | (Gr ω).edist v w ≤ ℓ}).IsTree} ⊆
      ⋃ T ∈ 𝒯, ⋃ E ∈ 𝓔 T, {ω | (E : Set (Sym2 V)) ⊆ (Gr ω).edgeSet} := fun ω hω => by
    obtain ⟨S, hvS, hS, E, hE, hEG, hES⟩ := exists_finset_of_not_isTree_induce_edist hω
    have hins : insert v (S.erase v) = S := insert_erase hvS
    refine Set.mem_iUnion₂.2 ⟨S.erase v, ?_, Set.mem_iUnion₂.2 ⟨E, ?_, hEG⟩⟩
    · rw [h𝒯, mem_filter, mem_powerset, card_erase_of_mem hvS]
      exact ⟨erase_subset_erase _ (subset_univ _), by omega⟩
    · simp only [h𝓔, mem_powersetCard, hins]
      exact ⟨hES, hE⟩
  have hterm : ∀ T ∈ 𝒯, μ.real (⋃ E ∈ 𝓔 T, {ω | (E : Set (Sym2 V)) ⊆ (Gr ω).edgeSet}) ≤
      ((#T + 1).choose 2).choose (#T + 1) * q ^ (#T + 1) := fun T hT => by
    have hvT : v ∉ T := fun h =>
      notMem_erase v univ (mem_powerset.1 (mem_filter.1 hT).1 h)
    have hc : #(insert v T) = #T + 1 := card_insert_of_notMem hvT
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hE : ∀ E ∈ 𝓔 T, μ.real {ω | (E : Set (Sym2 V)) ⊆ (Gr ω).edgeSet} ≤
        q ^ (#T + 1) := fun E hE => by
      rw [h𝓔, mem_powersetCard] at hE
      have hd : (E : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := fun e he => by
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.1 (hE.1 he)
        exact (mem_offDiag.1 hab).2.2
      rw [← hc, ← hE.2]
      exact h E hd (by have := (mem_filter.1 hT).2; omega)
    refine (sum_le_sum hE).trans_eq ?_
    simp only [h𝓔, sum_const, nsmul_eq_mul, card_powersetCard, Sym2.card_image_offDiag, hc]
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans
    ((sum_le_sum hterm).trans ?_))
  set f : ℕ → ℝ := fun j => ((j + 1).choose 2).choose (j + 1) * q ^ (j + 1) with hf
  have hf0 : ∀ j, 0 ≤ f j := fun j => by positivity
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

/-- **Sparse random graphs are locally tree-like**: along any filter, random graphs `Gr i ω` on
finite vertex sets `V i` in which every set `E` of at most `2 ℓ + 1` edges is present with
probability at most `q i ^ |E|`, with `q i → 0` and `|V i| q i ≤ c`, have balls of radius `ℓ`
which are trees with probability tending to `1`, uniformly in the centre. -/
theorem eventually_forall_measureReal_not_isTree_ball_lt {I : Type*} {l : Filter I}
    {V Ω : I → Type*}
    [∀ i, Finite (V i)] [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i))
    [∀ i, IsFiniteMeasure (μ i)] (Gr : ∀ i, Ω i → SimpleGraph (V i)) (ℓ : ℕ)
    {q : I → ℝ} {c : ℝ} (hq : ∀ᶠ i in l, 0 ≤ q i) (hq0 : Tendsto q l (𝓝 0))
    (hc : ∀ᶠ i in l, Nat.card (V i) * q i ≤ c)
    (h : ∀ᶠ i in l, ∀ E : Finset (Sym2 (V i)), ↑E ⊆ (Sym2.diagSet (α := V i))ᶜ →
      #E ≤ 2 * ℓ + 1 → (μ i).real {ω | ↑E ⊆ (Gr i ω).edgeSet} ≤ q i ^ #E) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ v : V i, (μ i).real
      {ω | ¬((Gr i ω).induce {w | (Gr i ω).edist v w ≤ ℓ}).IsTree} < ε := by
  have hlim : Tendsto (fun i => ∑ j ∈ range (2 * ℓ + 1),
      (((j + 1).choose 2).choose (j + 1) : ℝ) * c ^ j * q i) l (𝓝 0) := by
    simpa using tendsto_finsetSum (range (2 * ℓ + 1)) fun j _ => hq0.const_mul
      ((((j + 1).choose 2).choose (j + 1) : ℝ) * c ^ j)
  filter_upwards [hq, hc, h, hlim.eventually_lt_const hε] with i hqi hci hi hsmall v
  refine ((measureReal_not_isTree_ball_le (μ i) (Gr i) v ℓ hqi hi).trans
    (sum_le_sum fun j _ => ?_)).trans_lt hsmall
  have hchoose : (((Nat.card (V i) - 1).choose j : ℕ) : ℝ) * q i ^ j ≤ c ^ j := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hci j)
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hqi _)
    exact_mod_cast (Nat.choose_le_pow _ j).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) j)
  calc (((Nat.card (V i) - 1).choose j : ℕ) : ℝ) *
        ((((j + 1).choose 2).choose (j + 1) : ℝ) * q i ^ (j + 1))
      = (((j + 1).choose 2).choose (j + 1) : ℝ) *
          ((((Nat.card (V i) - 1).choose j : ℕ) : ℝ) * q i ^ j) * q i := by ring
    _ ≤ _ := by gcongr

end SimpleGraph
