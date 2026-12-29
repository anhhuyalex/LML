/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Combinatorics.ConfigurationModelLimit
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Fin.Rotate
public import LeanMachineLearning.Optimization.Renormalization.FinpartitionPairing
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.InvNat
import LeanMachineLearning.Optimization.Renormalization.PairingCardinality

/-!
# The configuration model: cycles

A uniform pairing of the half-edges `H` contains a prescribed family of `m` pairwise disjoint
pairs in a fraction `1 / ∏_{j < m} (|H| - 2j - 1)` of the pairings.  We use this to count the
cycles of the configuration model by their rooted, directed versions.

## Main results

* `Finpartition.Pairing.card_eq_prod_mul_card`: `#Pairing s = ∏_{j < k} (|s| - 2j - 1) · #Pairing t`
  for `|t| + 2k = |s|`;
* `Finpartition.Pairing.card_blocks_subset_parts`: for an injective labelling `φ` of `ι × Bool`
  by half-edges and a permutation `σ` of `ι`, the pairings containing all the blocks
  `{φ (σ i, false), φ (i, true)}` are as many as the pairings of a set with `2 |ι|` fewer elements;
* `Finpartition.Pairing.rootedCycles`, `card_rootedCycles_of_regular`: the rooted directed cycle
  skeletons of length `k` and their number `|V|^{\underline k} (d (d - 1))^k`;
* `Finpartition.Pairing.prod_mul_sum_card_filter_blocks_subset_parts`,
  `sum_card_rootedCycles_div_card_of_regular`: their first moment under a uniform pairing;
* `Finpartition.Pairing.tendsto_sum_card_rootedCycles_div_card`: for a family of `d`-regular models
  with `n → ∞` vertices the mean number tends to `(d - 1)^k`.
-/

@[expose] public section

open Finset

namespace Finpartition.Pairing

variable {α : Type*} [DecidableEq α]

/-- **Peeling `k` pairs**: `#Pairing s = ∏_{j < k} (|s| - 2j - 1) · #Pairing t` for
`|t| + 2k = |s|`, that is `(|s| - 1)!! / (|t| - 1)!!` times as many pairings. -/
theorem card_eq_prod_mul_card {s t : Finset α} (k : ℕ) (h : t.card + 2 * k = s.card) :
    Fintype.card (Pairing s) =
      (∏ j ∈ range k, (s.card - 2 * j - 1)) * Fintype.card (Pairing t) := by
  induction k generalizing s with
  | zero =>
    simpa using Pairing.card_eq_of_card_eq (by simpa using h.symm)
  | succ k ih =>
    obtain ⟨s', -, hs'⟩ := exists_subset_card_eq (show s.card - 2 ≤ s.card by omega)
    rw [Pairing.card_eq_pred_mul_card (s := s) (t := s') (by omega), ih (s := s') (by omega),
      prod_range_succ']
    have : ∏ j ∈ range k, (s'.card - 2 * j - 1) = ∏ j ∈ range k, (s.card - 2 * (j + 1) - 1) :=
      prod_congr rfl fun j _ => by omega
    rw [this]
    simp only [mul_zero, Nat.sub_zero]
    ring

variable {H ι : Type*} [Fintype H] [DecidableEq H] [Fintype ι]

/-- **Pairings containing a permutation's worth of blocks**: let `φ : ι × Bool → H` be an injective
labelling of `2 |ι|` half-edges and `σ` a permutation of `ι`.  The blocks
`{φ (σ i, false), φ (i, true)}` are `|ι|` pairwise disjoint pairs, and the pairings containing all
of them are as many as the pairings of any set with `2 |ι|` fewer elements. -/
theorem card_blocks_subset_parts {φ : ι × Bool → H} (hφ : Function.Injective φ) (σ : ι ≃ ι)
    {t : Finset H} (ht : t.card + 2 * Fintype.card ι = Fintype.card H) :
    Fintype.card {P : Pairing (univ : Finset H) //
        (univ.image fun i => ({φ (σ i, false), φ (i, true)} : Finset H)) ⊆ P.val.parts} =
      Fintype.card (Pairing t) := by
  have hne (i j : ι) : φ (σ i, false) ≠ φ (j, true) := hφ.ne (by simp)
  have hinj : Function.Injective fun i => ({φ (σ i, false), φ (i, true)} : Finset H) := by
    intro i j h
    have h' : ({φ (σ i, false), φ (i, true)} : Finset H) = {φ (σ j, false), φ (j, true)} := h
    have : φ (i, true) ∈ ({φ (σ j, false), φ (j, true)} : Finset H) := by
      rw [← h']; simp
    simpa [hφ.eq_iff, (hne _ _).symm] using this
  refine Pairing.card_subset_parts _ ?_ ?_ ?_
  · intro B hB
    obtain ⟨i, -, rfl⟩ := mem_image.1 hB
    exact ⟨subset_univ _, card_pair (hne i i)⟩
  · intro B hB B' hB' hBB'
    obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_coe.1 hB)
    obtain ⟨j, -, rfl⟩ := mem_image.1 (mem_coe.1 hB')
    have hij : i ≠ j := fun h => hBB' (by rw [h])
    simp [Function.onFun, Finset.disjoint_left, hφ.eq_iff, hij, σ.injective.eq_iff]
  · rw [card_image_of_injective _ hinj, card_univ, card_univ]
    exact ht

section Cycles

variable {V : Type*} [DecidableEq V]

/-- **Rooted directed cycle skeletons** of length `k` in the configuration model with half-edges
`H` and vertex map `vert`: a tuple `q = ((a_i, b_i))_{i < k}` of ordered pairs of distinct
half-edges, the pair `i` sitting at a vertex `v_i = vert a_i = vert b_i`, the vertices `v_i`
pairwise distinct.  The `k` pairs `{b_i, a_{i+1}}` (indices mod `k`) are the edges of a directed
cycle `v_0 → v_1 → ⋯ → v_{k-1} → v_0`.  For `k ≥ 3` each cycle of the graph is the skeleton of
`2k` tuples (`k` roots, two directions); we count tuples, not cycles. -/
def rootedCycles (vert : H → V) (k : ℕ) : Finset (Fin k → H × H) :=
  {q | (∀ i, vert (q i).1 = vert (q i).2 ∧ (q i).1 ≠ (q i).2) ∧
    Function.Injective fun i => vert (q i).1}

theorem injective_cond_of_mem_rootedCycles {vert : H → V} {k : ℕ} {q : Fin k → H × H}
    (hq : q ∈ rootedCycles vert k) :
    Function.Injective fun p : Fin k × Bool => cond p.2 (q p.1).2 (q p.1).1 := by
  obtain ⟨hv, hinj⟩ := mem_filter.1 hq |>.2
  rintro ⟨i, b⟩ ⟨j, b'⟩ h
  have hvert : ∀ (i : Fin k) (b : Bool), vert (cond b (q i).2 (q i).1) = vert (q i).1 := by
    intro i b
    cases b
    · rfl
    · exact (hv i).1.symm
  have hij : i = j := hinj (by simpa only [hvert] using congrArg vert h)
  subst hij
  cases b <;> cases b'
  · rfl
  · exact absurd h (hv i).2
  · exact absurd h.symm (hv i).2
  · rfl

/-- **First moment of the rooted directed cycles**: if `2k ≤ |H|`, then
`∏_{j < k} (|H| - 2j - 1) · ∑_P #{q ∈ rootedCycles k | all blocks {b_i, a_{i+1}} of q lie in P}
  = #Pairing · #rootedCycles k`. -/
theorem prod_mul_sum_card_filter_blocks_subset_parts (vert : H → V) (k : ℕ)
    (hk : 2 * k ≤ Fintype.card H) :
    (∏ j ∈ range k, (Fintype.card H - 2 * j - 1)) *
        ∑ P : Pairing (univ : Finset H),
          #{q ∈ rootedCycles vert k | (univ.image fun i : Fin k =>
            ({(q (finRotate k i)).1, (q i).2} : Finset H)) ⊆ P.val.parts} =
      Fintype.card (Pairing (univ : Finset H)) * #(rootedCycles vert k) := by
  obtain ⟨t, -, ht⟩ := exists_subset_card_eq (show Fintype.card H - 2 * k ≤ (univ : Finset H).card
    by simp)
  have ht' : t.card + 2 * Fintype.card (Fin k) = Fintype.card H := by
    simp only [Fintype.card_fin]; omega
  have hsum : ∑ P : Pairing (univ : Finset H),
      #{q ∈ rootedCycles vert k | (univ.image fun i : Fin k =>
        ({(q (finRotate k i)).1, (q i).2} : Finset H)) ⊆ P.val.parts} =
      #(rootedCycles vert k) * Fintype.card (Pairing t) := by
    simp only [card_filter]
    rw [sum_comm]
    rw [← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun q hq => ?_
    rw [sum_boole, Nat.cast_id, ← Fintype.card_subtype]
    exact card_blocks_subset_parts (injective_cond_of_mem_rootedCycles hq) (finRotate k) ht'
  rw [hsum, Pairing.card_eq_prod_mul_card (s := (univ : Finset H)) (t := t) k (by simp; omega)]
  simp only [card_univ]
  ring

variable [Fintype V]

/-- **Number of rooted directed cycle skeletons, `d`-regular case**:
`|V|^{\underline k} (d (d - 1))^k`
(an injective sequence of `k` vertices, and an ordered pair of distinct half-edges at each). -/
theorem card_rootedCycles_of_regular (vert : H → V) {d : ℕ} (hd : ∀ v, #{h | vert h = v} = d)
    (k : ℕ) :
    #(rootedCycles vert k) = (Fintype.card V).descFactorial k * (d * (d - 1)) ^ k := by
  have hfiber (v : Fin k → V) (hv : Function.Injective v) :
      #{q ∈ rootedCycles vert k | (fun i => vert (q i).1) = v} = (d * (d - 1)) ^ k := by
    have : {q ∈ rootedCycles vert k | (fun i => vert (q i).1) = v} =
        Fintype.piFinset fun i => ({h | vert h = v i} : Finset H).offDiag := by
      ext q
      simp only [rootedCycles, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, mem_offDiag,
        funext_iff]
      constructor
      · rintro ⟨⟨hq, -⟩, h⟩ i
        exact ⟨h i, (hq i).1.symm.trans (h i), (hq i).2⟩
      · intro h
        exact ⟨⟨fun i => ⟨(h i).1.trans (h i).2.1.symm, (h i).2.2⟩,
          fun i j hij => hv (by simpa only [(h i).1, (h j).1] using hij)⟩, fun i => (h i).1⟩
    rw [this, Fintype.card_piFinset]
    simp only [offDiag_card, hd, prod_const, card_univ, Fintype.card_fin, Nat.mul_sub_one]
  have hmaps : ∀ q ∈ rootedCycles vert k,
      (fun i => vert (q i).1) ∈ univ.filter fun v : Fin k → V => Function.Injective v :=
    fun q hq => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hq).2.2⟩
  rw [card_eq_sum_card_fiberwise hmaps,
    sum_congr rfl fun v hv => hfiber v (mem_filter.1 hv).2, sum_const, smul_eq_mul]
  congr 1
  rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin k) V),
    Fintype.card_embedding_eq, Fintype.card_fin]

/-- **Mean number of rooted directed cycle skeletons present in a uniform pairing, `d`-regular
case**: for an even number `|H| ≥ 2k` of half-edges,
`E[#{q ∈ rootedCycles k | all blocks of q in P}] = |V|^{\underline k} (d (d - 1))^k /
  ∏_{j < k} (|H| - 2j - 1)`. -/
theorem sum_card_rootedCycles_div_card_of_regular (vert : H → V) {d : ℕ}
    (hd : ∀ v, #{h | vert h = v} = d) {k : ℕ} (hH : Even (Fintype.card H))
    (hk : 2 * k ≤ Fintype.card H) :
    (∑ P : Pairing (univ : Finset H),
        (#{q ∈ rootedCycles vert k | (univ.image fun i : Fin k =>
          ({(q (finRotate k i)).1, (q i).2} : Finset H)) ⊆ P.val.parts} : ℝ)) /
        Fintype.card (Pairing (univ : Finset H)) =
      (Fintype.card V).descFactorial k * ((d * (d - 1) : ℕ) : ℝ) ^ k /
        ∏ j ∈ range k, ((Fintype.card H : ℝ) - 2 * j - 1) := by
  have hP : (Fintype.card (Pairing (univ : Finset H)) : ℝ) ≠ 0 := by
    exact_mod_cast card_ne_zero_of_even (s := (univ : Finset H)) (by simpa using hH)
  have hfac : ∀ j ∈ range k, ((Fintype.card H - 2 * j - 1 : ℕ) : ℝ) =
      (Fintype.card H : ℝ) - 2 * j - 1 := fun j hj => by
    have := mem_range.1 hj
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  have hprod : ∏ j ∈ range k, ((Fintype.card H : ℝ) - 2 * j - 1) ≠ 0 :=
    prod_ne_zero_iff.2 fun j hj => by
      have := mem_range.1 hj
      have : (2 * j + 2 : ℝ) ≤ Fintype.card H := by exact_mod_cast (by omega : 2 * j + 2 ≤ _)
      linarith
  have h := congrArg (Nat.cast : ℕ → ℝ) (prod_mul_sum_card_filter_blocks_subset_parts vert k hk)
  rw [card_rootedCycles_of_regular vert hd k] at h
  push_cast [prod_congr rfl hfac] at h
  rw [div_eq_div_iff hP hprod]
  push_cast
  linarith

section Limit

open Filter Topology

variable {I : Type*} {l : Filter I} {Vs Hs : I → Type*} [∀ i, Fintype (Vs i)]
  [∀ i, DecidableEq (Vs i)] [∀ i, Fintype (Hs i)] [∀ i, DecidableEq (Hs i)] {d : ℕ}
  {vert : ∀ i, Hs i → Vs i}

/-- **The configuration model has `O(1)` rooted directed `k`-cycles**: for a family of
`d`-regular configuration models (`d ≥ 1`) with `|V i| → ∞` vertices and an even number of
half-edges, the mean number of rooted directed `k`-cycle skeletons present in a uniform pairing
tends to `(d - 1)^k`.  Dividing by the `2k` rootings and orientations gives the classical
`(d - 1)^k / (2k)` cycles of length `k ≥ 3`. -/
theorem tendsto_sum_card_rootedCycles_div_card (hd : ∀ i v, #{h | vert i h = v} = d)
    (hn : Tendsto (fun i => Fintype.card (Vs i)) l atTop) (hd1 : 1 ≤ d)
    (hH : ∀ᶠ i in l, Even (Fintype.card (Hs i))) (k : ℕ) :
    Tendsto (fun i =>
      (∑ P : Pairing (univ : Finset (Hs i)),
          (#{q ∈ rootedCycles (vert i) k | (univ.image fun j : Fin k =>
            ({(q (finRotate k j)).1, (q j).2} : Finset (Hs i))) ⊆ P.val.parts} : ℝ)) /
        Fintype.card (Pairing (univ : Finset (Hs i))))
      l (𝓝 (((d : ℝ) - 1) ^ k)) := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  obtain ⟨n, hV⟩ : ∃ n : I → ℕ, ∀ i, Fintype.card (Vs i) = n i := ⟨_, fun _ => rfl⟩
  simp only [hV] at hn
  have hfac (j : ℕ) : Tendsto (fun i =>
      ((n i : ℝ) - j) * (d * (d - 1)) / (n i * d - 2 * j - 1)) l (𝓝 ((d : ℝ) - 1)) := by
    let g : ℝ → ℝ := fun t => (1 - j * t) * (d * (d - 1)) / (d - (2 * j + 1) * t)
    have hg : ContinuousAt g 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hd')
    have hg0 : g 0 = (d : ℝ) - 1 := by
      simp only [g, mul_zero, sub_zero]
      field_simp
    refine tendsto_of_eventually_eq_comp_one_div hn hg hg0 ?_
    filter_upwards [hn.eventually_ge_atTop (2 * j + 2)] with i hi
    have hn1 : (2 * (j : ℝ) + 2) ≤ n i := by exact_mod_cast hi
    have hn0 : (n i : ℝ) ≠ 0 := ne_of_gt (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
    have h1 : (n i : ℝ) * d - 2 * j - 1 ≠ 0 := by nlinarith
    have h2 : (d : ℝ) - (2 * j + 1) * (1 / n i) ≠ 0 := by
      intro h
      field_simp at h
      nlinarith
    simp only [g]
    field_simp
    congr 1
    ring
  have hlim := tendsto_finsetProd (range k) fun j _ => hfac j
  simp only [prod_const, card_range] at hlim
  refine hlim.congr' ?_
  filter_upwards [hn.eventually_ge_atTop (2 * k + 2), hH] with i hi hHi
  have hcard : Fintype.card (Hs i) = n i * d := by
    rw [card_eq_mul_of_regular (vert i) (hd i), hV]
  have key := sum_card_rootedCycles_div_card_of_regular (vert i) (hd i) (k := k) hHi
    (by rw [hcard]; nlinarith)
  rw [hcard, hV] at key
  rw [key, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  have e : (((d * (d - 1) : ℕ) : ℝ)) ^ k = ∏ _j ∈ range k, ((d : ℝ) * (d - 1)) := by
    simp [prod_const, Nat.cast_sub hd1]
  rw [e, ← prod_mul_distrib, ← prod_div_distrib]
  refine prod_congr rfl fun j hj => ?_
  have hj := mem_range.1 hj
  push_cast [Nat.cast_sub (by omega : j ≤ n i)]
  ring

end Limit

end Cycles

end Finpartition.Pairing
