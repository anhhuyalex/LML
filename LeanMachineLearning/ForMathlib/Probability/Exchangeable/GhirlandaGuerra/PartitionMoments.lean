/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.FiniteSupportApproximation
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.OverlapLawUniqueness
import LeanMachineLearning.ForMathlib.Probability.PointProcess.PoissonDirichlet.DecreasingWeights
import LeanMachineLearning.ForMathlib.Topology.Algebra.InfiniteSum.PiProd
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.Identities
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.ProductMeasure
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.RandomMeasure
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture

/-!
# The Ghirlanda–Guerra identities for a random measure on a countable space

Let `G ω` be a random probability measure on a countable space `X`, and let `σ 0, σ 1, …` be a
sample from `G ω`. The overlap `R l l'` of two replicas is `1` if `σ l = σ l'` and `0` otherwise.
The event that all the replicas in each block of a partition agree has the probability
`E ∏ k, ∑ x, G{x} ^ s k`, where `s k` are the sizes of the blocks.

If the law of `R` satisfies the Ghirlanda–Guerra identities, then these numbers satisfy a recursion.
If `R 0 1 = 1` has the same probability for two random measures that satisfy the identities, then
the arrays have the same law, because the overlaps are ultrametric. So all the numbers agree, and
they determine the law of the masses in decreasing order.

## Main results

* `ProbabilityTheory.measureReal_forall_replica_eq`: the probability that the replicas in each block
  agree.
* `ProbabilityTheory.measureReal_forall_replica_eq_and_eq_new`,
  `ProbabilityTheory.measureReal_forall_replica_eq_and_eq_of_ne`: the same probability after a new
  replica joins a block, and after two blocks are merged.
* `ProbabilityTheory.GhirlandaGuerra.sum_mul_integral_prod_tsum_pow`: the recursion, Eq. (2.39).
* `ProbabilityTheory.GhirlandaGuerra.eq_of_measureReal_overlap_eq`: uniqueness of the law of the
  array.
* `ProbabilityTheory.GhirlandaGuerra.identDistrib_real_singleton`: uniqueness of the law of the
  decreasing masses, the main part of Theorem 2.8.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 2.2.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

namespace ProbabilityTheory

/-- For natural numbers `s k`, `k ∈ K`, there is a map from `∑ k, s k` replicas to the set `K` of
the blocks, such that the block `k` has `s k` replicas. -/
private theorem exists_blocks {K : Type*} [Fintype K] [DecidableEq K] (s : K → ℕ) :
    ∃ b : Fin (∑ k, s k) → K, (∀ {M : Type} [AddCommMonoid M] (φ : K → M),
      ∑ i, φ (b i) = ∑ k, s k • φ k) ∧ ∀ k, Fintype.card {i // b i = k} = s k := by
  obtain ⟨e⟩ : Nonempty ((Σ k, Fin (s k)) ≃ Fin (∑ k, s k)) :=
    ⟨Fintype.equivFinOfCardEq (by simp)⟩
  have hsum {M : Type} [AddCommMonoid M] (φ : K → M) :
      ∑ i, φ (e.symm i).1 = ∑ k, s k • φ k := by
    rw [← e.sum_comp, Fintype.sum_sigma]
    simp
  refine ⟨fun i => (e.symm i).1, hsum, fun m => ?_⟩
  rw [Fintype.card_subtype, card_filter, hsum fun k => if k = m then 1 else 0]
  simp

/-- The family of the masses of the points is a measurable function of the measure. -/
theorem measurable_real_singleton {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSingletonClass X] {G : Ω → Measure X} (hG : Measurable G) :
    Measurable fun ω x => (G ω).real {x} := measurable_pi_iff.2 fun x =>
  ((Measure.measurable_coe (measurableSet_singleton x)).comp hG).ennreal_toReal

section Array

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [Countable X]
  [MeasurableSingletonClass X] [DecidableEq X] {P : Measure Ω} {G : Ω → Measure X}
  [∀ ω, IsProbabilityMeasure (G ω)] {Λ : Measure (ℕ → ℕ → ℝ)}

omit [∀ ω, IsProbabilityMeasure (G ω)] in
/-- Events for the array of the overlaps are events for the sample. -/
theorem measureReal_setOf_overlap
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      fun σ l l' => if σ l = σ l' then 1 else 0) {p : (ℕ → ℕ → ℝ) → Prop}
    (hp : MeasurableSet {R | p R}) :
    Λ.real {R | p R} = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).real
      {σ | p fun l l' => if σ l = σ l' then 1 else 0} := by
  rw [hΛ, map_measureReal_apply (measurable_array_of_uncurry
    (K := fun x y : X => if x = y then (1 : ℝ) else 0) (measurable_of_countable _)) hp]
  rfl

variable [IsProbabilityMeasure P] (hG : Measurable G)

include hG

omit [DecidableEq X] in
/-- **The probability that the replicas in each block agree.** Let `b` map the first `n` replicas
onto a finite set of blocks. The probability that two replicas agree whenever they are in the same
block is `E ∏ k, ∑ x, G{x} ^ s k`, where `s k` is the number of the replicas in the block `k`. -/
theorem measureReal_forall_replica_eq {n : ℕ} {K : Type*} [Fintype K] [DecidableEq K]
    {b : Fin n → K} (hb : Function.Surjective b) :
    (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).real
        {σ | ∀ i j : Fin n, b i = b j → σ i = σ j} =
      ∫ ω, ∏ k, ∑' x, (G ω).real {x} ^ Fintype.card {i // b i = k} ∂P := by
  classical
  -- the function `g` of the array with the entries `σ l`
  let g : (Fin n → Fin n → X) → ℝ := fun R => if ∀ i j, b i = b j → R i i = R j j then 1 else 0
  have h := integral_map_bind_infinitePi_eq_tsum (P := P) hG (K := fun x _ : X => x)
    rfl (measurable_of_countable g).stronglyMeasurable (C := 1)
    fun x => by simp only [g]; split_ifs <;> simp
  have hmap := integral_map (μ := P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω)
    (φ := fun (σ : ℕ → X) (l _ : ℕ) => σ l) (Measurable.aemeasurable (by fun_prop))
    (f := fun R => g fun l l' => R l l') ((measurable_of_countable g).comp
      (f := fun (R : ℕ → ℕ → X) (l l' : Fin n) => R l l') (by fun_prop)).aestronglyMeasurable
  have hA : MeasurableSet {σ : ℕ → X | ∀ i j : Fin n, b i = b j → σ i = σ j} := by
    simp only [Set.ofPred_forall]
    exact .iInter fun i => .iInter fun j => .iInter fun _ =>
      measurableSet_eq_fun (by fun_prop) (by fun_prop)
  rw [← integral_indicator_one hA]
  refine (integral_congr_ae (.of_forall fun σ => ?_)).trans (hmap.symm.trans
    (h.trans (integral_congr_ae (.of_forall fun ω => ?_))))
  · simp [g, Set.indicator]
  · have hs := ENNReal.summable_toReal (f := fun x => G ω {x}) (by
      have := (G ω).tsum_indicator_apply_singleton Set.univ .univ
      simp only [Set.indicator_univ] at this
      simp [this])
    refine (tsum_congr fun τ => ?_).trans (tsum_prod_pi_fiber_eq b hb hs)
    simp only [g, smul_eq_mul, Measure.real]
    congr

omit [DecidableEq X] in
/-- If a new replica joins the block of `j`, then the replicas in each block agree with the
probability `E ∏ k, ∑ x, G{x} ^ s k`, in which the exponent of the block of `j` is increased by
one. -/
theorem measureReal_forall_replica_eq_and_eq_new {n : ℕ} {K : Type*} [Fintype K] [DecidableEq K]
    {b : Fin n → K} (hb : Function.Surjective b) (j : Fin n) :
    (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).real
        {σ | (∀ i i' : Fin n, b i = b i' → σ i = σ i') ∧ σ j = σ n} =
      ∫ ω, ∏ k, ∑' x, (G ω).real {x} ^ (if k = b j then Fintype.card {i // b i = k} + 1
        else Fintype.card {i // b i = k}) ∂P := by
  have hsurj : Function.Surjective (Fin.snoc b (b j) : Fin (n + 1) → K) := fun k =>
    (hb k).imp' Fin.castSucc fun i hi => by rw [Fin.snoc_castSucc, hi]
  have hcard (m : K) : Fintype.card {i // (Fin.snoc b (b j) : Fin (n + 1) → K) i = m} =
      if m = b j then Fintype.card {i // b i = m} + 1 else Fintype.card {i // b i = m} := by
    simp only [Fintype.card_subtype, card_filter, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last, eq_comm (a := b j)]
    split_ifs <;> rfl
  have h := measureReal_forall_replica_eq (P := P) hG hsurj
  simp only [hcard] at h
  rw [← h]
  refine congrArg _ (Set.ext fun σ => ⟨fun ⟨h1, h2⟩ i i' => ?_,
    fun h1 => ⟨fun i i' hi => ?_, ?_⟩⟩)
  · induction i using Fin.lastCases <;> induction i' using Fin.lastCases <;>
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    · simp
    · exact fun hi => h2.symm.trans (h1 _ _ hi)
    · exact fun hi => (h1 _ _ hi).trans h2
    · exact h1 _ _
  · exact h1 i.castSucc i'.castSucc (by simpa using hi)
  · exact h1 j.castSucc (Fin.last _) (by simp)

omit [DecidableEq X] in
/-- If the blocks of `j` and `l` are merged, then the replicas in each block agree with the
probability `E (∑ x, G{x} ^ (s k₀ + s k₁)) ∏ m, ∑ x, G{x} ^ s m`, where `k₀` and `k₁` are the two
blocks and the product is over the other blocks `m`. -/
theorem measureReal_forall_replica_eq_and_eq_of_ne {n : ℕ} {K : Type*} [Fintype K] [DecidableEq K]
    {b : Fin n → K} (hb : Function.Surjective b) {j l : Fin n} (hl : b l ≠ b j) :
    (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).real
        {σ | (∀ i i' : Fin n, b i = b i' → σ i = σ i') ∧ σ j = σ l} =
      ∫ ω, (∑' x, (G ω).real {x} ^
          (Fintype.card {i // b i = b j} + Fintype.card {i // b i = b l})) *
        ∏ m ∈ (univ.erase (b j)).erase (b l), ∑' x, (G ω).real {x} ^
          Fintype.card {i // b i = m} ∂P := by
  let g : Fin n → {m // m ≠ b l} := fun i =>
    if h : b i = b l then ⟨b j, hl.symm⟩ else ⟨b i, h⟩
  have hg (i : Fin n) : (g i).val = if b i = b l then b j else b i := by
    simp only [g]; split_ifs <;> rfl
  have hgsurj : Function.Surjective g := fun m => (hb m.val).imp fun i hi =>
    Subtype.ext (by rw [hg, hi, ite_eq_right m.property])
  have hgcard (m : {m // m ≠ b l}) : Fintype.card {i // g i = m} =
      if m.val = b j then Fintype.card {i // b i = b j} + Fintype.card {i // b i = b l}
        else Fintype.card {i // b i = m.val} := by
    have hm := m.property
    simp only [Fintype.card_subtype, Subtype.ext_iff, hg]
    split_ifs with h
    · rw [← card_union_of_disjoint (disjoint_filter.2 fun i _ h1 h2 => hl (h2.symm.trans h1)),
        ← filter_or]
      refine congrArg _ (filter_congr fun i _ => ?_)
      split_ifs with h' <;> simp [h, h']
    · refine congrArg _ (filter_congr fun i _ => ?_)
      split_ifs with h'
      · simp [h', Ne.symm h, hm.symm]
      · rfl
  have h' := measureReal_forall_replica_eq (P := P) hG hgsurj
  simp only [hgcard] at h'
  have hset : {σ : ℕ → X | (∀ i i' : Fin n, b i = b i' → σ i = σ i') ∧ σ j = σ l} =
      {σ | ∀ i i' : Fin n, g i = g i' → σ i = σ i'} := by
    refine Set.ext fun σ => ⟨fun ⟨h1, h2⟩ i i' hi => ?_, fun h1 => ⟨fun i i' hi => h1 i i' ?_,
      h1 j l ?_⟩⟩
    · have hi := congrArg Subtype.val hi
      rw [hg, hg] at hi
      split_ifs at hi with ha hb hb
      · exact h1 i i' (ha.trans hb.symm)
      · exact (h1 i l ha).trans (h2.symm.trans (h1 j i' hi))
      · exact (h1 i j hi).trans (h2.trans (h1 l i' hb.symm))
      · exact h1 i i' hi
    · exact Subtype.ext (by rw [hg, hg, hi])
    · exact Subtype.ext (by rw [hg, hg, ite_eq_right hl.symm, ite_eq_left rfl])
  rw [hset, h']
  refine integral_congr_ae (.of_forall fun ω => ?_)
  beta_reduce
  rw [← prod_subtype (univ.erase (b l)) (p := fun m => m ≠ b l) (by simp) fun m =>
      ∑' x, (G ω).real {x} ^ (if m = b j then Fintype.card {i // b i = b j} +
        Fintype.card {i // b i = b l} else Fintype.card {i // b i = m}),
    ← mul_prod_erase _ _ (mem_erase.2 ⟨hl.symm, mem_univ _⟩), erase_right_comm]
  exact congrArg₂ _ (by rw [ite_eq_left rfl]) (prod_congr rfl fun m hm => by
    rw [ite_eq_right (ne_of_mem_erase (mem_of_mem_erase hm))])

/-- Two replicas agree with the probability `E ∑ x, G{x} ^ 2`. -/
theorem measureReal_overlap_eq_integral_tsum_sq
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      fun σ l l' => if σ l = σ l' then 1 else 0) :
    Λ.real {R | R 0 1 = 1} = ∫ ω, ∑' x, (G ω).real {x} ^ 2 ∂P := by
  have h := measureReal_forall_replica_eq (P := P) hG (b := fun _ : Fin 2 => ())
    fun _ => ⟨0, rfl⟩
  rw [measureReal_setOf_overlap hΛ (measurableSet_eq_fun (by fun_prop) measurable_const)]
  refine Eq.trans (congrArg _ (Set.ext fun σ => ?_)) (h.trans (by simp))
  simp [Fin.forall_fin_two, eq_comm (a := σ 1)]

/-- **The identities for the event that the replicas in each block agree.** The sum over `l`
contains the events that also the replicas `j` and `l` agree. -/
theorem GhirlandaGuerra.mul_measureReal_forall_replica_eq (h : GhirlandaGuerra Λ)
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      fun σ l l' => if σ l = σ l' then 1 else 0) {n : ℕ} {K : Type*} (b : Fin n → K) (j : Fin n) :
    n * (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).real
        {σ | (∀ i i' : Fin n, b i = b i' → σ i = σ i') ∧ σ j = σ n} =
      (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).real
        {σ | ∀ i i' : Fin n, b i = b i' → σ i = σ i'} * Λ.real {R | R 0 1 = 1} +
      ∑ l ∈ univ.erase j, (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).real
        {σ | (∀ i i' : Fin n, b i = b i' → σ i = σ i') ∧ σ j = σ l} := by
  have := isProbabilityMeasure_of_eq_map_bind hG (K := fun x y => if x = y then (1 : ℝ) else 0) hΛ
  have hs : MeasurableSet {x : {p : Fin n × Fin n // p.1 ≠ p.2} → ℝ |
      ∀ p, b p.val.1 = b p.val.2 → x p = 1} := by
    simp only [Set.ofPred_forall]
    exact .iInter fun p => .iInter fun _ => measurableSet_eq_fun (by fun_prop) measurable_const
  have hiff (σ : ℕ → X) : (fun p : {p : Fin n × Fin n // p.1 ≠ p.2} =>
      if σ p.val.1 = σ p.val.2 then (1 : ℝ) else 0) ∈ {x : {p : Fin n × Fin n // p.1 ≠ p.2} → ℝ |
      ∀ p, b p.val.1 = b p.val.2 → x p = 1} ↔ ∀ i i' : Fin n, b i = b i' → σ i = σ i' := by
    refine ⟨fun hσ i i' hi => ?_, fun hσ p hp => ite_eq_left (hσ _ _ hp)⟩
    by_contra hne
    have := hσ ⟨(i, i'), fun h => hne (congrArg (fun i : Fin n => σ i) h)⟩ hi
    simp [hne] at this
  -- the events for the array as events for the sample
  have hev (l : ℕ) : Λ.real {R | offDiag[n, R] ∈ {x | ∀ p, b p.val.1 = b p.val.2 → x p = 1} ∧
      R j l ∈ ({1} : Set ℝ)} = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).real
        {σ | (∀ i i' : Fin n, b i = b i' → σ i = σ i') ∧ σ j = σ l} := by
    rw [measureReal_setOf_overlap hΛ (p := fun R => offDiag[n, R] ∈ _ ∧ R j l ∈ ({1} : Set ℝ))
      (.inter (hs.preimage (by fun_prop)) ((measurableSet_singleton 1).preimage (by fun_prop)))]
    refine congrArg _ (Set.ext fun σ => and_congr (hiff σ) ?_)
    simp
  have hev' : Λ.real {R | offDiag[n, R] ∈ {x | ∀ p, b p.val.1 = b p.val.2 → x p = 1}} =
      (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).real
        {σ | ∀ i i' : Fin n, b i = b i' → σ i = σ i'} := by
    rw [measureReal_setOf_overlap hΛ (p := fun R => offDiag[n, R] ∈ _)
      (hs.preimage (by fun_prop))]
    exact congrArg _ (Set.ext fun σ => hiff σ)
  have key := congrArg ENNReal.toReal (h.measure_eq j hs (measurableSet_singleton 1))
  rw [ENNReal.toReal_add (by finiteness) (ENNReal.sum_lt_top.2 fun _ _ => measure_lt_top _ _).ne,
    ENNReal.toReal_sum fun l _ => measure_ne_top _ _] at key
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← Measure.real_def, hev, hev'] at key
  exact key

/-- **The recursion for the moments** (Panchenko, Eq. (2.39)). Let the array of the overlaps satisfy
the Ghirlanda–Guerra identities, and let `p` be the probability that two replicas agree. Let
`S (s) = E ∏ k, ∑ x, G{x} ^ s k` for positive integers `s k`, `k ∈ K`. If one exponent `s k₀` is
increased by one, then `S` is a combination of `S (s)`, with the coefficient `s k₀ - 1 + p`, and of
the numbers for which two blocks `k₀` and `k` are merged, with the coefficients `s k`. -/
theorem GhirlandaGuerra.sum_mul_integral_prod_tsum_pow (h : GhirlandaGuerra Λ)
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      fun σ l l' => if σ l = σ l' then 1 else 0) {K : Type*} [Fintype K] [DecidableEq K] {s : K → ℕ}
    (hs : ∀ k, 0 < s k) (k₀ : K) :
    ((∑ k, s k : ℕ) : ℝ) *
        ∫ ω, ∏ k, ∑' x, (G ω).real {x} ^ (if k = k₀ then s k + 1 else s k) ∂P =
      (s k₀ - 1 + Λ.real {R | R 0 1 = 1}) * ∫ ω, ∏ k, ∑' x, (G ω).real {x} ^ s k ∂P +
        ∑ k ∈ univ.erase k₀, s k * ∫ ω, (∑' x, (G ω).real {x} ^ (s k₀ + s k)) *
          ∏ m ∈ (univ.erase k₀).erase k, ∑' x, (G ω).real {x} ^ s m ∂P := by
  obtain ⟨b, hsum, hcard⟩ := exists_blocks s
  have hsurj : Function.Surjective b := fun k => by
    obtain ⟨i⟩ := Fintype.card_pos_iff.1 ((hs k).trans_eq (hcard k).symm)
    exact ⟨i.val, i.property⟩
  obtain ⟨j, rfl⟩ := hsurj k₀
  have key := h.mul_measureReal_forall_replica_eq hG hΛ b j
  have hS := measureReal_forall_replica_eq (P := P) hG hsurj
  have hnew := measureReal_forall_replica_eq_and_eq_new (P := P) hG hsurj j
  have hmerge (l : Fin (∑ k, s k)) (hl : b l ≠ b j) :=
    measureReal_forall_replica_eq_and_eq_of_ne (P := P) hG hsurj hl
  simp only [hcard] at hS hnew hmerge
  have hsame (l : Fin (∑ k, s k)) (hl : b l = b j) :
      {σ : ℕ → X | (∀ i i' : Fin (∑ k, s k), b i = b i' → σ i = σ i') ∧ σ j = σ l} =
        {σ | ∀ i i' : Fin (∑ k, s k), b i = b i' → σ i = σ i'} :=
    Set.ext fun σ => and_iff_left_of_imp fun hσ => hσ j l hl.symm
  obtain ⟨f, hf0, hf⟩ : ∃ f : K → ℝ, f (b j) = ∫ ω, ∏ k, ∑' x, (G ω).real {x} ^ s k ∂P ∧
      ∀ k ≠ b j, f k = ∫ ω, (∑' x, (G ω).real {x} ^ (s (b j) + s k)) *
        ∏ m ∈ (univ.erase (b j)).erase k, ∑' x, (G ω).real {x} ^ s m ∂P :=
    ⟨Function.update (fun k => ∫ ω, (∑' x, (G ω).real {x} ^ (s (b j) + s k)) *
        ∏ m ∈ (univ.erase (b j)).erase k, ∑' x, (G ω).real {x} ^ s m ∂P) (b j) _,
      Function.update_self .., fun k hk => Function.update_of_ne hk ..⟩
  have hterm (l : Fin (∑ k, s k)) : (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).real
      {σ | (∀ i i' : Fin (∑ k, s k), b i = b i' → σ i = σ i') ∧ σ j = σ l} = f (b l) := by
    by_cases hl : b l = b j
    · rw [hsame l hl, hS, hl, hf0]
    · rw [hmerge l hl, hf _ hl]
  have hall := (add_sum_erase univ (fun l => f (b l)) (mem_univ j)).trans (hsum f)
  rw [← add_sum_erase univ (fun k => s k • f k) (mem_univ (b j))] at hall
  simp only [nsmul_eq_mul] at hall
  rw [hnew, hS, sum_congr rfl fun l _ => hterm l, ← hf0] at key
  rw [key, ← hf0, ← sum_congr (s₁ := univ.erase (b j)) (f := fun k => (s k : ℝ) * f k) rfl
    fun k hk => congrArg _ (hf k (ne_of_mem_erase hk))]
  linear_combination hall

end Array

section Uniqueness

variable {Ω Ω' X X' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X]
  [Countable X] [MeasurableSingletonClass X] [DecidableEq X] [MeasurableSpace X'] [Countable X']
  [MeasurableSingletonClass X'] [DecidableEq X'] {P : Measure Ω} [IsProbabilityMeasure P]
  {P' : Measure Ω'} [IsProbabilityMeasure P'] {G : Ω → Measure X} {G' : Ω' → Measure X'}
  [∀ ω, IsProbabilityMeasure (G ω)] [∀ ω, IsProbabilityMeasure (G' ω)]
  {Λ Λ' : Measure (ℕ → ℕ → ℝ)}

omit [IsProbabilityMeasure P] [∀ ω, IsProbabilityMeasure (G ω)] in
/-- The array of the overlaps has the entries `0` and `1`, with the entries `1` on the diagonal. It
is symmetric and ultrametric. -/
private theorem ae_overlap_array
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      fun σ l l' => if σ l = σ l' then 1 else 0) :
    (∀ᵐ R ∂Λ, ∀ l l', R l l' = R l' l) ∧ (∀ᵐ R ∂Λ, ∀ l, R l l = 1) ∧
      (∀ᵐ R ∂Λ, ∀ l₁ l₂ l₃, l₁ ≠ l₂ → l₁ ≠ l₃ → l₂ ≠ l₃ → min (R l₁ l₃) (R l₂ l₃) ≤ R l₁ l₂) ∧
      ∀ᵐ R ∂Λ, R 0 1 ∈ Set.range fun b : Bool => if b then (1 : ℝ) else 0 := by
  have hm : Measurable fun (σ : ℕ → X) (l l' : ℕ) => if σ l = σ l' then (1 : ℝ) else 0 :=
    measurable_array_of_uncurry (K := fun x y : X => if x = y then (1 : ℝ) else 0)
      (measurable_of_countable _)
  have hae {p : (ℕ → ℕ → ℝ) → Prop} (hp : MeasurableSet {R | p R})
      (h : ∀ σ : ℕ → X, p fun l l' => if σ l = σ l' then 1 else 0) : ∀ᵐ R ∂Λ, p R := by
    rw [hΛ]
    exact (ae_map_iff hm.aemeasurable hp).2 (.of_forall h)
  refine ⟨hae ?_ fun σ l l' => by simp only [eq_comm], hae ?_ fun σ l => by simp, hae ?_
    fun σ l₁ l₂ l₃ _ _ _ => ?_, hae ?_ fun σ => ⟨decide (σ 0 = σ 1), by simp⟩⟩
  · simp only [Set.ofPred_forall]
    exact .iInter fun l => .iInter fun l' => measurableSet_eq_fun (by fun_prop) (by fun_prop)
  · simp only [Set.ofPred_forall]
    exact .iInter fun l => measurableSet_eq_fun (by fun_prop) measurable_const
  · simp only [Set.ofPred_forall]
    exact .iInter fun l₁ => .iInter fun l₂ => .iInter fun l₃ => .iInter fun _ => .iInter fun _ =>
      .iInter fun _ => measurableSet_le (by fun_prop) (by fun_prop)
  · beta_reduce
    split_ifs <;> simp_all
  · exact (Set.finite_range _).measurableSet.preimage (by fun_prop)

variable (hG : Measurable G) (hG' : Measurable G')
  (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
    fun σ l l' => if σ l = σ l' then 1 else 0)
  (hΛ' : Λ' = (P'.bind fun ω => Measure.infinitePi fun _ : ℕ => G' ω).map
    fun σ l l' => if σ l = σ l' then 1 else 0)
  (h : GhirlandaGuerra Λ) (h' : GhirlandaGuerra Λ')
  (h01 : Λ.real {R | R 0 1 = 1} = Λ'.real {R | R 0 1 = 1})

include hG hG' hΛ hΛ' h h' h01

/-- **The law of the overlaps is unique.** Let the arrays of the overlaps of samples from two random
measures on countable spaces satisfy the Ghirlanda–Guerra identities. If two replicas agree with the
same probability, then the arrays have the same law. -/
theorem GhirlandaGuerra.eq_of_measureReal_overlap_eq : Λ = Λ' := by
  have := isProbabilityMeasure_of_eq_map_bind hG (K := fun x y => if x = y then (1 : ℝ) else 0) hΛ
  have := isProbabilityMeasure_of_eq_map_bind hG' (K := fun x y => if x = y then (1 : ℝ) else 0) hΛ'
  obtain ⟨hs, hd, hu, hr⟩ := ae_overlap_array hΛ
  obtain ⟨hs', hd', hu', hr'⟩ := ae_overlap_array hΛ'
  have hm : Measurable fun R : ℕ → ℕ → ℝ => R 0 1 := by fun_prop
  have hlaw : Λ.map (fun R => R 0 1) = Λ'.map fun R => R 0 1 := by
    have he : Function.Injective fun b : Bool => if b then (1 : ℝ) else 0 := fun a b => by
      cases a <;> cases b <;> simp
    have hms := (Set.finite_range fun b : Bool => if b then (1 : ℝ) else 0).measurableSet
    have hr := (ae_map_iff hm.aemeasurable hms).2 hr
    have hr' := (ae_map_iff hm.aemeasurable hms).2 hr'
    have h1 : Λ.map (fun R => R 0 1) {1} = Λ'.map (fun R => R 0 1) {1} := by
      rw [Measure.map_apply hm (measurableSet_singleton 1),
        Measure.map_apply hm (measurableSet_singleton 1)]
      exact (measureReal_eq_measureReal_iff).1 h01
    have h0 {μ : Measure ℝ} [IsProbabilityMeasure μ]
        (hμ : ∀ᵐ x ∂μ, x ∈ Set.range fun b : Bool => if b then (1 : ℝ) else 0) :
        μ {0} = 1 - μ {1} := by
      rw [← prob_compl_eq_one_sub (measurableSet_singleton 1)]
      refine measure_congr (hμ.mono ?_)
      rintro x ⟨b, rfl⟩
      cases b <;> simp
    rw [Measure.eq_sum_smul_dirac_of_ae_mem_range he hr,
      Measure.eq_sum_smul_dirac_of_ae_mem_range he hr']
    refine congrArg _ (funext fun b => congrArg (· • _) ?_)
    cases b
    · simpa using (h0 hr).trans ((congrArg _ h1).trans (h0 hr').symm)
    · simpa using h1
  have hK := measurable_of_countable (Function.uncurry fun x y : X => if x = y then (1 : ℝ) else 0)
  have hK' :=
    measurable_of_countable (Function.uncurry fun x y : X' => if x = y then (1 : ℝ) else 0)
  have hoff := h.map_offDiag_eq h'
    (fun e _ => map_comp_injective_of_eq_map_bind hG hK hΛ e.injective)
    (fun e _ => map_comp_injective_of_eq_map_bind hG' hK' hΛ' e.injective) hs hs' hu hu' hlaw
  rw [← map_offDiag_map_eq_of_ae_apply_self_eq hd, hoff, map_offDiag_map_eq_of_ae_apply_self_eq hd']

end Uniqueness

/-- **The law of the decreasing weights is unique** (the main part of Panchenko, Theorem 2.8). Let
the masses `G{0} ≥ G{1} ≥ …` of two random probability measures on `ℕ` be decreasing, and let the
arrays of the overlaps of their samples satisfy the Ghirlanda–Guerra identities. If two replicas
agree with the same probability, then the sequences of the masses have the same law. -/
theorem GhirlandaGuerra.identDistrib_real_singleton {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {G : Ω → Measure ℕ} {G' : Ω' → Measure ℕ}
    [∀ ω, IsProbabilityMeasure (G ω)] [∀ ω, IsProbabilityMeasure (G' ω)]
    {Λ Λ' : Measure (ℕ → ℕ → ℝ)} (hG : Measurable G) (hG' : Measurable G')
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      fun σ l l' => if σ l = σ l' then 1 else 0)
    (hΛ' : Λ' = (P'.bind fun ω => Measure.infinitePi fun _ : ℕ => G' ω).map
      fun σ l l' => if σ l = σ l' then 1 else 0)
    (h : GhirlandaGuerra Λ) (h' : GhirlandaGuerra Λ')
    (h01 : Λ.real {R | R 0 1 = 1} = Λ'.real {R | R 0 1 = 1})
    (hanti : ∀ᵐ ω ∂P, Antitone fun n => (G ω).real {n})
    (hanti' : ∀ᵐ ω ∂P', Antitone fun n => (G' ω).real {n}) :
    IdentDistrib (fun ω n => (G ω).real {n}) (fun ω n => (G' ω).real {n}) P P' := by
  have hmem (μ : Measure ℕ) [IsProbabilityMeasure μ] (hμ : Antitone fun n => μ.real {n}) :
      (fun n => μ.real {n}) ∈ 𝕍 := by
    refine ⟨fun n => measureReal_nonneg, hμ, ?_⟩
    have := μ.tsum_indicator_apply_singleton Set.univ .univ
    simp only [Set.indicator_univ] at this
    simp [this]
  refine identDistrib_of_poissonDirichlet_powerSum_products P P' _ _
    (measurable_real_singleton hG).aemeasurable (measurable_real_singleton hG').aemeasurable
    (hanti.mono fun ω => hmem _) (hanti'.mono fun ω => hmem _) fun k s hs => ?_
  obtain ⟨b, -, hcard⟩ := exists_blocks s
  have hsurj : Function.Surjective b := fun k => by
    obtain ⟨i⟩ := Fintype.card_pos_iff.1 ((Nat.zero_lt_two.trans_le (hs k)).trans_eq (hcard k).symm)
    exact ⟨i.val, i.property⟩
  have h1 := measureReal_forall_replica_eq (P := P) hG hsurj
  have h2 := measureReal_forall_replica_eq (P := P') hG' hsurj
  have hp : MeasurableSet {R : ℕ → ℕ → ℝ | ∀ i j : Fin (∑ k, s k), b i = b j → R i j = 1} := by
    simp only [Set.ofPred_forall]
    exact .iInter fun i => .iInter fun j => .iInter fun _ =>
      measurableSet_eq_fun (by fun_prop) measurable_const
  have h3 := measureReal_setOf_overlap hΛ hp
  have h4 := measureReal_setOf_overlap hΛ' hp
  simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not] at h3 h4
  simp only [hcard] at h1 h2
  rw [h.eq_of_measureReal_overlap_eq hG hG' hΛ hΛ' h' h01] at h3
  exact h1.symm.trans (h3.symm.trans (h4.trans h2))

end ProbabilityTheory
