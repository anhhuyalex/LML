/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.Model
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Compound
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProductMeasure

/-!
# The diluted SK model: the rare event of the cavity argument

In the proof of Proposition 6.2.6 the site `i` is removed. With overwhelming probability no
clause carrying a term contains both `i` and another site of the support `K` of the observable;
the exceptional event (Talagrand's `Ω₁` in (6.25)) has probability `O(1/N)`. In the per-clause
form of the disorder, the counts of the clauses through `i` are independent Poisson variables of
mean `λ`, and we bound the probability of the exceptional event by `|K \ {i}| (p - 1) γ / (N - 1)`,
with `γ = λ binom(N-1, p-1)`.

## Main declarations

* `SpinGlasses.card_filter_subset_clause`, `SpinGlasses.card_filter_subset_clause_le`: counting
  the clauses that contain a given set.
* `SpinGlasses.card_clause_not_disjoint_singleton_le`,
  `SpinGlasses.card_clause_not_disjoint_singleton`: counting the clauses through a site.
* `SpinGlasses.card_mul_card_filter_pair_subset_clause_le`: counting the clauses through two sites.
* `SpinGlasses.measure_exists_clause_ne_zero_not_disjoint_le`: the bound on `P(Ω₁)`;
  `SpinGlasses.measureReal_exists_clause_ne_zero_not_disjoint_le` in real numbers.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], (6.25).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SpinGlasses

variable {ι T : Type*} [Fintype ι] [DecidableEq ι]

/-- **The number of clauses containing a given set `t` of sites** is `binom(N - |t|, p - |t|)`
when `|t| ≤ p`. -/
theorem card_filter_subset_clause (p : ℕ) {t : Finset ι} (ht : t.card ≤ p) :
    #{I : {I : Finset ι // I.card = p} | t ⊆ I.val} =
      (Fintype.card ι - t.card).choose (p - t.card) := by
  rw [← card_map (Function.Embedding.subtype _)]
  have hmap : (({I : {I : Finset ι // I.card = p} | t ⊆ I.val} : Finset _).map
      (Function.Embedding.subtype _)) =
      ({x ∈ powersetCard p (univ : Finset ι) | t ⊆ x} : Finset (Finset ι)) := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype,
      mem_powersetCard, subset_univ]
    exact ⟨fun ⟨I, hI, hx⟩ => hx ▸ ⟨I.property, hI⟩, fun ⟨hx, htx⟩ => ⟨⟨x, hx⟩, htx, rfl⟩⟩
  rw [hmap, card_filter_powersetCard_subset t univ p (subset_univ t) ht, card_univ]

/-- The number of clauses containing a given set `t` of sites is at most
`binom(N - |t|, p - |t|)` (with equality when `|t| ≤ p`, `card_filter_subset_clause`). -/
theorem card_filter_subset_clause_le (p : ℕ) (t : Finset ι) :
    #{I : {I : Finset ι // I.card = p} | t ⊆ I.val} ≤
      (Fintype.card ι - t.card).choose (p - t.card) := by
  by_cases ht : t.card ≤ p
  · exact (card_filter_subset_clause p ht).le
  · rw [card_eq_zero.2 (filter_eq_empty_iff.2
      fun (I : {I : Finset ι // I.card = p}) _ hI => ht (I.property ▸ card_le_card hI))]
    exact Nat.zero_le _

/-- At most `binom(N - 1, p - 1)` clauses pass through a given site. -/
theorem card_clause_not_disjoint_singleton_le (p : ℕ) (i : ι) :
    Fintype.card {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val {i}} ≤
      (Fintype.card ι - 1).choose (p - 1) := by
  have h := card_filter_subset_clause_le p ({i} : Finset ι)
  rw [card_singleton] at h
  refine le_of_eq_of_le ?_ h
  rw [Fintype.card_subtype]
  congr 1; ext I; simp [disjoint_singleton_right]

/-- Exactly `binom(N - 1, q)` clauses of size `q + 1` pass through a given site. -/
theorem card_clause_not_disjoint_singleton (q : ℕ) (i : ι) :
    Fintype.card {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val {i}} =
      (Fintype.card ι - 1).choose q := by
  have h := card_filter_subset_clause (q + 1) (t := {i}) (by simp)
  rw [card_singleton, Nat.add_sub_cancel] at h
  rw [Fintype.card_subtype, ← h]
  congr 1; ext I; simp [disjoint_singleton_right]

/-- The number of clauses containing two given sites, times `N - 1`, is at most
`(p - 1) binom(N - 1, p - 1)` (with equality when `2 ≤ p`). -/
theorem card_mul_card_filter_pair_subset_clause_le (p : ℕ) {i j : ι} (hij : i ≠ j) :
    (Fintype.card ι - 1) * #{I : {I : Finset ι // I.card = p} | {i, j} ⊆ I.val} ≤
      (p - 1) * (Fintype.card ι - 1).choose (p - 1) := by
  have h2 : ({i, j} : Finset ι).card = 2 := card_pair hij
  by_cases hp : 2 ≤ p
  · have hN : 2 ≤ Fintype.card ι := h2 ▸ card_le_univ _
    have h := card_filter_subset_clause_le p {i, j}
    rw [h2] at h
    have hc := Nat.add_one_mul_choose_eq (Fintype.card ι - 2) (p - 2)
    rw [show Fintype.card ι - 2 + 1 = Fintype.card ι - 1 by omega,
      show p - 2 + 1 = p - 1 by omega] at hc
    calc (Fintype.card ι - 1) * #{I : {I : Finset ι // I.card = p} | {i, j} ⊆ I.val}
        ≤ (Fintype.card ι - 1) * (Fintype.card ι - 2).choose (p - 2) := Nat.mul_le_mul_left _ h
      _ = _ := by rw [hc, mul_comm]
  · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun (I : {I : Finset ι // I.card = p}) _ hI =>
      hp (I.property ▸ h2 ▸ card_le_card hI))]
    simp

/-- **The rare event (6.25), per-clause form.** For the clauses through the site `i`, with
independent counts `Po(λ)`, the probability `P` that a clause carrying a term meets `K \ {i}`
satisfies `(N - 1) P ≤ λ |K \ {i}| (p - 1) binom(N - 1, p - 1)`, that is,
`P ≤ |K \ {i}| (p - 1) γ / (N - 1)` with `γ = λ binom(N - 1, p - 1)`. -/
theorem measure_exists_clause_ne_zero_not_disjoint_le [MeasurableSpace T] (p : ℕ)
    (ν : Measure T) [IsProbabilityMeasure ν] (r : ℝ≥0) (i : ι) (K : Finset ι) :
    (Fintype.card ι - 1 : ℕ) *
      Measure.pi (fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val {i}} =>
        (poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν))
        {ω | ∃ C, (ω C).1 ≠ 0 ∧ ¬ Disjoint (C.val.val.erase i) K} ≤
      r * ((K.erase i).card * ((p - 1) * (Fintype.card ι - 1).choose (p - 1)) : ℕ) := by
  set 𝒞 : Finset {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val {i}} :=
    {C | ¬ Disjoint (C.val.val.erase i) K}
  have hset : {ω : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val {i}} → ℕ × (ℕ → T) |
      ∃ C, (ω C).1 ≠ 0 ∧ ¬ Disjoint (C.val.val.erase i) K} = {ω | ∃ C ∈ 𝒞, (ω C).1 ≠ 0} := by
    ext ω; simp [𝒞, and_comm]
  rw [hset]
  refine (mul_le_mul_right (measure_exists_count_ne_zero_le ν (fun _ => r) 𝒞) _).trans ?_
  rw [sum_const, nsmul_eq_mul]
  suffices hcount : (Fintype.card ι - 1) * 𝒞.card ≤
      (K.erase i).card * ((p - 1) * (Fintype.card ι - 1).choose (p - 1)) by
    calc ((Fintype.card ι - 1 : ℕ) : ℝ≥0∞) * (𝒞.card * r)
        = r * ((Fintype.card ι - 1) * 𝒞.card : ℕ) := by push_cast; ring
      _ ≤ _ := by gcongr
  -- count the clauses through `i` that meet `K \ {i}`
  have hsub : 𝒞.map (Function.Embedding.subtype _) ⊆
      (K.erase i).biUnion fun j => {I : {I : Finset ι // I.card = p} | {i, j} ⊆ I.val} := by
    intro I hI
    simp only [mem_map, Function.Embedding.coe_subtype, 𝒞, mem_filter, mem_univ, true_and] at hI
    obtain ⟨C, hC, rfl⟩ := hI
    obtain ⟨j, hjC, hjK⟩ := not_disjoint_iff.1 hC
    have hiC : i ∈ C.val.val := by simpa [disjoint_singleton_right] using C.property
    refine mem_biUnion.2 ⟨j, mem_erase.2 ⟨(mem_erase.1 hjC).1, hjK⟩, ?_⟩
    simp only [mem_filter, mem_univ, true_and, insert_subset_iff, singleton_subset_iff]
    exact ⟨hiC, (mem_erase.1 hjC).2⟩
  calc (Fintype.card ι - 1) * 𝒞.card
      = (Fintype.card ι - 1) * (𝒞.map (Function.Embedding.subtype _)).card := by rw [card_map]
    _ ≤ (Fintype.card ι - 1) * ∑ j ∈ K.erase i,
        #{I : {I : Finset ι // I.card = p} | {i, j} ⊆ I.val} :=
      Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ j ∈ K.erase i, (Fintype.card ι - 1) *
        #{I : {I : Finset ι // I.card = p} | {i, j} ⊆ I.val} := mul_sum _ _ _
    _ ≤ ∑ _j ∈ K.erase i, (p - 1) * (Fintype.card ι - 1).choose (p - 1) :=
      sum_le_sum fun j hj => card_mul_card_filter_pair_subset_clause_le p (mem_erase.1 hj).1.symm
    _ = _ := by rw [sum_const, smul_eq_mul]

/-- **The rare event (6.25)**: `P ≤ |K| (p - 1) γ / (N - 1)`, for any upper bound `γ` of the mean
number `λ binom(N - 1, p - 1)` of terms through the site `i`. -/
theorem measureReal_exists_clause_ne_zero_not_disjoint_le [MeasurableSpace T] (p : ℕ)
    (ν : Measure T) [IsProbabilityMeasure ν] (r : ℝ≥0) (i : ι) (K : Finset ι)
    (hN : 2 ≤ Fintype.card ι) {γ : ℝ} (hγ : (r : ℝ) * (Fintype.card ι - 1).choose (p - 1) ≤ γ) :
    (Measure.pi fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val {i}} =>
        (poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν)).real
        {ω | ∃ C, (ω C).1 ≠ 0 ∧ ¬ Disjoint (C.val.val.erase i) K} ≤
      K.card * (p - 1 : ℕ) * γ / (Fintype.card ι - 1 : ℕ) := by
  have h := ENNReal.toReal_mono (by finiteness)
    (measure_exists_clause_ne_zero_not_disjoint_le p ν r i K)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.coe_toReal] at h
  have hK : ((K.erase i).card : ℝ) ≤ K.card := by exact_mod_cast card_erase_le
  rw [le_div_iff₀ (Nat.cast_pos.2 (by omega)), mul_comm]
  calc _ ≤ _ := h
    _ = (K.erase i).card * (p - 1 : ℕ) * ((r : ℝ) * (Fintype.card ι - 1).choose (p - 1)) := by
        push_cast; ring
    _ ≤ K.card * (p - 1 : ℕ) * γ := by gcongr

end SpinGlasses
