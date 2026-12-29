/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Moments.SubGamma
import LeanMachineLearning.ForMathlib.Probability.Concentration.LargestConfiguration
import LeanMachineLearning.ForMathlib.Probability.Concentration.LargestPacking

/-!
# Concentration of the longest common subsequence

Let `x (inl i)`, `i ∈ ι`, and `x (inr j)`, `j ∈ κ`, be the letters of two random words. All letters
are independent, but they need not have the same law. A common subsequence is a set `s` of pairs
`(i, j)` with `x (inl i) = x (inr j)`, in which any two pairs are in the same strict order in both
words. Let `L x` be the length of the longest common subsequence. Every pair uses two letters and
every letter is used by at most one pair, so `L` is the size of a largest packing with `r = 2` and
`a = 1` (`LargestPacking.lean`): its variance is at most `2 E L`, its upper tail is sub-gamma, and
its lower tail has the variance proxy `2 E L`.

The equality of letters may be replaced by any measurable relation `r`, for example a similarity of
letters.

## Main results

* `ProbabilityTheory.variance_longestCommonSubsequence_le`: the variance.
* `ProbabilityTheory.hasSubgammaMGF_longestCommonSubsequence`,
  `ProbabilityTheory.measureReal_longestCommonSubsequence_le_sub_le`: the two tails.

## References

* M. Talagrand, *Concentration of measure and isoperimetric inequalities in product spaces*, Publ.
  Math. IHES 81 (1995), Theorem 7.2.1, for the deviation from the median.
-/

open Finset MeasureTheory

public section

namespace ProbabilityTheory

variable {ι κ β : Type*} [Preorder ι] [Preorder κ]

section Packing

variable (r : β → β → Prop)

/-- The common subsequences at a set of pairs: any two pairs are in the same order in both words,
and the letters of every pair are related. -/
private theorem antitone_setOf_common : Antitone fun s : Finset (ι × κ) ↦
    {x : ι ⊕ κ → β | ((s : Set (ι × κ)).Pairwise fun p q ↦
      p.1 < q.1 ∧ p.2 < q.2 ∨ q.1 < p.1 ∧ q.2 < p.2) ∧
        ∀ p ∈ s, r (x (.inl p.1)) (x (.inr p.2))} :=
  fun _ _ hst _ hx ↦ ⟨hx.1.mono (coe_subset.2 hst), fun p hp ↦ hx.2 p (hst hp)⟩

variable [DecidableEq ι] [DecidableEq κ]

/-- Common subsequences at a set of pairs depend only on the letters of these pairs. -/
private theorem dependsOn_setOf_common (s : Finset (ι × κ)) :
    DependsOn (· ∈ {x : ι ⊕ κ → β | ((s : Set (ι × κ)).Pairwise fun p q ↦
      p.1 < q.1 ∧ p.2 < q.2 ∨ q.1 < p.1 ∧ q.2 < p.2) ∧
        ∀ p ∈ s, r (x (.inl p.1)) (x (.inr p.2))})
      {i | ∃ p ∈ s, i ∈ ({.inl p.1, .inr p.2} : Finset (ι ⊕ κ))} :=
  fun x y h ↦ propext <| and_congr_right fun _ ↦ forall₂_congr fun p hp ↦ by
    rw [h (.inl p.1) ⟨p, hp, by simp⟩, h (.inr p.2) ⟨p, hp, by simp⟩]

/-- Every letter is used by at most one pair of a common subsequence. -/
private theorem card_filter_mem_le_one {s : Finset (ι × κ)}
    (hs : (s : Set (ι × κ)).Pairwise fun p q ↦ p.1 < q.1 ∧ p.2 < q.2 ∨ q.1 < p.1 ∧ q.2 < p.2)
    (i : ι ⊕ κ) : #{p ∈ s | i ∈ ({.inl p.1, .inr p.2} : Finset (ι ⊕ κ))} ≤ 1 := by
  refine card_le_one.2 fun p hp q hq ↦ by_contra fun hpq ↦ ?_
  obtain ⟨hp, hpi⟩ := mem_filter.1 hp
  obtain ⟨hq, hqi⟩ := mem_filter.1 hq
  have h := hs hp hq hpq
  rcases i with i | j
  · obtain rfl : i = p.1 := by simpa using hpi
    obtain hq1 : p.1 = q.1 := by simpa using hqi
    simp [hq1] at h
  · obtain rfl : j = p.2 := by simpa using hpi
    obtain hq2 : p.2 = q.2 := by simpa using hqi
    simp [hq2] at h

end Packing

variable [Fintype ι] [Fintype κ] [MeasurableSpace β] (P : ι ⊕ κ → Measure β)
  [∀ i, IsProbabilityMeasure (P i)] {r : β → β → Prop} {L : (ι ⊕ κ → β) → ℕ}

omit [Fintype ι] [Fintype κ] in
/-- The common subsequences at a set of pairs form a measurable set. -/
private theorem measurableSet_setOf_common (hr : MeasurableSet {p : β × β | r p.1 p.2})
    (s : Finset (ι × κ)) : MeasurableSet {x : ι ⊕ κ → β | ((s : Set (ι × κ)).Pairwise fun p q ↦
      p.1 < q.1 ∧ p.2 < q.2 ∨ q.1 < p.1 ∧ q.2 < p.2) ∧
        ∀ p ∈ s, r (x (.inl p.1)) (x (.inr p.2))} := by
  simp only [Set.ofPred_and, Set.ofPred_forall]
  have h (p : ι × κ) : Measurable fun x : ι ⊕ κ → β ↦ (x (.inl p.1), x (.inr p.2)) := by fun_prop
  exact (MeasurableSet.const _).inter (s.measurableSet_biInter fun p _ ↦ hr.preimage (h p))

/-- **The variance of the length of the longest common subsequence** of two random words with
independent letters is at most twice its mean. -/
theorem variance_longestCommonSubsequence_le (hr : MeasurableSet {p : β × β | r p.1 p.2})
    (hL : ∀ x, IsGreatest {n | ∃ s : Finset (ι × κ), ((s : Set (ι × κ)).Pairwise fun p q ↦
      p.1 < q.1 ∧ p.2 < q.2 ∨ q.1 < p.1 ∧ q.2 < p.2) ∧
        (∀ p ∈ s, r (x (.inl p.1)) (x (.inr p.2))) ∧ #s = n} (L x)) :
    Var[fun x ↦ (L x : ℝ); Measure.pi P] ≤ 2 * ∫ x, (L x : ℝ) ∂Measure.pi P := by
  classical
  simp only [← and_assoc] at hL
  simpa using variance_le_mul_integral_of_isGreatest P (measurableSet_setOf_common hr)
    (antitone_setOf_common r) (dependsOn_setOf_common r)
    (fun _ _ hs ↦ card_filter_mem_le_one hs.1) (fun _ ↦ card_le_two) hL

/-- **The length of the longest common subsequence is sub-gamma above its mean `m`**, with the
variance factor `2 m` and the scale `1`. -/
theorem hasSubgammaMGF_longestCommonSubsequence (hr : MeasurableSet {p : β × β | r p.1 p.2})
    (hL : ∀ x, IsGreatest {n | ∃ s : Finset (ι × κ), ((s : Set (ι × κ)).Pairwise fun p q ↦
      p.1 < q.1 ∧ p.2 < q.2 ∨ q.1 < p.1 ∧ q.2 < p.2) ∧
        (∀ p ∈ s, r (x (.inl p.1)) (x (.inr p.2))) ∧ #s = n} (L x)) :
    TauCeti.HasSubgammaMGF (fun x ↦ (L x : ℝ) - ∫ y, (L y : ℝ) ∂Measure.pi P)
      (2 * (∫ y, (L y : ℝ) ∂Measure.pi P).toNNReal) 1 (Measure.pi P) := by
  classical
  simp only [← and_assoc] at hL
  simpa using hasSubgammaMGF_of_isGreatest P (measurableSet_setOf_common hr)
    (antitone_setOf_common r) (dependsOn_setOf_common r)
    (fun _ _ hs ↦ card_filter_mem_le_one hs.1) (fun _ ↦ card_le_two) hL

/-- **The lower tail of the length of the longest common subsequence** has twice its mean as
variance proxy. -/
theorem measureReal_longestCommonSubsequence_le_sub_le [StandardBorelSpace β]
    (hr : MeasurableSet {p : β × β | r p.1 p.2})
    (hL : ∀ x, IsGreatest {n | ∃ s : Finset (ι × κ), ((s : Set (ι × κ)).Pairwise fun p q ↦
      p.1 < q.1 ∧ p.2 < q.2 ∨ q.1 < p.1 ∧ q.2 < p.2) ∧
        (∀ p ∈ s, r (x (.inl p.1)) (x (.inr p.2))) ∧ #s = n} (L x))
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi P).real {x | (L x : ℝ) ≤ ∫ y, (L y : ℝ) ∂Measure.pi P - t} ≤
      Real.exp (-t ^ 2 / (2 * (2 * ∫ y, (L y : ℝ) ∂Measure.pi P))) := by
  classical
  simp only [← and_assoc] at hL
  simpa using measureReal_le_integral_sub_of_isGreatest_packing P (measurableSet_setOf_common hr)
    (antitone_setOf_common r) (dependsOn_setOf_common r)
    (fun _ _ hs ↦ card_filter_mem_le_one hs.1) (fun _ ↦ card_le_two) hL ht

end ProbabilityTheory
