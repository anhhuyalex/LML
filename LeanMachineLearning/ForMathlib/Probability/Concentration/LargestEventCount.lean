/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.Probability.Concentration.LargestConfiguration

/-!
# The largest number of independent events that occur together

Let `Y k` be independent random variables, and let `A e k` be sets, for `e` in a finite set. For
each `e` count the `k` with `Y k ∈ A e k`. The largest of these counts is the size of a largest
configuration, so its variance is at most its mean. Examples are the number of balls in the fullest
box and the congestion of a network whose routes are chosen independently.

## Main results

* `ProbabilityTheory.isGreatest_sup'_card_filter_mem`: the largest count as a largest configuration.
* `ProbabilityTheory.variance_sup'_card_filter_mem_le_integral`: the variance is at most the mean.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Example 3.16, for the congestion of a network.
-/

open Finset MeasureTheory

public section

namespace ProbabilityTheory

variable {Ω κ : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The largest number of coordinates `k` with `y k ∈ A e k`, over `e ∈ s`, is the size of a largest
configuration: a set `t` of coordinates is a configuration if all of them satisfy this for the same
`e`. -/
theorem isGreatest_sup'_card_filter_mem [Fintype κ] {E : Type*} {β : κ → Type*} {s : Finset E}
    (hs : s.Nonempty) (A : E → ∀ k, Set (β k)) [∀ e k, DecidablePred (· ∈ A e k)]
    (y : ∀ k, β k) :
    IsGreatest {n | ∃ t : Finset κ, (∃ e ∈ s, ∀ k ∈ t, y k ∈ A e k) ∧ #t = n}
      (s.sup' hs fun e ↦ #{k | y k ∈ A e k}) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨e, he, h⟩ := exists_mem_eq_sup' hs fun e ↦ #{k | y k ∈ A e k}
    exact ⟨({k | y k ∈ A e k} : Finset κ), ⟨e, he, fun k hk ↦ (mem_filter_univ k).1 hk⟩, h.symm⟩
  · rintro _ ⟨t, ⟨e, he, ht⟩, rfl⟩
    exact (card_le_card fun k hk ↦ (mem_filter_univ k).2 (ht k hk)).trans
      (le_sup' (fun e ↦ #{k | y k ∈ A e k}) he)

/-- **The largest number of independent events that occur together.** Let `Y k` be independent. For
every `e` in a finite set, count the `k` with `Y k ∈ A e k`. The variance of the largest count is at
most its mean. For example, this is the number of balls in the fullest box. -/
theorem variance_sup'_card_filter_mem_le_integral [Fintype κ] {E : Type*} {β : κ → Type*}
    [∀ k, MeasurableSpace (β k)] {Y : ∀ k, Ω → β k} (hind : iIndepFun Y μ)
    (hY : ∀ k, AEMeasurable (Y k) μ) {s : Finset E} (hs : s.Nonempty) {A : E → ∀ k, Set (β k)}
    (hA : ∀ e ∈ s, ∀ k, MeasurableSet (A e k)) [∀ e k, DecidablePred (· ∈ A e k)] :
    Var[fun ω ↦ ((s.sup' hs fun e ↦ #{k | Y k ω ∈ A e k} : ℕ) : ℝ); μ] ≤
      ∫ ω, ((s.sup' hs fun e ↦ #{k | Y k ω ∈ A e k} : ℕ) : ℝ) ∂μ := by
  have := hind.isProbabilityMeasure
  have (k : κ) : IsProbabilityMeasure (μ.map (Y k)) :=
    (Measure.isProbabilityMeasure_map_iff (hY k)).2 inferInstance
  set N : (∀ k, β k) → ℕ := fun y ↦ s.sup' hs fun e ↦ #{k | y k ∈ A e k} with hN
  set Q : Finset κ → Set (∀ k, β k) := fun t ↦ {y | ∃ e ∈ s, ∀ k ∈ t, y k ∈ A e k} with hQ
  have hQm (t : Finset κ) : MeasurableSet (Q t) := by
    have h : Q t = ⋃ e ∈ s, ⋂ k ∈ t, (fun y ↦ y k) ⁻¹' A e k := by ext y; simp [hQ]
    rw [h]
    exact .biUnion s.countable_toSet fun e he ↦ .biInter t.countable_toSet fun k _ ↦
      (hA e he k).preimage (measurable_pi_apply k)
  have hgr (y : ∀ k, β k) : IsGreatest {n | ∃ t, y ∈ Q t ∧ #t = n} (N y) :=
    isGreatest_sup'_card_filter_mem hs A y
  have hmain := variance_le_integral_of_isGreatest (fun k ↦ μ.map (Y k)) hQm
    (fun t t' h y ⟨e, he, hy⟩ ↦ ⟨e, he, fun k hk ↦ hy k (h hk)⟩)
    (fun t y z h ↦ propext (exists_congr fun e ↦ and_congr_right fun _ ↦
      forall₂_congr fun k hk ↦ by rw [h k hk])) hgr
  have hNm : Measurable fun y ↦ (N y : ℝ) :=
    measurable_from_top.comp (measurable_of_isGreatest hQm hgr)
  have hYm : AEMeasurable (fun ω k ↦ Y k ω) μ := .of_eval hY
  rw [← (iIndepFun_iff_map_fun_eq_pi_map hY).1 hind, variance_map hNm.aemeasurable hYm,
    integral_map hYm hNm.aestronglyMeasurable] at hmain
  exact hmain

end ProbabilityTheory
