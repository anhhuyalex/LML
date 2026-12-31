/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.DensityOneConvergence
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Convergence in measure outside a set of density zero, and good sets

Let `g n` be real functions on a probability space such that the measure of `{ε ≤ g n}` is small for
most `n`: for all `ε, δ > 0` the set of all `n` with `δ ≤ μ {ε ≤ g n}` has density zero. Then there
are one set `J` of density one and sets `S n` whose measure tends to `1`, such that `g n (ω n)` is
asymptotically at most zero along `J` for all choices of the points `ω n ∈ S n`.

## Main results

* `MeasureTheory.exists_compl_density_zero_and_measurableSet`: the sets `J` and `S n`.
* `MeasureTheory.exists_eventually_mem_and_mem`: common points of two sequences of good sets.
-/

@[expose] public section

open Filter
open scoped Topology

namespace MeasureTheory

/-- **Good sizes and good points.** If for all `ε, δ > 0` the set of all `n` with
`δ ≤ μ {ε ≤ g n}` has density zero, then there are a set `J`, whose complement has density zero, and
measurable sets `S n`, whose measure tends to `1`, such that `g n (ω n)` is asymptotically at most
zero along `J` for all points `ω n` that are eventually in `S n`. The functions `g n` need not be
measurable. -/
theorem exists_compl_density_zero_and_measurableSet {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g : ℕ → Ω → ℝ}
    (h : ∀ ε > 0, ∀ δ > 0, ∀ δ' > 0, ∀ᶠ N : ℕ in atTop,
      (({n | δ ≤ μ.real {ω | ε ≤ g n ω}} ∩ Set.Iio N).ncard : ℝ) ≤ δ' * N) :
    ∃ J : Set ℕ, Tendsto (fun N : ℕ => ((Jᶜ ∩ Set.Iio N).ncard : ℝ) / N) atTop (𝓝 0) ∧
      ∃ S : ℕ → Set Ω, (∀ n, MeasurableSet (S n)) ∧
        Tendsto (fun n => μ.real (S n)) atTop (𝓝 1) ∧
        ∀ ω : ℕ → Ω, (∀ᶠ n in atTop ⊓ 𝓟 J, ω n ∈ S n) → ∀ ε > 0,
          ∀ᶠ n in atTop ⊓ 𝓟 J, g n (ω n) < ε := by
  classical
  -- `a n` is the smallest `ε` with `μ {ε ≤ g n} ≤ ε`, up to an arbitrarily small error
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ n, a n = sInf {ε | 0 ≤ ε ∧ μ.real {ω | ε ≤ g n ω} ≤ ε} :=
    ⟨_, fun _ => rfl⟩
  have hbdd (n : ℕ) : BddBelow {ε | 0 ≤ ε ∧ μ.real {ω | ε ≤ g n ω} ≤ ε} := ⟨0, fun _ h => h.1⟩
  have ha0 (n : ℕ) : 0 ≤ a n := ha n ▸ Real.sInf_nonneg fun _ h => h.1
  have hale {n : ℕ} {ε : ℝ} (hε : a n < ε) : μ.real {ω | ε ≤ g n ω} ≤ ε := by
    have hne : {ε | 0 ≤ ε ∧ μ.real {ω | ε ≤ g n ω} ≤ ε}.Nonempty :=
      ⟨1, zero_le_one, measureReal_le_one⟩
    obtain ⟨ε', hε', hlt⟩ := exists_lt_of_csInf_lt hne (ha n ▸ hε)
    exact ((measureReal_mono fun ω hω => hlt.le.trans hω).trans hε'.2).trans hlt.le
  obtain ⟨J, hJ, hJa⟩ := exists_compl_density_zero_of_forall_ncard_le (a := a)
    fun ε hε δ hδ => by
      refine (h (ε / 2) (half_pos hε) (ε / 2) (half_pos hε) δ hδ).mono fun N hN => le_trans ?_ hN
      refine Nat.cast_le.2 (Set.ncard_le_ncard (Set.inter_subset_inter_left _ fun n hn => ?_)
        ((Set.finite_Iio N).inter_of_right _))
      by_contra hcon
      have h1 := csInf_le (hbdd n) ⟨(half_pos hε).le, (not_le.1 hcon).le⟩
      rw [← ha] at h1
      linarith [Set.mem_ofPred_eq ▸ hn]
  have hpos (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
  have hlim : ∀ ε > 0, ∀ᶠ n in atTop, n ∈ J → a n + 1 / ((n : ℝ) + 1) < ε := fun ε hε => by
    filter_upwards [eventually_inf_principal.1 (hJa (ε / 2) (half_pos hε)),
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const (half_pos hε)]
      with n h1 h2 hn
    linarith [h1 hn]
  refine ⟨J, hJ, fun n => if n ∈ J then
    (toMeasurable μ {ω | a n + 1 / ((n : ℝ) + 1) ≤ g n ω})ᶜ else Set.univ, fun n => ?_, ?_,
      fun ω hω ε hε => ?_⟩
  · dsimp only
    split_ifs
    · exact (measurableSet_toMeasurable _ _).compl
    · exact .univ
  · refine Metric.tendsto_nhds.2 fun ε hε => (hlim ε hε).mono fun n hn => ?_
    dsimp only
    by_cases hnJ : n ∈ J
    · have h1 := hale (lt_add_of_pos_right (a n) (hpos n))
      rw [ite_eq_left hnJ, probReal_compl_eq_one_sub (measurableSet_toMeasurable _ _),
        Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_nonneg measureReal_nonneg,
        measureReal_def, measure_toMeasurable]
      exact h1.trans_lt (hn hnJ)
    · simpa [ite_eq_right hnJ] using hε
  · filter_upwards [hω, mem_inf_of_left (hlim ε hε), mem_inf_of_right (mem_principal_self J)]
      with n h1 h2 hnJ
    rw [ite_eq_left hnJ] at h1
    exact (not_le.1 fun h3 => h1 (subset_toMeasurable _ _ h3)).trans (h2 hnJ)

/-- **Common points of good sets.** For large `n ∈ A` the probability of `S n` is at least `ε > 0`,
and the probability of `S' n` tends to `1`. Then there is a sequence `ω` with `ω n ∈ S n` for all
large `n ∈ A` and `ω n ∈ S' n` for all large `n ∈ J`, for every `J`. The sets `S n` need not be
measurable. -/
theorem exists_eventually_mem_and_mem {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : Set ℕ} {S S' : ℕ → Set Ω} {ε : ℝ} (hε : 0 < ε)
    (hS : ∀ᶠ n in atTop ⊓ 𝓟 A, ε ≤ μ.real (S n)) (hS' : ∀ n, MeasurableSet (S' n))
    (hS1 : Tendsto (fun n => μ.real (S' n)) atTop (𝓝 1)) (J : Set ℕ) :
    ∃ ω : ℕ → Ω, ∀ᶠ n in atTop, (n ∈ A → ω n ∈ S n) ∧ (n ∈ J → ω n ∈ S' n) := by
  have : Nonempty Ω := μ.nonempty_of_neZero
  refine Eventually.choice (r := fun n z => (n ∈ A → z ∈ S n) ∧ (n ∈ J → z ∈ S' n)) (l := atTop) ?_
  filter_upwards [eventually_inf_principal.1 hS, hS1.eventually_const_lt
    (sub_lt_self 1 (lt_min hε one_pos))] with n h1 h2
  by_cases hn : n ∈ A
  · obtain ⟨z, hz⟩ := nonempty_inter_of_measureReal_lt_add (μ := μ) (hS' n)
      (Set.subset_univ (S n)) (Set.subset_univ _)
      (by rw [probReal_univ]; linarith [h1 hn, min_le_left ε 1])
    exact ⟨z, fun _ => hz.1, fun _ => hz.2⟩
  · obtain ⟨z, hz⟩ := nonempty_of_measureReal_ne_zero
      (((sub_nonneg.2 (min_le_right ε 1)).trans_lt h2).ne')
    exact ⟨z, fun h => absurd h hn, fun _ => hz⟩

end MeasureTheory
