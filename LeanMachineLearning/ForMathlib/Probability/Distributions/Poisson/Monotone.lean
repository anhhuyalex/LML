/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Compound
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Monotonicity of the Poisson law in its mean, and its tails

A Poisson variable with larger mean is stochastically larger: the Poisson integral of a monotone
function (`lintegral_poissonMeasure_mono`), and the Poisson measure of an upper set
(`poissonMeasure_mono_of_isUpperSet`), are monotone in the mean. The tails `Po(r) {n > k}`
tend to `0` as `k → ∞` (`tendsto_poissonMeasure_Ioi_atTop`) and are therefore small uniformly over
all means bounded by a given `r` (`exists_poissonMeasure_Ioi_le`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-- The Poisson integral of a monotone function is monotone in the mean. -/
theorem lintegral_poissonMeasure_mono {F : ℕ → ℝ≥0∞} (hF : Monotone F) {a b : ℝ≥0} (hab : a ≤ b) :
    ∫⁻ n, F n ∂poissonMeasure a ≤ ∫⁻ n, F n ∂poissonMeasure b := by
  obtain ⟨c, rfl⟩ : ∃ c, b = a + c := ⟨b - a, (add_tsub_cancel_of_le hab).symm⟩
  have h := lintegral_comp_sum_pi_poissonMeasure (M := Bool) (r := fun x => _root_.cond x a c) F
  simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false] at h
  rw [← h]
  have h2 : ∫⁻ n, F (n true) ∂Measure.pi (fun x : Bool => poissonMeasure (_root_.cond x a c)) =
      ∫⁻ n, F n ∂poissonMeasure a := by
    have := (measurePreserving_eval (fun x : Bool => poissonMeasure (_root_.cond x a c))
      true).lintegral_comp (measurable_from_nat (f := F))
    simpa using this
  rw [← h2]
  exact lintegral_mono fun n => hF (Nat.le_add_right _ _)

/-- The Poisson measure of an upper set of `ℕ` is monotone in the mean. -/
theorem poissonMeasure_mono_of_isUpperSet {s : Set ℕ} (hs : IsUpperSet s) {a b : ℝ≥0}
    (hab : a ≤ b) : poissonMeasure a s ≤ poissonMeasure b s := by
  have hF : Monotone (s.indicator (fun _ : ℕ => (1 : ℝ≥0∞))) := fun m n hmn => by
    by_cases hm : m ∈ s
    · simp [hm, hs hmn hm]
    · simp [hm]
  have := lintegral_poissonMeasure_mono hF hab
  simpa [lintegral_indicator_one (MeasurableSet.of_discrete)] using this

/-- The Poisson tails `Po(r) {n > k}` tend to `0`. -/
theorem tendsto_poissonMeasure_Ioi_atTop (r : ℝ≥0) :
    Tendsto (fun k : ℕ => poissonMeasure r (Ioi k)) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop (μ := poissonMeasure r) (s := fun k : ℕ => Ioi k)
    (fun k => MeasurableSet.of_discrete.nullMeasurableSet)
    (fun m n hmn => Ioi_subset_Ioi hmn) ⟨0, measure_ne_top _ _⟩
  have e : (⋂ k : ℕ, Ioi k) = ∅ := by
    ext n
    simp only [mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false, not_forall, not_lt]
    exact ⟨n, le_rfl⟩
  simp only [e, measure_empty] at h
  exact h

/-- The Poisson tails are uniformly small over all means bounded by `r`. -/
theorem exists_poissonMeasure_Ioi_le (r : ℝ≥0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ a ≤ r, poissonMeasure a (Ioi k) ≤ ε := by
  obtain ⟨k, hk⟩ := ((tendsto_poissonMeasure_Ioi_atTop r).eventually
    (ge_mem_nhds hε)).exists
  exact ⟨k, fun a ha => (poissonMeasure_mono_of_isUpperSet (IsUpperSet.Ioi k) ha).trans hk⟩

end ProbabilityTheory
