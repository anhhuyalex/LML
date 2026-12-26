/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Approximation.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Sigmoidal activations

## Main results

* `Sigmoidal.exists_abs_le` : a sigmoidal function is bounded.
* `Sigmoidal.measure_ext` : a finite measure is determined by its integrals against the functions
  `σ(⟪w, x⟫ + b)`. This is the uniqueness statement in Cybenko's proof of universal approximation.
-/

@[expose] public section

open Filter Finset MeasureTheory
open scoped Topology RealInnerProductSpace

namespace Approximation

/-- A sigmoidal function is bounded. -/
theorem Sigmoidal.exists_abs_le {σ : ℝ → ℝ} (hσ : Sigmoidal σ) : ∃ M, ∀ z, |σ z| ≤ M := by
  obtain ⟨A, hA⟩ := eventually_atTop.1 (hσ.tendsto_atTop.abs.eventually_le_const
    (show |(1 : ℝ)| < 2 by norm_num))
  obtain ⟨B, hB⟩ := eventually_atBot.1 (hσ.tendsto_atBot.abs.eventually_le_const
    (show |(0 : ℝ)| < 2 by norm_num))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := B) (b := A)).exists_bound_of_continuousOn
    hσ.continuous.continuousOn
  refine ⟨max 2 C, fun z => ?_⟩
  rcases le_total A z with h | h
  · exact (hA z h).trans (le_max_left _ _)
  rcases le_total z B with h' | h'
  · exact (hB z h').trans (le_max_left _ _)
  · exact (hC z ⟨h', h⟩).trans (le_max_right _ _)

/-! ### Uniqueness of measures -/

/-- **A finite measure is determined by its integrals against `σ(⟪w, x⟫ + b)`**, for a sigmoidal
`σ`. For the positive and the negative part of a finite signed measure `μ` this says that `μ = 0` if
all integrals `∫ σ(⟪w, x⟫ + b) dμ` are `0`. -/
theorem Sigmoidal.measure_ext {σ : ℝ → ℝ} (hσ : Sigmoidal σ) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ w b, ∫ x, σ (⟪w, x⟫ + b) ∂μ = ∫ x, σ (⟪w, x⟫ + b) ∂ν) : μ = ν := by
  obtain ⟨M, hM⟩ := hσ.exists_abs_le
  -- the integrals of `σ (n² (⟪w, x⟫ - c) + n)` converge to the measure of a closed half-space
  have key (ρ : Measure E) [IsFiniteMeasure ρ] (w : E) (c : ℝ) :
      Tendsto (fun n : ℕ => ∫ x, σ (⟪((n : ℝ) ^ 2) • w, x⟫ + (n - n ^ 2 * c)) ∂ρ) atTop
        (𝓝 (ρ.real {x | c ≤ ⟪w, x⟫})) := by
    have hm : MeasurableSet {x | c ≤ ⟪w, x⟫} :=
      measurableSet_le measurable_const (by fun_prop)
    rw [← integral_indicator_one hm]
    refine tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun n => (hσ.continuous.comp (by fun_prop)).aestronglyMeasurable) (integrable_const M)
      (fun n => .of_forall fun x => hM _) (.of_forall fun x => ?_)
    have e (n : ℕ) : ⟪((n : ℝ) ^ 2) • w, x⟫ + (n - n ^ 2 * c) = n * (n * (⟪w, x⟫ - c) + 1) := by
      rw [real_inner_smul_left]
      ring
    simp only [e]
    have hn := tendsto_natCast_atTop_atTop (R := ℝ)
    by_cases hx : c ≤ ⟪w, x⟫
    · rw [Set.indicator_of_mem hx]
      refine hσ.tendsto_atTop.comp (tendsto_atTop_mono (fun n => ?_) hn)
      exact le_mul_of_one_le_right n.cast_nonneg
        (by nlinarith [mul_nonneg n.cast_nonneg (sub_nonneg.2 hx)])
    · rw [Set.indicator_of_notMem hx]
      have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (⟪w, x⟫ - c) + 1) atTop atBot :=
        tendsto_atBot_add_const_right _ _ (hn.atTop_mul_const_of_neg (sub_neg.2 (not_le.1 hx)))
      exact hσ.tendsto_atBot.comp (hn.atTop_mul_atBot₀ h1)
  have hproj (w : E) : μ.map (⟪·, w⟫) = ν.map (⟪·, w⟫) := by
    refine Measure.ext_of_Ici _ _ fun c => ?_
    rw [Measure.map_apply (by fun_prop) measurableSet_Ici,
      Measure.map_apply (by fun_prop) measurableSet_Ici]
    have h2 := tendsto_nhds_unique (key μ w c) (by simpa only [h] using key ν w c)
    simp only [real_inner_comm] at h2 ⊢
    exact (measureReal_eq_measureReal_iff).1 h2
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have e (ρ : Measure E) : charFun ρ t = charFun (ρ.map (⟪·, t⟫)) (1 : ℝ) := by
    simpa using charFun_map_eq_charFun_map_inner_one (μ := ρ) (Y := id) aemeasurable_id t
  rw [e, e, hproj]

end Approximation

end
