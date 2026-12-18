/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# Centering a finite Gaussian family

A finite Gaussian family is a centered measurable Gaussian family plus a deterministic vector
(`ProbabilityTheory.HasGaussianLaw.exists_measurable_centered`). This removes the measurability and
centering hypotheses from statements that are invariant under deterministic shifts.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

/-- A finite Gaussian family is almost surely equal to a measurable centered Gaussian family plus a
deterministic vector; the second moments of the centered family are the variances. -/
theorem HasGaussianLaw.exists_measurable_centered {Ω α : Type*} [Finite α] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {g : α → Ω → ℝ} (hg : HasGaussianLaw (fun ω a => g a ω) P) :
    ∃ (f : α → Ω → ℝ) (m : α → ℝ), HasGaussianLaw (fun ω a => f a ω) P ∧
      (∀ a, Measurable (f a)) ∧ (∀ a, ∫ ω, f a ω ∂P = 0) ∧
      (∀ a, ∫ ω, f a ω ^ 2 ∂P = Var[g a; P]) ∧ ∀ᵐ ω ∂P, ∀ a, g a ω = f a ω + m a := by
  have := Fintype.ofFinite α
  have hP := hg.isProbabilityMeasure
  have hgm : ∀ a, AEMeasurable (g a) P := fun a => hg.aemeasurable.eval a
  have hg2 : ∀ a, MemLp (g a) 2 P := fun a => (hg.eval a).memLp_two
  let f : α → Ω → ℝ := fun a ω => (hgm a).mk _ ω - P[g a]
  have hae : ∀ a, f a =ᵐ[P] fun ω => g a ω - P[g a] := fun a =>
    (hgm a).ae_eq_mk.mono fun ω hω => by simp only [f, ← hω]
  refine ⟨f, fun a => P[g a], ?_, fun a => (hgm a).measurable_mk.sub_const _, fun a => ?_,
    fun a => ?_, ?_⟩
  · have := hg.isGaussian_map
    have h1 := (IsGaussian.hasGaussianLaw (X := fun x : α → ℝ => x - fun a => P[g a])
      (P := P.map fun ω a => g a ω) (by fun_prop)).isGaussian_map
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hg.aemeasurable] at h1
    exact HasGaussianLaw.congr ⟨hg.aemeasurable.sub_const _, h1⟩
      ((ae_all_iff.2 hae).mono fun ω hω => funext fun a => (hω a).symm)
  · rw [integral_congr_ae (hae a), integral_sub ((hg2 a).integrable one_le_two)
      (integrable_const _)]
    simp
  · rw [integral_congr_ae ((hae a).mono fun ω hω => congrArg (· ^ 2) hω),
      variance_eq_integral (hgm a)]
  · filter_upwards [ae_all_iff.2 hae] with ω hω a
    rw [hω a, sub_add_cancel]
/-- For a Gaussian family, a bound on the second moments bounds the variances. -/
theorem HasGaussianLaw.variance_le_of_integral_sq_le {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {g : α → Ω → ℝ} (hg : HasGaussianLaw (fun ω a => g a ω) P) {v : ℝ}
    (hv : ∀ a, ∫ ω, g a ω ^ 2 ∂P ≤ v) (a : α) : Var[g a; P] ≤ v :=
  have := hg.isProbabilityMeasure
  (variance_le_expectation_sq (hg.aemeasurable.eval a).aestronglyMeasurable).trans (hv a)

end ProbabilityTheory
