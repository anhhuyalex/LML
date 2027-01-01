/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The Neyman--Pearson lemma

Let `μ` and `ν` be two measures, and let `B` be a set on which `ν` is large compared with `μ`, in
the sense that `ν ≥ ℓ μ` on `B` and `ν ≤ ℓ μ` outside of `B`. Then `B` has the largest `ν`-measure
among all sets whose `μ`-measure is at most that of `B`. In the language of statistics, the
likelihood ratio test is most powerful among the tests of its level.

## Main results

* `MeasureTheory.measure_le_measure_of_le_mul`: the lemma for two measures.
* `MeasureTheory.setLIntegral_le_setLIntegral_of_measure_le`: the lemma for a density.

## References

* J. Neyman and E. S. Pearson, *On the problem of the most efficient tests of statistical
  hypotheses*, Phil. Trans. R. Soc. Lond. A 231 (1933), 289--337.
-/

public section

open scoped ENNReal

namespace MeasureTheory

/-- **The Neyman--Pearson lemma**: let `ν ≥ ℓ μ` on `B \\ A` and `ν ≤ ℓ μ` on `A \\ B`. If the
`μ`-measure of `A` is at most that of `B`, then the same holds for `ν`. -/
theorem measure_le_measure_of_le_mul {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} {A B : Set Ω} (hA : NullMeasurableSet A μ) (hB : NullMeasurableSet B μ)
    (hB' : NullMeasurableSet B ν) (hA' : NullMeasurableSet A ν)
    {ℓ : ℝ≥0∞} (hAB : ν (A \ B) ≤ ℓ * μ (A \ B)) (hBA : ℓ * μ (B \ A) ≤ ν (B \ A))
    (hfin : μ (A ∩ B) ≠ ∞) (h : μ A ≤ μ B) : ν A ≤ ν B := by
  have h1 : μ (A \ B) ≤ μ (B \ A) := by
    rw [← measure_inter_add_sdiff₀ A hB, ← measure_inter_add_sdiff₀ B hA, Set.inter_comm B A] at h
    exact (ENNReal.add_le_add_iff_left hfin).1 h
  rw [← measure_inter_add_sdiff₀ A hB', ← measure_inter_add_sdiff₀ B hA', Set.inter_comm B A]
  exact add_le_add_right (hAB.trans ((mul_le_mul_right h1 ℓ).trans hBA)) _

/-- **The Neyman--Pearson lemma for densities**: let `B` be a set on which the density `L` is at
least `ℓ`, and outside of which it is at most `ℓ`. Then `B` has the largest integral of `L` among
all sets whose measure is at most that of `B`. -/
theorem setLIntegral_le_setLIntegral_of_measure_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {ℓ : ℝ≥0∞} {L : Ω → ℝ≥0∞} (hLB : ∀ x ∈ B, ℓ ≤ L x) (hL : ∀ x ∉ B, L x ≤ ℓ)
    (hfin : μ (A ∩ B) ≠ ∞) (h : μ A ≤ μ B) : ∫⁻ x in A, L x ∂μ ≤ ∫⁻ x in B, L x ∂μ := by
  have h1 := measure_le_measure_of_le_mul (ν := μ.withDensity L) (ℓ := ℓ) hA.nullMeasurableSet
    hB.nullMeasurableSet hB.nullMeasurableSet hA.nullMeasurableSet ?_ ?_ hfin h
  · rwa [withDensity_apply _ hA, withDensity_apply _ hB] at h1
  · rw [withDensity_apply _ (hA.diff hB), ← setLIntegral_const]
    exact setLIntegral_mono' (hA.diff hB) fun x hx ↦ hL x hx.2
  · rw [withDensity_apply _ (hB.diff hA), ← setLIntegral_const]
    exact setLIntegral_mono' (hB.diff hA) fun x hx ↦ hLB x hx.1

end MeasureTheory
