/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.PointProcess.ParticleCount

/-!
# The probability that some particle lies in a set

The probability that one of finitely many random points lies in a set `B` is at most the mean
number of points in `B`. This is the first-moment method. No independence is needed.

## Main results

* `ProbabilityTheory.measureReal_exists_mem_le_integral_particleCount`
-/

public section

open MeasureTheory Set TauCeti

namespace ProbabilityTheory

/-- **The first-moment bound.** The probability that one of finitely many random points lies in `B`
is at most the mean number of points in `B`. -/
theorem measureReal_exists_mem_le_integral_particleCount {Ω ι E : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ι → E} (hX : AEMeasurable X P) {B : Set E} (hB : MeasurableSet B) :
    P.real {ω | ∃ i, X ω i ∈ B} ≤ ∫ ω, (particleCount (X ω) B : ℝ) ∂P := by
  have hint : Integrable (fun ω ↦ (particleCount (X ω) B : ℝ)) P := by
    refine .of_bound (C := Fintype.card ι) ?_ (ae_of_all _ fun ω ↦ ?_)
    · exact ((measurable_from_top (f := ((↑) : ℕ → ℝ))).comp
        (measurable_particleCount hB)).comp_aemeasurable hX |>.aestronglyMeasurable
    · rw [Real.norm_natCast]
      exact_mod_cast particleCount_le (X ω) B
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ by positivity) hint 1
  rw [one_mul] at h
  refine (measureReal_mono (ofPred_subset_ofPred.2 fun ω ⟨i, hi⟩ ↦ ?_)).trans h
  refine Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 fun h0 ↦ ?_)
  exact (particleCount_eq_zero_iff _ _).1 h0 i hi

end ProbabilityTheory
