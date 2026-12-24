/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

/-!
# Tightness of random probability measures

The law of a random probability measure on `X` is a measure `Q` on `ProbabilityMeasure X`. Its
*intensity* is the averaged measure `∫ m dQ(m)` on `X`, that is `Q.bind (↑)`. A family of laws of
random probability measures is tight if and only if the family of the intensities is tight.

## Main statements

* `MeasureTheory.isTightMeasureSet_of_isTightMeasureSet_bind`: tight intensities give tight laws.
* `MeasureTheory.isTightMeasureSet_bind_iff`: the equivalence on a Polish space.

## References

* A.-S. Sznitman, *Topics in propagation of chaos*, Lecture Notes in Mathematics 1464 (1991),
  Chapter I, Proposition 2.2 and (2.5).
-/

@[expose] public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X]

/-- **Tight intensities give tight random measures.** If the averaged measures of a family of random
probability measures are tight, then the laws of the random measures are tight. -/
theorem isTightMeasureSet_of_isTightMeasureSet_bind [T2Space X] [BorelSpace X]
    {S : Set (Measure (ProbabilityMeasure X))}
    (h : IsTightMeasureSet ((fun Q => Q.bind fun m => (m : Measure X)) '' S)) :
    IsTightMeasureSet S := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε hε => ?_
  obtain ⟨u, hu0, hu⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  have hr (k : ℕ) : ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  have hr' (k : ℕ) : ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (by simp)
  choose K hK hKS using fun k : ℕ => isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 h
    (u k * ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) (ENNReal.mul_pos (hu0 k).ne' (hr k))
  let T : Set (ProbabilityMeasure X) :=
    {m | ∀ k, (m : Measure X) (K k)ᶜ < ((k + 1 : ℕ) : ℝ≥0∞)⁻¹}
  have hT : IsTightMeasureSet {((m : ProbabilityMeasure X) : Measure X) | m ∈ T} := by
    refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun δ hδ => ?_
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hδ.ne'
    refine ⟨K n, hK n, ?_⟩
    rintro _ ⟨m, hm, rfl⟩
    exact ((hm n).le.trans (ENNReal.inv_le_inv.2 (by exact_mod_cast n.le_succ))).trans hn.le
  refine ⟨closure T, isCompact_closure_of_isTightMeasureSet hT, fun Q hQ => ?_⟩
  have hsub : (closure T)ᶜ ⊆
      ⋃ k, {m : ProbabilityMeasure X | ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ (m : Measure X) (K k)ᶜ} := by
    refine (compl_subset_compl.2 subset_closure).trans fun m hm => ?_
    simpa [T] using hm
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans (le_trans ?_ hu.le))
  refine tsum_le_tsum fun k => ?_
  have hc : Measurable fun m : ProbabilityMeasure X => (m : Measure X) := measurable_subtypeVal
  have hm := (Measure.measurable_coe (hK k).measurableSet.compl).comp hc
  refine (meas_ge_le_lintegral_div hm.aemeasurable (hr k) (hr' k)).trans ?_
  refine ENNReal.div_le_of_le_mul ?_
  have h1 := hKS k _ (mem_image_of_mem _ hQ)
  rwa [Measure.bind_apply (hK k).measurableSet.compl hc.aemeasurable] at h1

/-- **Tightness of random measures and of their intensities.** On a Polish space, a family of
laws of random probability measures is tight if and only if the averaged measures are tight. -/
theorem isTightMeasureSet_bind_iff [PolishSpace X] [BorelSpace X]
    {S : Set (Measure (ProbabilityMeasure X))} (hS : ∀ Q ∈ S, IsProbabilityMeasure Q) :
    IsTightMeasureSet ((fun Q => Q.bind fun m => (m : Measure X)) '' S) ↔ IsTightMeasureSet S := by
  refine ⟨isTightMeasureSet_of_isTightMeasureSet_bind, fun h => ?_⟩
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε hε => ?_
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨T, hT, hTS⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 h _ hε2
  obtain ⟨K, hK, hKT⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
    (isTightMeasureSet_of_isCompact_closure (by rwa [hT.isClosed.closure_eq])) _ hε2
  refine ⟨K, hK, ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  have := hS Q hQ
  have hc : Measurable fun m : ProbabilityMeasure X => (m : Measure X) := measurable_subtypeVal
  refine (Measure.bind_apply hK.measurableSet.compl hc.aemeasurable).trans_le ?_
  calc ∫⁻ m : ProbabilityMeasure X, (m : Measure X) Kᶜ ∂Q
    _ ≤ ∫⁻ m, (Tᶜ.indicator 1 m + ε / 2) ∂Q := lintegral_mono fun m => by
      by_cases hm : m ∈ T
      · exact (hKT _ ⟨m, hm, rfl⟩).trans le_add_self
      · rw [indicator_of_mem (by exact hm)]
        exact prob_le_one.trans le_self_add
    _ = Q Tᶜ + ε / 2 := by
      rw [lintegral_add_right _ measurable_const,
        lintegral_indicator_one hT.isClosed.measurableSet.compl, lintegral_const, measure_univ,
        mul_one]
    _ ≤ ε := (add_le_add_left (hTS Q hQ) _).trans_eq (ENNReal.add_halves ε)

end MeasureTheory
