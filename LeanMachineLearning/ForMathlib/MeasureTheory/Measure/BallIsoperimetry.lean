/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic

/-!
# The isoperimetric inequality for balls of any norm

The Brunn–Minkowski inequality holds for every additive Haar measure on a finite-dimensional real
normed space, because such a measure is a multiple of the image of the Lebesgue measure on a
Euclidean space. Since the open `t`-neighbourhood of a set is its sum with a ball of radius `t`,
the inequality shows that among all sets with the same measure the balls have the smallest
neighbourhoods. The norm need not be Euclidean.

## Main results

* `MeasureTheory.Measure.rpow_add_rpow_le_measure_add_rpow`: the Brunn–Minkowski inequality.
* `MeasureTheory.Measure.measure_ball_add_le_measure_thickening`: the isoperimetric inequality for
  neighbourhoods.
* `MeasureTheory.Measure.le_of_tendsto_measure_thickening_sub_div`: the inequality for the surface
  measures, defined as derivatives of the measures of the neighbourhoods.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 4.23 and Theorem 7.5.
-/

public section

open Metric Module Set Filter
open scoped ENNReal Pointwise Topology

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **The Brunn–Minkowski inequality for an additive Haar measure** on a real normed space of
dimension `n ≥ 1`: `μ A ^ (1 / n) + μ B ^ (1 / n) ≤ μ (A + B) ^ (1 / n)` for nonempty sets
`A` and `B`. -/
theorem rpow_add_rpow_le_measure_add_rpow {A B : Set E} (hA : A.Nonempty) (hB : B.Nonempty)
    (hBm : NullMeasurableSet B μ) :
    μ A ^ (finrank ℝ E : ℝ)⁻¹ + μ B ^ (finrank ℝ E : ℝ)⁻¹ ≤ μ (A + B) ^ (finrank ℝ E : ℝ)⁻¹ := by
  let F := EuclideanSpace ℝ (Fin (finrank ℝ E))
  have hF : finrank ℝ F = finrank ℝ E := by simp [F]
  let e : F ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq hF
  let em : F ≃ᵐ E := e.toHomeomorph.toMeasurableEquiv
  have hmap := isAddLeftInvariant_eq_smul ((volume : Measure F).map e) μ
  set c := addHaarScalarFactor ((volume : Measure F).map e) μ
  have hc (s : Set E) : volume (e ⁻¹' s) = c * μ s := by
    have h : (volume : Measure F).map e s = volume (e ⁻¹' s) := em.map_apply s
    rw [← h, hmap, smul_apply, ENNReal.smul_def, smul_eq_mul]
  have hc0 : (c : ℝ≥0∞) ≠ 0 := fun h ↦
    NeZero.ne (volume : Measure F) (measure_univ_eq_zero.1 (by simpa [h] using hc univ))
  have hadd : e ⁻¹' (A + B) = e ⁻¹' A + e ⁻¹' B := by
    simp only [← e.image_symm_eq_preimage, image_add]
  have hBm' : NullMeasurableSet (e ⁻¹' B) volume := by
    refine hBm.preimage ⟨e.continuous.aemeasurable, ?_⟩
    rw [hmap]
    exact smul_absolutelyContinuous
  have h := TauCeti.volume_rpow_add_volume_rpow_le (hF.trans_ne finrank_pos.ne')
    (hA.preimage e.surjective) (hB.preimage e.surjective) hBm'
  have hn : (0 : ℝ) ≤ (finrank ℝ E : ℝ)⁻¹ := by positivity
  rw [← hadd, hF, hc, hc, hc, ENNReal.mul_rpow_of_nonneg _ _ hn, ENNReal.mul_rpow_of_nonneg _ _ hn,
    ENNReal.mul_rpow_of_nonneg _ _ hn, ← mul_add] at h
  refine (ENNReal.mul_le_mul_iff_right ?_ ?_).1 h
  · exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 hc0) ENNReal.coe_ne_top).ne'
  · exact ENNReal.rpow_ne_top_of_nonneg hn ENNReal.coe_ne_top

/-- **The isoperimetric inequality for neighbourhoods.** If a set `A` has at least the measure of a
ball of radius `r > 0`, then its open `t`-neighbourhood has at least the measure of a ball of radius
`r + t`. The balls belong to an arbitrary norm. -/
theorem measure_ball_add_le_measure_thickening {A : Set E} {x : E} {r t : ℝ} (hr : 0 < r)
    (ht : 0 < t) (hA : μ (ball x r) ≤ μ A) : μ (ball x (r + t)) ≤ μ (thickening t A) := by
  have hn : (0 : ℝ) < (finrank ℝ E : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 finrank_pos)
  have hAne : A.Nonempty :=
    nonempty_of_measure_ne_zero ((measure_ball_pos μ x hr).trans_le hA).ne'
  have hball {s : ℝ} (hs : 0 ≤ s) (y : E) :
      μ (ball y s) ^ (finrank ℝ E : ℝ)⁻¹ =
        ENNReal.ofReal s * μ (ball 0 1) ^ (finrank ℝ E : ℝ)⁻¹ := by
    rw [addHaar_ball μ y hs, ENNReal.mul_rpow_of_nonneg _ _ hn.le, ENNReal.ofReal_pow hs]
    rw [ENNReal.pow_rpow_inv_natCast finrank_pos.ne']
  refine (ENNReal.rpow_le_rpow_iff hn).1 ?_
  calc μ (ball x (r + t)) ^ (finrank ℝ E : ℝ)⁻¹
      = μ (ball x r) ^ (finrank ℝ E : ℝ)⁻¹ + μ (ball 0 t) ^ (finrank ℝ E : ℝ)⁻¹ := by
        rw [hball (by positivity), hball hr.le, hball ht.le, ENNReal.ofReal_add hr.le ht.le,
          add_mul]
    _ ≤ μ A ^ (finrank ℝ E : ℝ)⁻¹ + μ (ball 0 t) ^ (finrank ℝ E : ℝ)⁻¹ := by gcongr
    _ ≤ μ (thickening t A) ^ (finrank ℝ E : ℝ)⁻¹ := by
        rw [← add_ball_zero]
        exact rpow_add_rpow_le_measure_add_rpow μ hAne ⟨0, mem_ball_self ht⟩
          measurableSet_ball.nullMeasurableSet

/-- **The isoperimetric inequality for surface measures.** Let `A` have the measure of a ball of
radius `r > 0`. If the derivatives at `t = 0` of the measures of the open `t`-neighbourhoods of `A`
and of the ball exist, then the derivative for `A` is at least the derivative for the ball. -/
theorem le_of_tendsto_measure_thickening_sub_div {A : Set E} {x : E} {r : ℝ} (hr : 0 < r)
    (hA : μ A = μ (ball x r)) {a b : ℝ≥0∞}
    (ha : Tendsto (fun t ↦ (μ (thickening t A) - μ A) / ENNReal.ofReal t) (𝓝[>] 0) (𝓝 a))
    (hb : Tendsto (fun t ↦ (μ (thickening t (ball x r)) - μ (ball x r)) / ENNReal.ofReal t)
      (𝓝[>] 0) (𝓝 b)) : b ≤ a := by
  refine le_of_tendsto_of_tendsto hb ha (eventually_mem_nhdsWithin.mono fun t ht ↦ ?_)
  have h := measure_ball_add_le_measure_thickening μ hr ht hA.ge
  simp only [thickening_ball ht hr, hA, add_comm t r]
  gcongr

end MeasureTheory.Measure
