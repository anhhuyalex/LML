/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# Lower bound of a convolution on a set containing a sumset

* `MeasureTheory.Measure.measure_mul_measure_le_conv`: if `a + b ∈ C` for all `a ∈ A`, `b ∈ B`,
  then `μ A * ν B ≤ (μ ∗ ν) C`. No measurability of the sets is needed.
* `MeasureTheory.Measure.measureReal_mul_measureReal_le_conv`: its real-valued form.
* `MeasureTheory.Measure.measureReal_conv_compl_le`: for probability measures, the complement of
  `C` has `(μ ∗ ν)`-mass at most `μ Aᶜ + ν Bᶜ`.
* `MeasureTheory.Measure.measureReal_conv_dist_map_ge_le`: the distance tail after a contraction,
  `(μ ∗ ν) {r + s ≤ dist (T z) c} ≤ μ {r ≤ dist (T x) c} + ν {s ≤ ‖y‖}`.
* `MeasureTheory.Measure.measureReal_conv_dist_ge_le`: the same for balls in a seminormed group,
  `(μ ∗ ν) {r + s ≤ dist z c} ≤ μ {r ≤ dist z c} + ν {s ≤ ‖y‖}`.
-/

@[expose] public section

open MeasureTheory Measure

namespace MeasureTheory.Measure

/-- **Mass of a sumset under a convolution.** If `A + B ⊆ C` then `μ A * ν B ≤ (μ ∗ ν) C`, for
measures on a measurable additive monoid with measurable addition (`ν` s-finite). -/
theorem measure_mul_measure_le_conv {M : Type*} [AddMonoid M] [MeasurableSpace M]
    [MeasurableAdd₂ M] (μ ν : Measure M) [SFinite ν] {A B C : Set M}
    (h : ∀ a ∈ A, ∀ b ∈ B, a + b ∈ C) : μ A * ν B ≤ (μ ∗ ν) C := by
  rw [← Measure.prod_prod]
  refine le_trans (measure_mono (t := (fun x : M × M => x.1 + x.2) ⁻¹' C) ?_)
    (Measure.le_map_apply (by fun_prop) C)
  exact fun p hp => h _ hp.1 _ hp.2

/-- **Mass of a sumset, real-valued.** For finite measures, if `A + B ⊆ C` then
`μ.real A * ν.real B ≤ (μ ∗ ν).real C`. -/
theorem measureReal_mul_measureReal_le_conv {M : Type*} [AddMonoid M] [MeasurableSpace M]
    [MeasurableAdd₂ M] (μ ν : Measure M) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {A B C : Set M} (h : ∀ a ∈ A, ∀ b ∈ B, a + b ∈ C) :
    μ.real A * ν.real B ≤ (μ ∗ ν).real C := by
  have := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mul_measure_le_conv μ ν h)
  simpa [Measure.real, ENNReal.toReal_mul] using this

/-- **Real-valued mass of a sumset.** For finite measures, if `A + B ⊆ C` and `c ≤ ν.real B` with
`c > 0`, then `μ.real A ≤ c⁻¹ (μ ∗ ν).real C`. -/
theorem measureReal_le_inv_mul_measureReal_conv {M : Type*} [AddMonoid M] [MeasurableSpace M]
    [MeasurableAdd₂ M] (μ ν : Measure M) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {A B C : Set M} (h : ∀ a ∈ A, ∀ b ∈ B, a + b ∈ C) {c : ℝ} (hc : 0 < c)
    (hB : c ≤ ν.real B) : μ.real A ≤ c⁻¹ * (μ ∗ ν).real C := by
  rw [← div_eq_inv_mul, le_div_iff₀ hc]
  exact (mul_le_mul_of_nonneg_left hB measureReal_nonneg).trans
    (measureReal_mul_measureReal_le_conv μ ν h)

/-- **Tail of a convolution.** For probability measures, if `A + B ⊆ C` with `A, B, C` measurable,
then `(μ ∗ ν) Cᶜ ≤ μ Aᶜ + ν Bᶜ`. For balls this says that `μ ∗ ν` is concentrated on the sum of
the balls on which `μ` and `ν` concentrate. -/
theorem measureReal_conv_compl_le {M : Type*} [AddMonoid M] [MeasurableSpace M]
    [MeasurableAdd₂ M] (μ ν : Measure M) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A B C : Set M} (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (h : ∀ a ∈ A, ∀ b ∈ B, a + b ∈ C) : (μ ∗ ν).real Cᶜ ≤ μ.real Aᶜ + ν.real Bᶜ := by
  have h1 := measureReal_mul_measureReal_le_conv μ ν h
  rw [probReal_compl_eq_one_sub hA, probReal_compl_eq_one_sub hB, probReal_compl_eq_one_sub hC]
  have hA0 : μ.real A ≤ 1 := measureReal_le_one
  have hB0 : ν.real B ≤ 1 := measureReal_le_one
  nlinarith [measureReal_nonneg (μ := μ) (s := A), measureReal_nonneg (μ := ν) (s := B)]

/-- **Distance tail of a convolution after a contraction.** Let `T` be a measurable additive map
between seminormed abelian groups with `‖T y‖ ≤ ‖y‖`. Then
`(μ ∗ ν) {r + s ≤ dist (T z) c} ≤ μ {r ≤ dist (T x) c} + ν {s ≤ ‖y‖}`. -/
theorem measureReal_conv_dist_map_ge_le {E F : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableAdd₂ E] [SeminormedAddCommGroup F]
    [MeasurableSpace F] [OpensMeasurableSpace F] (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (T : E →+ F) (hTm : Measurable T) (hT : ∀ y, ‖T y‖ ≤ ‖y‖) (c : F)
    (r s : ℝ) :
    (μ ∗ ν).real {z | r + s ≤ dist (T z) c} ≤
      μ.real {x | r ≤ dist (T x) c} + ν.real {y | s ≤ ‖y‖} := by
  have h := measureReal_conv_compl_le μ ν (A := T ⁻¹' Metric.ball c r) (B := Metric.ball 0 s)
    (C := T ⁻¹' Metric.ball c (r + s)) (hTm Metric.isOpen_ball.measurableSet)
    Metric.isOpen_ball.measurableSet (hTm Metric.isOpen_ball.measurableSet) fun a ha b hb => by
      rw [Set.mem_preimage, Metric.mem_ball] at ha ⊢
      rw [Metric.mem_ball, dist_zero_right] at hb
      rw [map_add]
      calc dist (T a + T b) c ≤ dist (T a + T b) (T a) + dist (T a) c := dist_triangle _ _ _
        _ < r + s := by
          rw [dist_self_add_left, add_comm r]
          exact add_lt_add ((hT b).trans_lt hb) ha
  have e : ∀ t, (T ⁻¹' Metric.ball c t)ᶜ = {z | t ≤ dist (T z) c} := fun t => by
    ext; simp [not_lt]
  have e' : (Metric.ball (0 : E) s)ᶜ = {y | s ≤ ‖y‖} := by
    ext; simp [not_lt]
  rwa [e, e, e'] at h

/-- **Distance tail of a convolution.** In a seminormed abelian group, if `μ` puts little mass at
distance `≥ r` from `c` and `ν` little mass at norm `≥ s`, then `μ ∗ ν` puts little mass at
distance `≥ r + s` from `c`: `(μ ∗ ν) {r + s ≤ dist z c} ≤ μ {r ≤ dist z c} + ν {s ≤ ‖y‖}`. -/
theorem measureReal_conv_dist_ge_le {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableAdd₂ E] (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (c : E) (r s : ℝ) :
    (μ ∗ ν).real {z | r + s ≤ dist z c} ≤ μ.real {z | r ≤ dist z c} + ν.real {y | s ≤ ‖y‖} :=
  measureReal_conv_dist_map_ge_le μ ν (AddMonoidHom.id E) measurable_id (fun _ => le_rfl) c r s

end MeasureTheory.Measure
