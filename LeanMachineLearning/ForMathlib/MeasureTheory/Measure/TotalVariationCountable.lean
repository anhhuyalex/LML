/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, LML Contributors
-/
module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic

/-!
# Total variation distance on countable and finite spaces

For two finite measures on a countable space with measurable singletons, total variation
distance is the sum of the absolute differences of their singleton masses. In particular, on a
finite type, convergence of every singleton mass implies convergence in total variation.

Adapted from `TauCeti/MeasureTheory/Measure/TotalVariation/Countable.lean` and
`TauCeti/MeasureTheory/Measure/TotalVariation/Basic.lean`.

## Main statements

* `MeasureTheory.hasSum_measureReal_singleton`
* `MeasureTheory.etvDist_eq_tsum_enorm_singleton`
* `MeasureTheory.summable_abs_measureReal_singleton_sub`
* `MeasureTheory.tvDist_eq_tsum_abs_singleton`
* `MeasureTheory.tvDist_sq_le_card_mul_sum_sq`
* `MeasureTheory.tvDist_sq_le_measureReal_univ_mul_sum_sq_div`
* `MeasureTheory.tendsto_tvDist_of_tendsto_measureReal_singleton`
* `MeasureTheory.tvDist_eq_two_mul_abs_measureReal_true`
-/

@[expose] public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

section Countable

variable {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
  {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- The singleton masses of a finite measure on a countable space sum to its total mass. -/
theorem hasSum_measureReal_singleton (μ : Measure α) [IsFiniteMeasure μ] :
    HasSum (fun x => μ.real {x}) (μ.real Set.univ) := by
  have h : ∑' x, μ {x} = μ Set.univ := by
    simpa using μ.tsum_indicator_apply_singleton Set.univ MeasurableSet.univ
  have h2 := ENNReal.hasSum_toReal (f := fun x => μ {x}) (h ▸ measure_ne_top μ _)
  rwa [← ENNReal.tsum_toReal_eq fun x => measure_ne_top μ {x}, h] at h2

/-- On a countable space, extended total variation distance is the sum of the extended norms
of the differences of singleton masses. -/
theorem etvDist_eq_tsum_enorm_singleton :
    etvDist μ ν = ∑' x, ‖μ.real {x} - ν.real {x}‖ₑ := by
  rw [etvDist_eq_etvDist_toSignedMeasure, VectorMeasure.etvDist]
  rw [← (μ.toSignedMeasure - ν.toSignedMeasure).variation.tsum_indicator_apply_singleton
    Set.univ MeasurableSet.univ]
  simp [VectorMeasure.variation_apply_singleton, Measure.toSignedMeasure_apply]

/-- The absolute differences of singleton masses of two finite measures form a summable family
on a countable space. -/
theorem summable_abs_measureReal_singleton_sub :
    Summable (fun x => |μ.real {x} - ν.real {x}|) := by
  have h := ENNReal.summable_toReal (etvDist_eq_tsum_enorm_singleton (μ := μ) (ν := ν) ▸
    etvDist_ne_top μ ν)
  simpa using h

/-- On a countable space, total variation distance is the ℓ¹ distance of the singleton masses.
In particular, no factor of one half occurs with Mathlib's normalization. -/
theorem tvDist_eq_tsum_abs_singleton :
    tvDist μ ν = ∑' x, |μ.real {x} - ν.real {x}| := by
  rw [tvDist, etvDist_eq_tsum_enorm_singleton, ENNReal.tsum_toReal_eq (by simp)]
  simp

end Countable

section Fintype

variable {α : Type*} [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α]

/-- On a finite type, the squared total variation distance is at most the cardinality times the
sum of the squared differences of singleton masses, by Cauchy–Schwarz applied to
`tvDist_eq_tsum_abs_singleton`. -/
theorem tvDist_sq_le_card_mul_sum_sq (μ ν : Measure α) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    tvDist μ ν ^ 2 ≤ Fintype.card α * ∑ x, (μ.real {x} - ν.real {x}) ^ 2 := by
  rw [tvDist_eq_tsum_abs_singleton, tsum_fintype]
  simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun x => |μ.real {x} - ν.real {x}|)

/-- On a finite type, if `ν` charges every point, the squared total variation distance is at most
the total mass of `ν` times the chi-squared sum `∑ x, (μ {x} - ν {x}) ^ 2 / ν {x}`. -/
theorem tvDist_sq_le_measureReal_univ_mul_sum_sq_div (μ ν : Measure α) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hν : ∀ x, ν {x} ≠ 0) :
    tvDist μ ν ^ 2 ≤ ν.real Set.univ * ∑ x, (μ.real {x} - ν.real {x}) ^ 2 / ν.real {x} := by
  rw [tvDist_eq_tsum_abs_singleton, tsum_fintype, ← Finset.coe_univ,
    ← sum_measureReal_singleton]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => measureReal_nonneg)
    (fun _ _ => div_nonneg (sq_nonneg _) measureReal_nonneg) fun x _ => ?_
  rw [sq_abs, mul_div_cancel₀ _ ((measureReal_ne_zero_iff).2 (hν x))]

end Fintype

section Finite

variable {α : Type*} [MeasurableSpace α] [Finite α] [MeasurableSingletonClass α]

/-- On a finite space, a family of finite measures converges in total variation to a finite
measure `ν` as soon as the mass of each point converges to its mass under `ν`. -/
theorem tendsto_tvDist_of_tendsto_measureReal_singleton {ι : Type*}
    {l : Filter ι} {μ : ι → Measure α} {ν : Measure α}
    [∀ i, IsFiniteMeasure (μ i)] [IsFiniteMeasure ν]
    (h : ∀ x, Tendsto (fun i => (μ i).real {x}) l (𝓝 (ν.real {x}))) :
    Tendsto (fun i => tvDist (μ i) ν) l (𝓝 0) := by
  have : Fintype α := Fintype.ofFinite α
  simp_rw [tvDist_eq_tsum_abs_singleton, tsum_fintype]
  simpa using tendsto_finsetSum Finset.univ fun x _ => ((h x).sub_const (ν.real {x})).abs

end Finite

section Bool

/-- On `Bool`, the mass of a finite measure at `false` is its total mass minus its mass at
`true`. -/
theorem measureReal_singleton_false {μ : Measure Bool} [IsFiniteMeasure μ] :
    μ.real {false} = μ.real Set.univ - μ.real {true} := by
  rw [← measureReal_compl (measurableSet_singleton true), Bool.compl_singleton, Bool.not_true]

/-- On `Bool`, the total variation distance between two finite measures of the same total mass
(e.g. two probability measures) is twice the absolute difference of their masses at `true`. -/
theorem tvDist_eq_two_mul_abs_measureReal_true {μ ν : Measure Bool} [IsFiniteMeasure μ]
    (h : μ Set.univ = ν Set.univ) :
    tvDist μ ν = 2 * |μ.real {true} - ν.real {true}| := by
  have : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ Set.univ⟩
  have huniv : μ.real Set.univ = ν.real Set.univ := by simp only [measureReal_def, h]
  rw [tvDist_eq_tsum_abs_singleton, tsum_fintype, Fintype.sum_bool,
    measureReal_singleton_false (μ := μ), measureReal_singleton_false (μ := ν), huniv,
    show ν.real Set.univ - μ.real {true} - (ν.real Set.univ - ν.real {true}) =
      -(μ.real {true} - ν.real {true}) by ring,
    abs_neg, two_mul]

end Bool

end MeasureTheory
