/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Sets in a product whose sections depend on a countable label

For a measurable set `A` in a product, `(μ.prod ν) A` is the mean of the measures of the sections.
Without measurability the inequality `(μ.prod ν) A ≤ ∫⁻ x, ν {y | (x, y) ∈ A} ∂μ` can fail. It holds
if the section over `x` depends only on a measurable label `g x` with countably many values. Then
`A` is covered by countably many rectangles.

## Main results

* `MeasureTheory.prod_setOf_mem_le_lintegral_of_countable`: the inequality.
* `MeasureTheory.tendsto_measureReal_prod_of_ae_tendsto_of_countable`: if the measures of the
  sections tend to `0` for almost every `x`, then so do the measures of the sets.
-/

public section

open Filter Set Topology

namespace MeasureTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

/-- **The measure of a set in a product is at most the mean of the measures of its sections,** if
the sections depend on a measurable label with countably many values. The sections need not be
measurable. -/
theorem prod_setOf_mem_le_lintegral_of_countable [SFinite ν] {F : Type*} [Countable F]
    [MeasurableSpace F] [MeasurableSingletonClass F] {g : X → F} (hg : Measurable g)
    (B : F → Set Y) : μ.prod ν {p | p.2 ∈ B (g p.1)} ≤ ∫⁻ x, ν (B (g x)) ∂μ := by
  have h : {p : X × Y | p.2 ∈ B (g p.1)} ⊆ ⋃ z, (g ⁻¹' {z}) ×ˢ B z :=
    fun p hp => mem_iUnion.2 ⟨g p.1, rfl, hp⟩
  calc μ.prod ν {p | p.2 ∈ B (g p.1)}
      ≤ ∑' z, μ.prod ν ((g ⁻¹' {z}) ×ˢ B z) := (measure_mono h).trans (measure_iUnion_le _)
    _ = ∑' z, ν (B z) * μ.map g {z} := by
        simp only [Measure.prod_prod, Measure.map_apply hg (measurableSet_singleton _), mul_comm]
    _ = ∫⁻ z, ν (B z) ∂(μ.map g) := (lintegral_countable' _).symm
    _ = ∫⁻ x, ν (B (g x)) ∂μ := lintegral_map (measurable_of_countable _) hg

/-- **Sets in a product whose sections become small.** Let the section of the set `A i` over `x`
be `B i (g i x)`, for a measurable label `g i x` with countably many values. If the measures of
these sections tend to `0` for almost every `x`, then the measure of `A i` tends to `0`. -/
theorem tendsto_measureReal_prod_of_ae_tendsto_of_countable [IsFiniteMeasure μ]
    [IsProbabilityMeasure ν] {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {F : ι → Type*}
    [∀ i, Countable (F i)] [∀ i, MeasurableSpace (F i)] [∀ i, MeasurableSingletonClass (F i)]
    {g : ∀ i, X → F i} (hg : ∀ i, Measurable (g i)) (B : ∀ i, F i → Set Y)
    (h : ∀ᵐ x ∂μ, Tendsto (fun i => ν.real (B i (g i x))) l (𝓝 0)) :
    Tendsto (fun i => (μ.prod ν).real {p | p.2 ∈ B i (g i p.1)}) l (𝓝 0) := by
  have hm (i : ι) : AEStronglyMeasurable (fun x => ν.real (B i (g i x))) μ :=
    ((measurable_of_countable fun z => ν.real (B i z)).comp (hg i)).aestronglyMeasurable
  have h1 := tendsto_integral_filter_of_dominated_convergence (fun _ => 1) (.of_forall hm)
    (.of_forall fun i => ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    (integrable_const 1) h
  rw [integral_zero] at h1
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun i => ?_) h1
  have hi : Integrable (fun x => ν.real (B i (g i x))) μ := .of_bound (hm i) 1
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  refine ENNReal.toReal_le_of_le_ofReal (integral_nonneg fun _ => measureReal_nonneg) ?_
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => measureReal_nonneg)]
  exact (prod_setOf_mem_le_lintegral_of_countable (hg i) (B i)).trans_eq
    (lintegral_congr fun _ => (ofReal_measureReal).symm)

end MeasureTheory
