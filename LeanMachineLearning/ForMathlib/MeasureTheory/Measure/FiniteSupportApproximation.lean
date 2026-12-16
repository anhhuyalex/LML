/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.SimpleFuncDense
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.UniformOn

/-!
# Approximation of probability measures by measures with finite support

## Main statements

* `MeasureTheory.ProbabilityMeasure.exists_tendsto_mixture`: a mixture whose second weight tends to
  zero has the same weak limit as its first component.
* `MeasureTheory.Measure.eq_sum_smul_dirac_of_ae_mem_range`: a measure that is carried by a
  countable family of points is a sum of point masses.
* `MeasureTheory.ProbabilityMeasure.exists_tendsto_finite_support`: in a separable space every
  probability measure is a weak limit of measures with finite support. The supports are the initial
  pieces of a given dense sequence, and every point of the support has positive mass.
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal ENNReal

namespace MeasureTheory

/-- **Mixtures with a vanishing weight do not change a weak limit.**  If `μ i` converges to `μ'`,
then so do the mixtures `(1 - ε i) μ i + ε i ν i` for `ε i → 0`. The theorem states this for a
family `ρ` of probability measures with these values. -/
theorem ProbabilityMeasure.exists_tendsto_mixture {E ι : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {l : Filter ι} {μ ν : ι → ProbabilityMeasure E}
    {μ' : ProbabilityMeasure E} (h : Tendsto μ l (𝓝 μ')) {ε : ι → ℝ≥0} (hε : ∀ i, ε i ≤ 1)
    (hl : Tendsto ε l (𝓝 0)) :
    ∃ ρ : ι → ProbabilityMeasure E, Tendsto ρ l (𝓝 μ') ∧
      ∀ i, (ρ i : Measure E) = (1 - ε i) • (μ i : Measure E) + ε i • (ν i : Measure E) := by
  have hρ : ∀ i, IsProbabilityMeasure ((1 - ε i) • (μ i : Measure E) + ε i • (ν i : Measure E)) :=
    fun i => ⟨by simp [tsub_add_cancel_of_le (show (ε i : ℝ≥0∞) ≤ 1 from mod_cast hε i)]⟩
  let ρ : ι → ProbabilityMeasure E := fun i => ⟨_, hρ i⟩
  refine ⟨ρ, ?_, fun i => rfl⟩
  rw [ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds] at h ⊢
  have h1 : Tendsto (fun i => (1 - ε i) • (μ i).toFiniteMeasure) l (𝓝 μ'.toFiniteMeasure) := by
    simpa using (hl.const_sub 1).smul h
  have h2 : Tendsto (fun i => ε i • (ν i).toFiniteMeasure) l (𝓝 0) :=
    FiniteMeasure.tendsto_zero_of_tendsto_zero_mass
      (hl.congr fun i => by simp [FiniteMeasure.mass])
  have h3 := h1.add h2
  rw [add_zero] at h3
  exact h3.congr fun i => FiniteMeasure.toMeasure_injective rfl

/-- A measure that is carried by the range of an injective countable family is a sum of point
masses. -/
theorem Measure.eq_sum_smul_dirac_of_ae_mem_range {E ι : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [Countable ι] {μ : Measure E} {e : ι → E} (he : e.Injective)
    (h : ∀ᵐ x ∂μ, x ∈ range e) : μ = Measure.sum fun i => μ {e i} • Measure.dirac (e i) := by
  conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem h, ← iUnion_singleton_eq_range,
    Measure.restrict_iUnion (fun i j hij => disjoint_singleton.2 (he.ne hij))
      fun _ => measurableSet_singleton _]
  simp only [Measure.restrict_singleton]

/-- **Measures with finite support are dense.**  Let `e` be a sequence whose closure carries `μ`,
for example a dense sequence. Then `μ` is a weak limit of probability measures `ρ n` that are
carried by `{e 0, …, e n}` and give each of these points a positive mass. The proof takes the law of
the point of `{e 0, …, e n}` that is nearest to a sample from `μ`, and mixes it with the uniform law
on these points. -/
theorem ProbabilityMeasure.exists_tendsto_finite_support {E : Type*} [PseudoEMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSingletonClass E]
    (μ : ProbabilityMeasure E) {e : ℕ → E} (he : ∀ᵐ x ∂(μ : Measure E), x ∈ closure (range e)) :
    ∃ ρ : ℕ → ProbabilityMeasure E, Tendsto ρ atTop (𝓝 μ) ∧
      ∀ n, (∀ᵐ x ∂(ρ n : Measure E), x ∈ e '' Iic n) ∧ ∀ k ≤ n, (ρ n : Measure E) {e k} ≠ 0 := by
  have hm : ∀ n, Measurable (SimpleFunc.nearestPt e n) := fun n => SimpleFunc.measurable _
  have hlaw := (tendstoInDistribution_of_ae_tendsto (μ' := (μ : Measure E))
    (X := fun n => SimpleFunc.nearestPt e n) (Z := id) (l := atTop) (fun n => (hm n).aemeasurable)
    aemeasurable_id (he.mono fun x hx => SimpleFunc.tendsto_nearestPt hx)).tendsto
  have hμ : (⟨(μ : Measure E).map id, inferInstance⟩ : ProbabilityMeasure E) = μ :=
    Subtype.ext Measure.map_id
  rw [hμ] at hlaw
  have hfin : ∀ n, (e '' Iic n).Finite := fun n => (finite_Iic n).image e
  let ν : ℕ → ProbabilityMeasure E := fun n => ⟨ProbabilityTheory.uniformOn (e '' Iic n),
    ProbabilityTheory.isProbabilityMeasure_uniformOn (hfin n) ((nonempty_Iic).image e)⟩
  obtain ⟨ρ, hρ, h⟩ := ProbabilityMeasure.exists_tendsto_mixture hlaw (ν := ν)
    (ε := fun n => 1 / ((n : ℝ≥0) + 1)) (fun n => by
      rw [div_le_one (by positivity)]; simp) tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨ρ, hρ, fun n => ⟨?_, fun k hk h0 => ?_⟩⟩
  · rw [h, ae_add_measure_iff]
    refine ⟨Measure.ae_smul_measure ?_ _, Measure.ae_smul_measure ?_ _⟩
    · refine (ae_map_iff (hm n).aemeasurable (hfin n).measurableSet).2 (.of_forall fun x => ?_)
      exact ⟨_, SimpleFunc.nearestPtInd_le e n x, rfl⟩
    · exact (ProbabilityTheory.uniformOn_eq_zero_iff (hfin n)).2 (inter_compl_self _)
  · rw [h, add_apply, add_eq_zero] at h0
    have h1 : ProbabilityTheory.uniformOn (e '' Iic n) {e k} = 0 := by
      simpa [ν, smul_apply, (Nat.cast_add_one_pos n).ne'] using h0.2
    rw [ProbabilityTheory.uniformOn_eq_zero_iff (hfin n)] at h1
    exact (h1 ▸ ⟨mem_image_of_mem e hk, rfl⟩ : e k ∈ (∅ : Set E))
end MeasureTheory
