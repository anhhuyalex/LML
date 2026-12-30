/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Function.TendstoInDistributionConst
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Vague convergence to a probability measure is weak convergence

Let `X` be a second countable locally compact Hausdorff space. If probability measures converge to a
**probability** measure when tested against compactly supported continuous functions, then they
converge against all bounded continuous functions: no mass can escape, as the limit already carries
all of it.

* `ProbabilityMeasure.tendsto_of_forall_integral_tendsto_of_hasCompactSupport`: the statement as
  convergence in `ProbabilityMeasure X`, along any filter.
* `ProbabilityMeasure.isInducing_integral_compactlySupported`: the integrals of compactly supported
  functions induce the topology of `ProbabilityMeasure X`.
* `tendsto_integral_norm_integral_sub_of_forall_hasCompactSupport`: the statement for random
  probability measures, with convergence in mean. Real test functions are enough, also for the
  integrals of functions with values in a normed space.
-/

@[expose] public section

open ProbabilityTheory Filter Topology
open scoped CompactlySupported

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- A probability measure gives a compactly supported continuous cutoff a mass as close to `1` as
wanted. -/
theorem exists_continuous_hasCompactSupport_lt_integral (ρ : Measure X) [IsProbabilityMeasure ρ]
    {a : ℝ} (ha : a < 1) :
    ∃ χ : C(X, ℝ), HasCompactSupport χ ∧ (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) ∧ a < ∫ x, χ x ∂ρ := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, a < ρ.real (compactCovering X n) := by
    have h1 := tendsto_measure_iUnion_atTop (μ := ρ) (s := compactCovering X)
      fun a b hab => compactCovering_subset X hab
    rw [iUnion_compactCovering, measure_univ] at h1
    have h2 := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h1
    rw [ENNReal.toReal_one] at h2
    exact (h2.eventually (eventually_gt_nhds ha)).exists
  obtain ⟨χ, hχ1, -, hχc, hχ01⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_compactCovering X n) isClosed_empty (Set.disjoint_empty _)
  have hKm : MeasurableSet (compactCovering X n) :=
    (isCompact_compactCovering X n).isClosed.measurableSet
  refine ⟨χ, hχc, hχ01, hn.trans_le ?_⟩
  rw [← integral_indicator_one hKm]
  refine integral_mono ((integrable_const 1).indicator hKm)
    (χ.continuous.integrable_of_hasCompactSupport hχc) fun x => ?_
  exact Set.indicator_le' (fun x hx => (hχ1 hx).ge) (fun x _ => (hχ01 x).1) x

omit [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] in
/-- **Comparison through a cutoff.** For `0 ≤ χ ≤ 1` and `‖f‖ ≤ C`, the integrals of `f` against
two probability measures differ by at most the difference for `χ • f`, plus `C` times that for `χ`,
plus twice `C` times the mass which `χ` misses under the second measure. -/
theorem norm_integral_sub_integral_le_of_cutoff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {χ : X → ℝ} (hχ : StronglyMeasurable χ) (hχ01 : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1)
    {f : X → E} (hf : StronglyMeasurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (μ ρ : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] :
    ‖∫ x, f x ∂μ - ∫ x, f x ∂ρ‖ ≤ ‖∫ x, χ x • f x ∂μ - ∫ x, χ x • f x ∂ρ‖ +
      C * ‖∫ x, χ x ∂μ - ∫ x, χ x ∂ρ‖ + 2 * C * (1 - ∫ x, χ x ∂ρ) := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure ρ
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (Classical.arbitrary X))
  have hχn : ∀ x, ‖χ x‖ ≤ 1 := fun x => (Real.norm_of_nonneg (hχ01 x).1).trans_le (hχ01 x).2
  have htail : ∀ (m : Measure X) [IsProbabilityMeasure m],
      ‖∫ x, f x ∂m - ∫ x, χ x • f x ∂m‖ ≤ C * (1 - ∫ x, χ x ∂m) := fun m _ => by
    have hχi : Integrable χ m := .of_bound hχ.aestronglyMeasurable 1 (ae_of_all _ hχn)
    have hfi : Integrable f m := .of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
    have hgi : Integrable (fun x => χ x • f x) m :=
      hfi.bdd_smul 1 hχ.aestronglyMeasurable (ae_of_all _ hχn)
    rw [← integral_sub hfi hgi]
    refine (norm_integral_le_of_norm_le (((integrable_const 1).sub hχi).const_mul C)
      (ae_of_all _ fun x => ?_)).trans_eq ?_
    · rw [show f x - χ x • f x = (1 - χ x) • f x by rw [sub_smul, one_smul], norm_smul,
        Real.norm_of_nonneg (sub_nonneg.2 (hχ01 x).2), mul_comm]
      exact mul_le_mul_of_nonneg_right (hC x) (sub_nonneg.2 (hχ01 x).2)
    · simp only [Pi.sub_apply]
      rw [integral_const_mul, integral_sub (integrable_const 1) hχi]
      simp only [integral_const, probReal_univ, one_smul]
  have h1 := dist_triangle4 (∫ x, f x ∂μ) (∫ x, χ x • f x ∂μ) (∫ x, χ x • f x ∂ρ) (∫ x, f x ∂ρ)
  rw [dist_comm (∫ x, χ x • f x ∂ρ)] at h1
  simp only [dist_eq_norm] at h1
  have h2 : ∫ x, χ x ∂ρ - ∫ x, χ x ∂μ ≤ ‖∫ x, χ x ∂μ - ∫ x, χ x ∂ρ‖ := by
    rw [norm_sub_rev]
    exact le_abs_self _
  have h3 := mul_le_mul_of_nonneg_left h2 hC0
  linarith [htail μ, htail ρ]

/-- **Vague convergence of probability measures to a probability measure is weak convergence.** -/
theorem ProbabilityMeasure.tendsto_of_forall_integral_tendsto_of_hasCompactSupport {ι : Type*}
    {l : Filter ι} {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (h : ∀ g : X → ℝ, Continuous g → HasCompactSupport g →
      Tendsto (fun i => ∫ x, g x ∂(μs i : Measure X)) l (𝓝 (∫ x, g x ∂(μ : Measure X)))) :
    Tendsto μs l (𝓝 μ) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  -- a cutoff carrying almost all the mass of the limit
  obtain ⟨χ, hχc, hχ01, hχ1⟩ := exists_continuous_hasCompactSupport_lt_integral (μ : Measure X)
    (sub_lt_self (1 : ℝ) (by positivity : 0 < δ / (2 * ‖f‖ + 1)))
  have hr : 2 * ‖f‖ * (1 - ∫ x, χ x ∂(μ : Measure X)) < δ := by
    have h1 : 1 - ∫ x, χ x ∂(μ : Measure X) < δ / (2 * ‖f‖ + 1) := by linarith
    calc 2 * ‖f‖ * (1 - ∫ x, χ x ∂(μ : Measure X)) ≤ 2 * ‖f‖ * (δ / (2 * ‖f‖ + 1)) := by gcongr
      _ < (2 * ‖f‖ + 1) * (δ / (2 * ‖f‖ + 1)) := by gcongr; linarith
      _ = δ := mul_div_cancel₀ _ (by positivity)
  have hf := tendsto_iff_norm_sub_tendsto_zero.1
    (h _ (χ.continuous.smul f.continuous) hχc.smul_right)
  have hlim := (hf.add ((tendsto_iff_norm_sub_tendsto_zero.1
    (h χ χ.continuous hχc)).const_mul ‖f‖)).add_const (2 * ‖f‖ * (1 - ∫ x, χ x ∂(μ : Measure X)))
  rw [mul_zero, add_zero, zero_add] at hlim
  filter_upwards [hlim.eventually_lt_const hr] with i hi
  rw [dist_eq_norm]
  exact (norm_integral_sub_integral_le_of_cutoff χ.continuous.stronglyMeasurable hχ01
    f.continuous.stronglyMeasurable f.norm_coe_le_norm _ _).trans_lt hi

/-- **Compactly supported functions induce the weak topology of probability measures.** -/
theorem ProbabilityMeasure.isInducing_integral_compactlySupported :
    IsInducing fun (μ : ProbabilityMeasure X) (g : C_c(X, ℝ)) => ∫ x, g x ∂(μ : Measure X) := by
  refine isInducing_iff_nhds.2 fun μ => le_antisymm (tendsto_iff_comap.1 ?_) ?_
  · refine tendsto_pi_nhds.2 fun g => ?_
    obtain ⟨C, hC⟩ := g.hasCompactSupport.exists_bound_of_continuous g.continuous
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 tendsto_id
      (.ofNormedAddCommGroup g g.continuous C hC)
  · have h : Tendsto (fun (ν : ProbabilityMeasure X) (g : C_c(X, ℝ)) => ∫ x, g x ∂(ν : Measure X))
        (comap _ (𝓝 _)) (𝓝 fun g => ∫ x, g x ∂(μ : Measure X)) := tendsto_comap
    exact tendsto_id'.1 <| tendsto_of_forall_integral_tendsto_of_hasCompactSupport
      fun g hg hgs => tendsto_pi_nhds.1 h ⟨⟨g, hg⟩, hgs⟩

/-- **No loss of mass for random probability measures.** If `E |∫ g dμᵢ - ∫ g dρ| → 0` for all
compactly supported continuous `g : X → ℝ`, where the limit `ρ` is a probability measure, then
`E ‖∫ f dμᵢ - ∫ f dρ‖ → 0` for every bounded continuous `f` with values in a normed space. -/
theorem tendsto_integral_norm_integral_sub_of_forall_hasCompactSupport {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {μ : (i : ι) → Ω i → Measure X} [∀ i ω, IsProbabilityMeasure (μ i ω)] {ρ : Measure X}
    [IsProbabilityMeasure ρ] (hμ : ∀ i, Measurable (μ i))
    (h : ∀ g : X → ℝ, Continuous g → HasCompactSupport g →
      Tendsto (fun i => ∫ ω, ‖∫ x, g x ∂μ i ω - ∫ x, g x ∂ρ‖ ∂P i) l (𝓝 0))
    {f : X → E} (hf : Continuous f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    Tendsto (fun i => ∫ ω, ‖∫ x, f x ∂μ i ω - ∫ x, f x ∂ρ‖ ∂P i) l (𝓝 0) := by
  let κ (i : ι) : Kernel (Ω i) X := ⟨μ i, hμ i⟩
  let μs (i : ι) (ω : Ω i) : ProbabilityMeasure X := ⟨μ i ω, inferInstance⟩
  have hT := ProbabilityMeasure.isInducing_integral_compactlySupported (X := X)
  have hU := (hT.tendsto_measure_notMem_nhds_iff P μs l ⟨ρ, inferInstance⟩).2 fun g ε hε => by
      obtain ⟨B, hB⟩ := g.hasCompactSupport.exists_bound_of_continuous g.continuous
      have hint (i : ι) : Integrable (fun ω => ∫ x, g x ∂μ i ω - ∫ x, g x ∂ρ) (P i) :=
        (Integrable.of_bound (g.continuous.stronglyMeasurable.integral_kernel
          (κ := κ i)).aestronglyMeasurable B (ae_of_all _ fun ω =>
            (norm_integral_le_of_norm_le_const (μ := μ i ω) (ae_of_all _ hB)).trans_eq
              (by simp))).sub (integrable_const _)
      have := ENNReal.tendsto_ofReal <| tendsto_measureReal_le_abs_of_tendsto_integral_abs
        (.of_forall hint) (h g g.continuous g.hasCompactSupport) hε
      simp only [ENNReal.ofReal_zero] at this
      exact this.congr fun i => ofReal_measureReal
  exact tendsto_integral_norm_integral_sub_of_tendsto_measure_notMem_nhds hμ hU
    (.ofNormedAddCommGroup f hf C hC)

end MeasureTheory
