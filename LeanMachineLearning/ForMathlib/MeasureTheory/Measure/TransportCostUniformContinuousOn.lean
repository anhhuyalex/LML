/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostLipschitzOn
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Uniformly continuous test functions and the transport cost

A Lipschitz function `f` satisfies `|∫ f dμ - ∫ f dν| ≤ K W₁(μ, ν)`. If `f` is only uniformly
continuous and bounded on a set that carries both measures, then for every `ε > 0` there is a
constant `K`, which does not depend on the measures, with
`|∫ f dμ - ∫ f dν| ≤ ε + K Δ(μ, ν)`, where `Δ` is the transport cost for `edist ^ n`. So a
statement "the transport cost tends to 0" gives a limit for every continuous test function on a
compact set, also when the measures are random.

## Main statements

* `UniformContinuousOn.exists_enorm_sub_le_add_mul_edist_pow`: the pointwise bound
  `‖f x - f y‖ ≤ ε + K d(x, y) ^ n` on the set.
* `MeasureTheory.enorm_integral_sub_le_add_mul_transportCost`: the integrated bound for a general
  cost.
* `UniformContinuousOn.exists_enorm_integral_sub_le_add_mul_transportCost`: the bound for a
  uniformly continuous function, with a constant that is uniform in the two measures.
* `UniformContinuousOn.tendsto_integral_sq_norm_integral_sub_of_tendsto_transportCost`: if the
  expected transport cost between two random measures tends to `0`, the mean square of the
  difference of the integrals of `f` tends to `0` (Talagrand, Corollary 7.5.5).
-/

@[expose] public section

open TauCeti

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

/-- A bounded uniformly continuous function on a set `s` satisfies
`‖f x - f y‖ ≤ ε + K d(x, y) ^ n` there, for every `ε > 0` and a suitable constant `K`. -/
theorem UniformContinuousOn.exists_enorm_sub_le_add_mul_edist_pow {α E : Type*}
    [PseudoEMetricSpace α] [SeminormedAddCommGroup E] {f : α → E} {s : Set α}
    (hf : UniformContinuousOn f s) {C : ℝ≥0} (hC : ∀ x ∈ s, ‖f x‖₊ ≤ C) (n : ℕ) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    ∃ K : ℝ≥0, ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ₑ ≤ ε + K * edist x y ^ n := by
  obtain ⟨δ, hδ, hfδ⟩ := EMetric.uniformContinuousOn_iff.1 hf ε hε
  have hδ' : min δ 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hδ0 : min δ 1 ≠ 0 := (lt_min hδ one_pos).ne'
  refine ⟨2 * C / (min δ 1).toNNReal ^ n, fun x hx y hy => ?_⟩
  rw [← eDist_eq_eNorm_sub]
  rcases lt_or_ge (edist x y) δ with h | h
  · exact (hfδ hx hy h).le.trans le_self_add
  refine le_add_left ?_
  have hd : min δ 1 ^ n ≤ edist x y ^ n := by gcongr; exact (min_le_left _ _).trans h
  calc edist (f x) (f y) ≤ ‖f x‖ₑ + ‖f y‖ₑ := by
        rw [eDist_eq_eNorm_sub]; exact eNorm_sub_le
    _ ≤ C + C := by
        gcongr
        · exact ENNReal.coe_le_coe.2 (hC x hx)
        · exact ENNReal.coe_le_coe.2 (hC y hy)
    _ = 2 * C / min δ 1 ^ n * min δ 1 ^ n := by
        rw [ENNReal.div_mul_cancel (pow_ne_zero n hδ0) (ENNReal.pow_ne_top hδ'), two_mul]
    _ ≤ 2 * C / min δ 1 ^ n * edist x y ^ n := by gcongr
    _ = _ := by
        rw [ENNReal.coe_div (pow_ne_zero n (ENNReal.toNNReal_ne_zero.2 ⟨hδ0, hδ'⟩)),
          ENNReal.coe_pow, ENNReal.coe_toNNReal hδ']
        norm_cast

namespace MeasureTheory

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Test functions with an additive error, for a general cost.** If
`‖f x - f y‖ ≤ ε + K c(x, y)` for `x, y` in a set that carries the probability measures `μ` and
`ν`, then `‖∫ f dμ - ∫ f dν‖ ≤ ε + K · transportCost c μ ν`. -/
theorem enorm_integral_sub_le_add_mul_transportCost {μ ν : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {c : α × α → ℝ≥0∞} {f : α → E} {ε : ℝ≥0∞} {K : ℝ≥0} {s : Set α}
    (hμ : ∀ᵐ x ∂μ, x ∈ s) (hν : ∀ᵐ x ∂ν, x ∈ s)
    (hf : ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ₑ ≤ ε + K * c (x, y))
    (hfμ : Integrable f μ) (hfν : Integrable f ν) :
    ‖∫ x, f x ∂μ - ∫ x, f x ∂ν‖ₑ ≤ ε + K * transportCost c μ ν := by
  have h := enorm_integral_sub_le_transportCost_of_lipschitzOn (c := fun z => ε + K * c z)
    one_ne_zero hμ hν (fun x hx y hy => by simpa using hf x hx y hy) hfμ hfν
  rw [ENNReal.coe_one, one_mul] at h
  refine h.trans ?_
  have : Nonempty {π : Measure (α × α) // IsCoupling π μ ν} := ⟨⟨μ.prod ν, isCoupling_prod μ ν⟩⟩
  rw [transportCost_def, transportCost_def, iInf_subtype', iInf_subtype',
    ENNReal.mul_iInf (fun h => absurd h ENNReal.coe_ne_top), ENNReal.add_iInf]
  refine iInf_mono fun π => ?_
  have : IsProbabilityMeasure π.val := π.property.isProbabilityMeasure
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul' _ _ ENNReal.coe_ne_top]

end MeasureTheory

section UniformContinuousOn

variable {α E : Type*} [MeasurableSpace α] [PseudoEMetricSpace α] [OpensMeasurableSpace α]
  [NormedAddCommGroup E] [SecondCountableTopologyEither α E] {f : α → E} {s : Set α} {C : ℝ≥0}

/-- A function that is continuous and bounded on a measurable set `s` is integrable for every finite
measure carried by `s`. -/
theorem ContinuousOn.integrable_of_ae_mem (hf : ContinuousOn f s) (hs : MeasurableSet s)
    (hC : ∀ x ∈ s, ‖f x‖₊ ≤ C) {μ : Measure α} [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, x ∈ s) :
    Integrable f μ := by
  refine Integrable.of_bound ?_ C (hμ.mono fun x hx => hC x hx)
  rw [← Measure.restrict_eq_self_of_ae_mem hμ]
  exact hf.aestronglyMeasurable hs

variable [NormedSpace ℝ E]

/-- **Uniformly continuous test functions and the transport cost.** Let `f` be uniformly continuous
and bounded on a measurable set `s`. For every `ε > 0` there is a constant `K` such that
`‖∫ f dμ - ∫ f dν‖ ≤ ε + K · transportCost (edist ^ n) μ ν` for all probability measures `μ`, `ν`
carried by `s`. -/
theorem UniformContinuousOn.exists_enorm_integral_sub_le_add_mul_transportCost
    (hf : UniformContinuousOn f s) (hs : MeasurableSet s) (hC : ∀ x ∈ s, ‖f x‖₊ ≤ C) (n : ℕ)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : ℝ≥0, ∀ (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      (∀ᵐ x ∂μ, x ∈ s) → (∀ᵐ x ∂ν, x ∈ s) →
        ‖∫ x, f x ∂μ - ∫ x, f x ∂ν‖ₑ ≤ ε + K * transportCost (fun z => edist z.1 z.2 ^ n) μ ν := by
  obtain ⟨K, hK⟩ := hf.exists_enorm_sub_le_add_mul_edist_pow hC n hε
  exact ⟨K, fun μ ν _ _ hμ hν => enorm_integral_sub_le_add_mul_transportCost hμ hν hK
    (hf.continuousOn.integrable_of_ae_mem hs hC hμ) (hf.continuousOn.integrable_of_ae_mem hs hC hν)⟩

/-- **Random measures at a small expected transport cost have close integrals.** Let `μ i ω` and
`ν i ω` be probability measures carried by a measurable set `s`, and let `f` be uniformly continuous
and bounded on `s`. If the expected transport cost `∫⁻ transportCost (edist ^ n) (μ i ω) (ν i ω)`
tends to `0`, then `∫ ‖∫ f dμ i ω - ∫ f dν i ω‖ ^ 2` tends to `0`. No measurability in `ω` is
assumed. -/
theorem UniformContinuousOn.tendsto_integral_sq_norm_integral_sub_of_tendsto_transportCost
    (hf : UniformContinuousOn f s) (hs : MeasurableSet s) (hC : ∀ x ∈ s, ‖f x‖₊ ≤ C) (n : ℕ)
    {ι : Type*} {L : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] {μ ν : ∀ i, Ω i → Measure α}
    (hμ : ∀ᶠ i in L, ∀ᵐ ω ∂P i, IsProbabilityMeasure (μ i ω) ∧ ∀ᵐ x ∂μ i ω, x ∈ s)
    (hν : ∀ᶠ i in L, ∀ᵐ ω ∂P i, IsProbabilityMeasure (ν i ω) ∧ ∀ᵐ x ∂ν i ω, x ∈ s)
    (h : Tendsto (fun i => ∫⁻ ω, transportCost (fun z => edist z.1 z.2 ^ n) (μ i ω) (ν i ω) ∂P i)
      L (𝓝 0)) :
    Tendsto (fun i => ∫ ω, ‖∫ x, f x ∂μ i ω - ∫ x, f x ∂ν i ω‖ ^ 2 ∂P i) L (𝓝 0) := by
  -- it is enough to bound the lower integral, because the integrand is nonnegative
  have hreal : ∀ i, (∫ ω, ‖∫ x, f x ∂μ i ω - ∫ x, f x ∂ν i ω‖ ^ 2 ∂P i) ≤
      (∫⁻ ω, ‖∫ x, f x ∂μ i ω - ∫ x, f x ∂ν i ω‖ₑ ^ 2 ∂P i).toReal := fun i => by
    have hle := (Real.le_norm_self _).trans (norm_integral_le_lintegral_norm (μ := P i)
      fun ω => ‖∫ x, f x ∂μ i ω - ∫ x, f x ∂ν i ω‖ ^ 2)
    refine hle.trans_eq (congrArg ENNReal.toReal (lintegral_congr fun ω => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm]
  suffices hlim : Tendsto (fun i => ∫⁻ ω, ‖∫ x, f x ∂μ i ω - ∫ x, f x ∂ν i ω‖ₑ ^ 2 ∂P i)
      L (𝓝 0) from
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim)
      (fun i => integral_nonneg fun _ => sq_nonneg _) hreal
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  -- the integrand is at most `2 C ‖…‖ₑ`, and `‖…‖ₑ ≤ ε + K Δ`
  obtain ⟨ε, hε, hεδ⟩ : ∃ ε : ℝ≥0∞, 0 < ε ∧ 2 * C * (ε + ε) ≤ δ := by
    have ht : Tendsto (fun ε : ℝ≥0∞ => 2 * C * (ε + ε)) (𝓝 0) (𝓝 (2 * C * (0 + 0))) :=
      ENNReal.Tendsto.const_mul (tendsto_id.add tendsto_id) (Or.inr (by finiteness))
    rw [add_zero, mul_zero] at ht
    have h1 := ((ENNReal.tendsto_nhds_zero.1 ht δ hδ).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ≥0∞)))
    obtain ⟨ε, h2, h3⟩ := h1.exists
    exact ⟨ε, h3, h2⟩
  obtain ⟨K, hK⟩ := hf.exists_enorm_integral_sub_le_add_mul_transportCost hs hC n hε
  have hKlim : Tendsto (fun i => K * ∫⁻ ω, transportCost (fun z => edist z.1 z.2 ^ n)
      (μ i ω) (ν i ω) ∂P i) L (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.coe_ne_top (r := K)))
  filter_upwards [hμ, hν, ENNReal.tendsto_nhds_zero.1 hKlim ε hε] with i hμi hνi hi
  have hnorm : ∀ (ρ : Measure α) [IsProbabilityMeasure ρ], (∀ᵐ x ∂ρ, x ∈ s) →
      ‖∫ x, f x ∂ρ‖ₑ ≤ C := fun ρ _ hρ => by
    have := norm_integral_le_of_norm_le_const (hρ.mono fun x hx => (hC x hx : ‖f x‖ ≤ C))
    rw [probReal_univ, mul_one] at this
    exact ENNReal.coe_le_coe.2 this
  calc ∫⁻ ω, ‖∫ x, f x ∂μ i ω - ∫ x, f x ∂ν i ω‖ₑ ^ 2 ∂P i
      ≤ ∫⁻ ω,
          2 * C * (ε + K * transportCost (fun z => edist z.1 z.2 ^ n) (μ i ω) (ν i ω)) ∂P i := by
        refine lintegral_mono_ae ?_
        filter_upwards [hμi, hνi] with ω ⟨h1, h2⟩ ⟨h3, h4⟩
        rw [sq, two_mul]
        exact mul_le_mul' (eNorm_sub_le.trans (add_le_add (hnorm _ h2) (hnorm _ h4)))
          (hK _ _ h2 h4)
    _ = 2 * C * (ε + K * ∫⁻ ω,
        transportCost (fun z => edist z.1 z.2 ^ n) (μ i ω) (ν i ω) ∂P i) := by
        rw [lintegral_const_mul' _ _ (by finiteness), lintegral_add_left measurable_const,
          lintegral_const, measure_univ, mul_one, lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    _ ≤ 2 * C * (ε + ε) := by gcongr
    _ ≤ δ := hεδ

end UniformContinuousOn
