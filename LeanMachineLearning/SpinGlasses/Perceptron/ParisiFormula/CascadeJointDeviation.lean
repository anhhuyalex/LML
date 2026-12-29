/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MeanAbsoluteDeviation
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.EventuallyUniformOnCompact
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.CascadeComparisonFunctional
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FullCascadeVariance
import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.CascadeEnrichedModel
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.CascadeTruncationLimit

/-!
# Deviation of the truncated model over the cascade and the other disorder

The upper bound for the free energy (OpenAI 2026, proof of Proposition 5.1) uses the enriched model
with the cascade weights truncated to a finite leaf set `L`. This file bounds the mean absolute
deviation of its log-partition function over all the disorder: the cascade, the number of patterns,
the Gaussian disorder and the patterns. The bound at a fixed cascade is the finite-leaf bound. The
deviation over the cascade converges, as `L` grows, to the deviation for the full cascade, which
Lemma 5.2 bounds (`FullCascadeVariance.lean`).

* `SpinGlasses.memLp_two_cascade_enrichedLogPartition_truncatedCascadeWeight` and
  `SpinGlasses.integral_cascade_enrichedLogPartition_truncatedCascadeWeight`: the log-partition
  function is square integrable over all the disorder, with joint mean
  `cascadeTruncatedMeanLogPartition`;
* `SpinGlasses.integral_abs_cascade_enrichedLogPartition_sub_le_add`: the split into the two
  deviations;
* `SpinGlasses.eventually_integral_abs_cascade_enrichedLogPartition_sub_le`: for all large `L`, the
  mean absolute deviation over all the disorder is at most
  `√(N h_r + K² ∑ b² + 2 C² N t) + 2 √(Var log W) + ε`;
* `eventually_forall_comparisonBox_integral_abs_cascade_enrichedMeanLogPartition_sub_le`:
  the deviation over the cascade is small uniformly on the box of the comparison functional.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Lemma 5.2 and the proof of
  Proposition 5.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Function Filter Topology
open scoped Matrix NNReal ENNReal

namespace SpinGlasses

variable {r N : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳] {ρ : Measure 𝒳} [IsProbabilityMeasure ρ]

/-- **The log-partition function with truncated cascade weights is square integrable over the
cascade and the rest of the disorder**, for every nonempty leaf set `L`. -/
theorem memLp_two_cascade_enrichedLogPartition_truncatedCascadeWeight (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h) {b u : ℕ × ℕ → ℝ} (hb : Summable b)
    (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K) {t : ℝ} (ht : 0 ≤ t) {L : Finset (Fin r → ℕ)}
    [Nonempty L] :
    MemLp (fun q : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) ×
        (ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → 𝒳))) =>
        enrichedLogPartition f configWeight[m₀, L, q.1] h b u q.2.1 q.2.2)
      2 (cascadeLaw(ζ).prod ((poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L, ρ])) := by
  refine memLp_two_prod_of_ae_variance_le
    (measurable_enrichedLogPartition_uncurry hf (measurable_configWeight m₀ L) h b u
      ).aestronglyMeasurable
    (V := N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2 + 2 * (C : ℝ) ^ 2 * (N * t).toNNReal)
    (B := (C : ℝ) * N * t + (3 / 2 : ℝ) * N * h (Fin.last r) + 2 * K ^ 2 * ∑' p, b p ^ 2) ?_
  filter_upwards [ae_cascadeLaw_cascadeWeight_pos_and_hasSum hζ0 hζ1 hmono]
    with u_c ⟨hpos, _⟩
  have hmem := memLp_two_enrichedLogPartition_poisson (ρ := ρ) hN hf hC
    configWeight[m₀, L, u_c] h0 hm hb hb0 hu (N * t).toNNReal
  refine ⟨hmem, variance_enrichedLogPartition_poisson_le hN hf hC _ h0 hm hb hb0 hu _, ?_⟩
  rw [integral_prod _ (hmem.integrable one_le_two)]
  exact abs_enrichedMeanLogPartition_le_of_prob hN hf hC
    (configWeight_pos_and_sum_eq_one hm₀ hpos).1
    (configWeight_pos_and_sum_eq_one hm₀ hpos).2 h0 hm hb hb0 hu ht

/-- **The joint mean of the model with truncated cascade weights** over the cascade, the pattern
count, the Gaussian disorder and the patterns is `cascadeTruncatedMeanLogPartition`. -/
theorem integral_cascade_enrichedLogPartition_truncatedCascadeWeight (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h) {b u : ℕ × ℕ → ℝ} (hb : Summable b)
    (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K) {t : ℝ} (ht : 0 ≤ t) {L : Finset (Fin r → ℕ)}
    [Nonempty L] :
    ∫ q, enrichedLogPartition f configWeight[m₀, L, q.1] h b u q.2.1 q.2.2
      ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L, ρ])) =
      cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f m₀ b t h u := by
  have hmem := memLp_two_cascade_enrichedLogPartition_truncatedCascadeWeight (ρ := ρ) hN hζ0 hζ1
    hmono hf hC hm₀ h0 hm hb hb0 hu ht (L := L)
  have hsec : ∀ u_c, ∫ d, enrichedLogPartition f configWeight[m₀, L, u_c] h b u d.1 d.2
      ∂(poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L, ρ] =
      enrichedMeanLogPartition (N := N) ρ f configWeight[m₀, L, u_c] b t h u := fun u_c =>
    integral_prod _ ((memLp_two_enrichedLogPartition_poisson hN hf hC _ h0 hm hb hb0 hu
      _).integrable one_le_two)
  rw [integral_prod _ (hmem.integrable one_le_two)]
  exact integral_congr_ae (ae_of_all _ hsec)

/-- **Splitting the `L¹` deviation of the model with truncated cascade weights**: over all the
disorder, the mean absolute deviation of the log-partition function is at most
`√(N h_r + K² ∑ b² + 2 C² N t)`, which bounds the deviation at a fixed cascade realization
(`integral_abs_enrichedLogPartition_sub_le_poisson`), plus the mean absolute deviation over the
cascade of the mean at a fixed realization. -/
theorem integral_abs_cascade_enrichedLogPartition_sub_le_add (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h) {b u : ℕ × ℕ → ℝ} (hb : Summable b)
    (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K) {t : ℝ} (ht : 0 ≤ t) {L : Finset (Fin r → ℕ)}
    [Nonempty L] :
    ∫ q, |enrichedLogPartition f configWeight[m₀, L, q.1] h b u q.2.1 q.2.2 -
        cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f m₀ b t h u|
      ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L, ρ])) ≤
      √(N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2 + 2 * (C : ℝ) ^ 2 * (N * t).toNNReal) +
        ∫ u_c, |enrichedMeanLogPartition (N := N) ρ f configWeight[m₀, L, u_c] b t h u -
          cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f m₀ b t h u| ∂cascadeLaw(ζ) := by
  have hmem := memLp_two_cascade_enrichedLogPartition_truncatedCascadeWeight (ρ := ρ) hN hζ0 hζ1
    hmono hf hC hm₀ h0 hm hb hb0 hu ht (L := L)
  have hsec : ∀ u_c, ∫ d, enrichedLogPartition f configWeight[m₀, L, u_c] h b u d.1 d.2
      ∂(poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L, ρ] =
      enrichedMeanLogPartition (N := N) ρ f configWeight[m₀, L, u_c] b t h u := fun u_c =>
    integral_prod _ ((memLp_two_enrichedLogPartition_poisson hN hf hC _ h0 hm hb hb0 hu
      _).integrable one_le_two)
  have hjoint := integral_cascade_enrichedLogPartition_truncatedCascadeWeight (ρ := ρ) hN hζ0 hζ1
    hmono hf hC hm₀ h0 hm hb hb0 hu ht (L := L)
  have hsplit := integral_norm_sub_integral_prod_le (hmem.integrable one_le_two)
    (∫ q, enrichedLogPartition f configWeight[m₀, L, q.1] h b u q.2.1 q.2.2
      ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L, ρ])))
  simp only [Real.norm_eq_abs, hsec, hjoint] at hsplit
  refine hsplit.trans (add_le_add_left ?_ _)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => integral_nonneg fun _ => abs_nonneg _)
    (integrable_const √(N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2 +
      2 * (C : ℝ) ^ 2 * (N * t).toNNReal)) (ae_of_all _ fun u_c => ?_)).trans_eq (by simp)
  have hle := integral_abs_enrichedLogPartition_sub_le_poisson (ρ := ρ) hN hf hC
    configWeight[m₀, L, u_c] h0 hm hb hb0 hu (N * t).toNNReal
  rwa [hsec] at hle

/-- **The cascade deviation of the mean at a fixed cascade realization, for large leaf sets**: for
every `ε > 0` and all large enough finite leaf sets `L`, the mean absolute deviation over the
cascade of `enrichedMeanLogPartition` with truncated weights is at most `2 √(Var log W) + ε`. The
proof passes to the limit `L → ∞` by dominated convergence
(`tendsto_integral_norm_sub_integral_of_ae_tendsto`) and bounds the limit by
`integral_abs_integral_log_tsum_fullLeafEnergy_sub_le`. -/
theorem eventually_integral_abs_cascade_enrichedMeanLogPartition_sub_le (hN : N ≠ 0)
    {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ))
    {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K) {t : ℝ}
    (ht : 0 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : Finset (Fin r → ℕ) in atTop,
      ∫ u_c, |enrichedMeanLogPartition (N := N) ρ f configWeight[m₀, L, u_c] b t h u -
          cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f m₀ b t h u| ∂cascadeLaw(ζ) ≤
        2 * √(Var[fun u_c => Real.log (∑' α : Fin r → ℕ, ∏ i, leafLabel u_c α i).toReal;
          cascadeLaw(ζ)]) + ε := by
  have hgood := ae_cascadeLaw_cascadeWeight_pos_and_hasSum hζ0 hζ1 hmono
  have hlim : ∀ᵐ u_c ∂cascadeLaw(ζ), Tendsto (fun L : Finset (Fin r → ℕ) =>
      enrichedMeanLogPartition (N := N) ρ f configWeight[m₀, L, u_c] b t h u) atTop
      (𝓝 (∫ d, Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
        ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f m₀ h b u d.1 d.2 (σ, α)))
        ∂(poissonMeasure (N * t).toNNReal).prod fullEnrichedLaw[r, N, ρ])) := by
    filter_upwards [hgood] with u_c ⟨hpos, hsum⟩
    rw [integral_prod _ ((memLp_two_and_variance_log_tsum_fullLeafEnergy_le hN hf hC hm₀ h0 hm hb
      hb0
      hu hpos hsum _).1.integrable one_le_two)]
    exact tendsto_enrichedMeanLogPartition_truncatedCascadeWeight hN hf hC hm₀ h0 hm hb hb0 hu t
      hpos hsum
  have hbound : ∀ᶠ L : Finset (Fin r → ℕ) in atTop, ∀ᵐ u_c ∂cascadeLaw(ζ),
      ‖enrichedMeanLogPartition (N := N) ρ f configWeight[m₀, L, u_c] b t h u‖ ≤
        (C : ℝ) * N * t + (3 / 2 : ℝ) * N * h (Fin.last r) + 2 * K ^ 2 * ∑' p, b p ^ 2 := by
    filter_upwards [eventually_finset_mem_atTop (fun _ => 0)] with L hL
    have : Nonempty L := ⟨⟨fun _ => 0, hL⟩⟩
    filter_upwards [hgood] with u_c ⟨hpos, _⟩
    exact (Real.norm_eq_abs _).trans_le (abs_enrichedMeanLogPartition_le_of_prob hN hf hC
      (configWeight_pos_and_sum_eq_one hm₀ hpos).1 (configWeight_pos_and_sum_eq_one hm₀ hpos).2 h0
        hm hb hb0 hu ht)
  have hdev := tendsto_integral_norm_sub_integral_of_ae_tendsto (Eventually.of_forall fun L =>
    (measurable_enrichedMeanLogPartition_truncatedCascadeWeight (N := N) L hf m₀ b t h
      u).aestronglyMeasurable) hbound hlim
  simp only [Real.norm_eq_abs] at hdev
  exact hdev.eventually (Iic_mem_nhds ((integral_abs_integral_log_tsum_fullLeafEnergy_sub_le hN hζ0
    hζ1 hmono hf hC hm₀ h0 hm hb hb0 hu ht).trans_lt (lt_add_of_pos_right _ hε)))

/-- **The `L¹` deviation over all the disorder of the model with truncated cascade weights**
(the input `hv` of the Ghirlanda–Guerra step, OpenAI 2026, Lemma 5.2): for every `ε > 0`, for all
large enough finite leaf sets `L`, the mean absolute deviation of the log-partition function over
the cascade, the pattern count, the Gaussian disorder and the patterns is at most
`√(N h_r + K² ∑ b² + 2 C² N t) + 2 √(Var log W) + ε`. The first term bounds the deviation at a fixed
cascade realization; the second bounds, for large `L`, the deviation over the cascade of the mean
at a fixed realization. The two pieces are `integral_abs_cascade_enrichedLogPartition_sub_le_add`
and `eventually_integral_abs_cascade_enrichedMeanLogPartition_sub_le`. -/
theorem eventually_integral_abs_cascade_enrichedLogPartition_sub_le (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h) {b u : ℕ × ℕ → ℝ} (hb : Summable b)
    (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K) {t : ℝ} (ht : 0 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : Finset (Fin r → ℕ) in atTop,
      ∫ q, |enrichedLogPartition f configWeight[m₀, L, q.1] h b u q.2.1 q.2.2 -
          cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f m₀ b t h u|
        ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L, ρ])) ≤
      √(N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2 + 2 * (C : ℝ) ^ 2 * (N * t).toNNReal) +
        2 * √(Var[fun u_c => Real.log (∑' α : Fin r → ℕ, ∏ i, leafLabel u_c α i).toReal;
          cascadeLaw(ζ)]) + ε := by
  filter_upwards [eventually_finset_mem_atTop (fun _ => 0),
    eventually_integral_abs_cascade_enrichedMeanLogPartition_sub_le (ρ := ρ) hN hζ0 hζ1 hmono hf hC
      hm₀
      h0 hm hb hb0 hu ht hε] with L hL hdev
  have : Nonempty L := ⟨⟨fun _ => 0, hL⟩⟩
  linarith [integral_abs_cascade_enrichedLogPartition_sub_le_add (ρ := ρ) hN hζ0 hζ1 hmono hf hC hm₀
    h0
    hm hb hb0 hu ht (L := L)]

/-- **The cascade deviation of the mean is Lipschitz on the comparison box**, uniformly in the leaf
set `L`: the mean absolute deviation, over the cascade, of the mean at a fixed cascade realization
changes by at most `2 (C N + 3/2 N + 4 ∑ b²)` times the distance of the parameters. -/
theorem integral_abs_cascade_enrichedMeanLogPartition_sub_le_add_mul_dist (hN : N ≠ 0)
    {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) {L : Finset (Fin r → ℕ)} [Nonempty L]
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1)
    {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {m : ℕ} (enum : Fin m ↪ ℕ × ℕ) {α H : ℝ}
    {x y : ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ)} (hx : x ∈ comparisonBox[r, m, α, H])
    (hy : y ∈ comparisonBox[r, m, α, H]) :
    ∫ u_c, |enrichedMeanLogPartition (N := N) ρ f configWeight[m₀, L, u_c] b x.1 x.2.1
        (extend enum x.2.2 fun _ => (3 / 2 : ℝ)) - cascadeTruncatedMeanLogPartition ρ ζ L f m₀ b
        x.1 x.2.1 (extend enum x.2.2 fun _ => (3 / 2 : ℝ))| ∂cascadeLaw(ζ) ≤
      ∫ u_c, |enrichedMeanLogPartition (N := N) ρ f configWeight[m₀, L, u_c] b y.1 y.2.1
        (extend enum y.2.2 fun _ => (3 / 2 : ℝ)) - cascadeTruncatedMeanLogPartition ρ ζ L f m₀ b
        y.1 y.2.1 (extend enum y.2.2 fun _ => (3 / 2 : ℝ))| ∂cascadeLaw(ζ) +
      2 * ((C : ℝ) * N + (3 / 2 : ℝ) * N + 4 * ∑' p, b p ^ 2) * dist x y := by
  have hint : ∀ z ∈ comparisonBox[r, m, α, H], Integrable (fun u_c =>
      enrichedMeanLogPartition (N := N) ρ f configWeight[m₀, L, u_c] b z.1 z.2.1
        (extend enum z.2.2 fun _ => (3 / 2 : ℝ))) cascadeLaw(ζ) := fun z hz =>
    integrable_enrichedMeanLogPartition_truncatedCascadeWeight hN hζ0 hζ1 hmono hf hC hm₀ hz.2.1.1
      hz.2.1.2.1 hb hb0 (abs_extend_perturbation_le_two enum fun j => hz.2.2 j (Set.mem_univ j))
      hz.1.1
  rw [mul_assoc]
  exact integral_abs_sub_integral_le_of_ae_abs_sub_le (hint x hx) (hint y hy)
    (ae_of_all _ fun u_c => abs_enrichedMeanLogPartition_sub_le_mul_dist hN hf hC
      configWeight[m₀, L, u_c] hb hb0 enum hx hy)

/-- **The cascade deviation of the mean is small uniformly on the comparison box** for large leaf
sets: for every `ε > 0` and all large enough finite leaf sets `L`, at every parameter of the box the
mean absolute deviation over the cascade of `enrichedMeanLogPartition` with truncated weights is at
most `2 √(Var log W) + ε`. The pointwise bound
`eventually_integral_abs_cascade_enrichedMeanLogPartition_sub_le` becomes uniform because the
deviation is Lipschitz on the compact box with a constant independent of `L`
(`integral_abs_cascade_enrichedMeanLogPartition_sub_le_add_mul_dist`). -/
theorem eventually_forall_comparisonBox_integral_abs_cascade_enrichedMeanLogPartition_sub_le
    (hN : N ≠ 0) {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ))
    {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1) {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    {m : ℕ} (enum : Fin m ↪ ℕ × ℕ) {α H ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : Finset (Fin r → ℕ) in atTop, ∀ x ∈ comparisonBox[r, m, α, H],
      ∫ u_c, |enrichedMeanLogPartition (N := N) ρ f configWeight[m₀, L, u_c] b x.1 x.2.1
          (extend enum x.2.2 fun _ => (3 / 2 : ℝ)) - cascadeTruncatedMeanLogPartition (N := N) ρ ζ L
          f m₀ b x.1 x.2.1 (extend enum x.2.2 fun _ => (3 / 2 : ℝ))| ∂cascadeLaw(ζ) ≤
        2 * √(Var[fun u_c => Real.log (∑' α : Fin r → ℕ, ∏ i, leafLabel u_c α i).toReal;
          cascadeLaw(ζ)]) + ε := by
  have hunif := isCompact_comparisonBox.eventually_forall_le_add (half_pos hε)
    (l := atTop) (M := 2 * ((C : ℝ) * N + (3 / 2 : ℝ) * N + 4 * ∑' p, b p ^ 2))
    (c := 2 * √(Var[fun u_c => Real.log (∑' α : Fin r → ℕ, ∏ i, leafLabel u_c α i).toReal;
      cascadeLaw(ζ)]) + ε / 2)
    (F := fun (L : Finset (Fin r → ℕ)) (x : ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ)) =>
      ∫ u_c, |enrichedMeanLogPartition (N := N) ρ f configWeight[m₀, L, u_c] b x.1 x.2.1
        (extend enum x.2.2 fun _ => (3 / 2 : ℝ)) - cascadeTruncatedMeanLogPartition (N := N) ρ ζ L
        f m₀ b x.1 x.2.1 (extend enum x.2.2 fun _ => (3 / 2 : ℝ))| ∂cascadeLaw(ζ))
    (S := comparisonBox[r, m, α, H]) ?_ fun x hx =>
      eventually_integral_abs_cascade_enrichedMeanLogPartition_sub_le hN hζ0 hζ1 hmono hf hC hm₀
        hx.2.1.1 hx.2.1.2.1 hb hb0
        (abs_extend_perturbation_le_two enum fun j => hx.2.2 j (Set.mem_univ j)) hx.1.1
        (half_pos hε)
  · filter_upwards [hunif] with L hL x hx
    rw [← add_halves ε, ← add_assoc]
    exact hL x hx
  · filter_upwards [eventually_finset_mem_atTop (fun _ => 0)] with L hL
    have : Nonempty L := ⟨⟨fun _ => 0, hL⟩⟩
    exact fun x hx y hy => integral_abs_cascade_enrichedMeanLogPartition_sub_le_add_mul_dist hN
      hζ0 hζ1 hmono hf hC hm₀ hb hb0 enum hx hy

end SpinGlasses
