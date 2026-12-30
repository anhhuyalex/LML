/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedDominatedConvergence
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.CascadeEnrichedModel
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FullTreeLeafWeights
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FullTreeDisorder
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogTsum
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Moments
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Shift

/-!
# Convergence of the finite-leaf free energy to the full cascade

For every fixed system size `N` and parameters `(t, h, u)`, as the finite leaf set `L ⊆ Fin r → ℕ`
increases to the whole tree (`L → atTop` in `Finset (Fin r → ℕ)`), the mean log-partition function
of the finite-leaf enriched model and its time derivative converge to their values for the full
cascade:

* `SpinGlasses.tendsto_enrichedMeanLogPartition_truncatedCascadeWeight` for fixed cascade weights,
  `SpinGlasses.tendsto_cascadeTruncatedMeanLogPartition` for the cascade average;
* `SpinGlasses.tendsto_cascade_time_derivative` for the expected increment that one more pattern
  causes, which is the derivative in `t`.

The Gibbs averages are treated in `CascadeTruncationReplicas.lean`, and the mean absolute deviation
in `CascadeTruncationDeviation.lean`. These convergence theorems are the bridge between the
finite-state-space contact-point estimates in `EnrichedModel.lean` and `CascadeEnrichedModel.lean`
and the invariance of the full cascade (`integral_tilted_cascade_overlap_ge`,
`memLp_two_and_variance_log_tsum_cascade_mul_le`) needed for Lemma 5.2, Eq. (5.5), and
Proposition 5.1 of OpenAI (2026).

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 5.1–5.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Function Filter Topology
open scoped Matrix NNReal ENNReal

namespace SpinGlasses

variable {r N : ℕ}
  {𝒳 : Type*} [MeasurableSpace 𝒳] {ρ : Measure 𝒳} [IsProbabilityMeasure ρ]

/-- Helper: pullback of `enrichedLogPartition` integral to the full-tree disorder space,
splitting off `-log ∑_{β ∈ L} cascadeWeight(r, u_c; β)`. -/
private theorem integral_enrichedLogPartition_eq_full_sub (hN : N ≠ 0)
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    {u_c : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞}
    (hpos : ∀ α : Fin r → ℕ, 0 < cascadeWeight(r, u_c; α))
    {L : Finset (Fin r → ℕ)} (hL : L.Nonempty) (n : ℕ) :
    ∫ ω, enrichedLogPartition f configWeight[m₀, L, u_c] h b u n ω
      ∂enrichedLaw[N, L, ρ] =
    (∫ ω, Real.log (∑ α ∈ L, cascadeWeight(r, u_c; α) *
        ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f m₀ h b u n ω (σ, α)))
    ∂fullEnrichedLaw[r, N, ρ]) -
      Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β)) := by
  have hLne : Nonempty L := Finset.nonempty_coe_sort.2 hL
  have hmp := measurePreserving_restrictDisorder_prod (N := N) L patternSeqLaw[ρ]
  have hi := integrable_enrichedLogPartition (ρ := ρ) hN hf hC configWeight[m₀, L, u_c]
    h0 hm hb hb0 hu n
  have hpt := enrichedLogPartition_restrict_truncatedCascadeWeight (N := N) f hm₀.1 h b u hpos hL n
  have hsub := (hmp.integrable_comp_of_integrable hi).congr (ae_of_all _ hpt)
  have hnum := (hsub.add (integrable_const (Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β))))).congr
    (ae_of_all _ fun ω => sub_add_cancel _ _)
  rw [← hmp.integral_comp_of_aestronglyMeasurable hi.aestronglyMeasurable, integral_congr_ae
    (ae_of_all _ hpt), integral_sub hnum (integrable_const _)]
  simp only [integral_const, probReal_univ, one_smul]

/-- **The mean of the finite-leaf log-partition function with `n` patterns grows at most linearly
in `n`:** its absolute value is at most the bound at `n = 0` plus `C n`. -/
theorem abs_integral_enrichedLogPartition_truncated_le
    (hN : N ≠ 0) {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0}
    (hC : ∀ σ y, |f σ y| ≤ C) {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    {L : Finset (Fin r → ℕ)} [Nonempty L] {u_c : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞}
    (hpos : ∀ α : Fin r → ℕ, 0 < cascadeWeight(r, u_c; α)) (n : ℕ) :
    |∫ ω, enrichedLogPartition f configWeight[m₀, L, u_c] h b u n ω ∂enrichedLaw[N, L, ρ]| ≤
      ((3 / 2 : ℝ) * N * h (Fin.last r) + 2 * K ^ 2 * ∑' p, b p ^ 2) + (C : ℝ) * n := by
  have h0b := abs_enrichedMeanLogPartition_le_of_prob (ρ := ρ) (L := L) hN hf hC
    (configWeight_pos_and_sum_eq_one hm₀ hpos).1 (configWeight_pos_and_sum_eq_one hm₀ hpos).2 h0 hm
      hb hb0 hu le_rfl
  simp only [enrichedMeanLogPartition, mul_zero, Real.toNNReal_zero,
    TauCeti.Probability.poissonMeasure_zero, integral_dirac, zero_add] at h0b
  have hdiff := abs_sub_zero_le_of_abs_succ_sub_le (g := fun m =>
    ∫ ω, enrichedLogPartition f configWeight[m₀, L, u_c] h b u m ω ∂enrichedLaw[N, L, ρ])
    (fun k => norm_integral_enrichedLogPartition_succ_sub_le hN hf hC _ h0 hm hb hb0 hu k) n
  have htri := abs_sub_abs_le_abs_sub
    (∫ ω, enrichedLogPartition f configWeight[m₀, L, u_c] h b u n ω ∂enrichedLaw[N, L, ρ])
    (∫ ω, enrichedLogPartition f configWeight[m₀, L, u_c] h b u 0 ω ∂enrichedLaw[N, L, ρ])
  linarith

/-- **Convergence of the mean log-partition function with `n` patterns** for fixed cascade weights,
and integrability of the limit. -/
theorem integrable_and_tendsto_integral_enrichedLogPartition_truncatedCascadeWeight
    (hN : N ≠ 0) {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0}
    (hC : ∀ σ y, |f σ y| ≤ C) {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    {u_c : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞} (hpos : ∀ α : Fin r → ℕ, 0 < cascadeWeight(r, u_c; α))
    (hsum : HasSum (fun α : Fin r → ℕ => cascadeWeight(r, u_c; α)) 1) (n : ℕ) :
    Integrable (fun ω => Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
        ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f m₀ h b u n ω (σ, α)))) fullEnrichedLaw[r, N, ρ]
    ∧
    Tendsto (fun L : Finset (Fin r → ℕ) =>
        ∫ ω, enrichedLogPartition f configWeight[m₀, L, u_c] h b u n ω
          ∂enrichedLaw[N, L, ρ])
      atTop (𝓝 (∫ ω, Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
        ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f m₀ h b u n ω (σ, α)))
        ∂fullEnrichedLaw[r, N, ρ])) := by
  obtain ⟨hint_f, hsumm, hlog0⟩ :=
    integrable_fullCascade_leafWeights (ρ := ρ) hN hf hC hm₀ h0 hm hb hb0 hu hpos hsum n
  have hmain := integrable_log_tsum_and_tendsto_integral_log_sum (a₀ := fun _ : Fin r => 0)
    (fun α => ae_of_all _ fun ω => mul_nonneg (hpos α).le
      (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le))
    hint_f hsumm (ae_of_all _ fun ω => mul_pos (hpos _)
      (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)) hlog0
  refine ⟨hmain.1, ?_⟩
  have hlogS := hsum.log one_ne_zero
  rw [Real.log_one] at hlogS
  have hlim := hmain.2.sub hlogS
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_finset_mem_atTop (fun _ : Fin r => (0 : ℕ))] with L hL
  exact (integral_enrichedLogPartition_eq_full_sub hN hf hC hm₀ h0 hm hb hb0 hu hpos
    ⟨fun _ => 0, hL⟩ n).symm

/-- **Convergence of `enrichedMeanLogPartition` to the full-cascade mean log-partition function**
for a fixed cascade realization `u_c` with positive summable weights `∑_α v_α = 1`:
as `L → atTop` in `Finset (Fin r → ℕ)`,
`enrichedMeanLogPartition ρ f configWeight[m₀, L, u_c] b t h u` converges to the full-cascade
mean log-partition function `∫ n, ∫ ω, log (∑' α, v_α ∑_σ exp (fullLeafEnergy ...)) ∂P ∂Po(N t)`. -/
theorem tendsto_enrichedMeanLogPartition_truncatedCascadeWeight
    (hN : N ≠ 0) {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0}
    (hC : ∀ σ y, |f σ y| ≤ C) {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K) (t : ℝ)
    {u_c : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞} (hpos : ∀ α : Fin r → ℕ, 0 < cascadeWeight(r, u_c; α))
    (hsum : HasSum (fun α : Fin r → ℕ => cascadeWeight(r, u_c; α)) 1) :
    Tendsto (fun L : Finset (Fin r → ℕ) =>
        enrichedMeanLogPartition (N := N) ρ f configWeight[m₀, L, u_c] b t h u)
      atTop (𝓝 (∫ n : ℕ, ∫ ω, Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
          ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f m₀ h b u n ω (σ, α)))
        ∂fullEnrichedLaw[r, N, ρ] ∂poissonMeasure (N * t).toNNReal)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun n : ℕ => ((3 / 2 : ℝ) * N * h (Fin.last r) + 2 * K ^ 2 * ∑' p, b p ^ 2) + (C : ℝ) * n)
    (Eventually.of_forall fun _ => .of_discrete) ?_
    ((integrable_const _).add
      ((TauCeti.Probability.integrable_natCast_poissonMeasure _).const_mul (C : ℝ)))
    (ae_of_all _ fun n =>
      (integrable_and_tendsto_integral_enrichedLogPartition_truncatedCascadeWeight hN hf hC hm₀
        h0 hm hb hb0 hu hpos hsum n).2)
  filter_upwards [eventually_finset_mem_atTop (fun _ : Fin r => (0 : ℕ))] with L hL
  have : Nonempty L := ⟨⟨fun _ => 0, hL⟩⟩
  exact ae_of_all _ (abs_integral_enrichedLogPartition_truncated_le hN hf hC hm₀ h0 hm hb hb0 hu
    hpos)

/-- **Convergence of `cascadeTruncatedMeanLogPartition` to the full-cascade mean log-partition
function** as `L → atTop` in `Finset (Fin r → ℕ)`. -/
theorem tendsto_cascadeTruncatedMeanLogPartition
    (hN : N ≠ 0) {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r))
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun L : Finset (Fin r → ℕ) =>
        cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f m₀ b t h u)
      atTop (𝓝 (∫ u_c, ∫ n : ℕ, ∫ ω, Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
          ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f m₀ h b u n ω (σ, α)))
        ∂fullEnrichedLaw[r, N, ρ] ∂poissonMeasure (N * t).toNNReal ∂cascadeLaw(ζ))) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ => (C : ℝ) * N * t + (3 / 2 : ℝ) * N * h (Fin.last r) + 2 * K ^ 2 * ∑' p, b p ^ 2)
    (Eventually.of_forall fun L =>
      (measurable_enrichedMeanLogPartition_truncatedCascadeWeight L hf m₀ b t h u
        ).aestronglyMeasurable)
    ?_ (integrable_const _) ?_
  · filter_upwards [eventually_finset_mem_atTop (fun _ : Fin r => (0 : ℕ))] with L hL
    have : Nonempty L := ⟨⟨fun _ => 0, hL⟩⟩
    filter_upwards [ae_cascadeLaw_cascadeWeight_pos_and_hasSum hζ0 hζ1 hmono] with u_c ⟨hpos, _⟩
    exact abs_enrichedMeanLogPartition_le_of_prob hN hf hC
      (configWeight_pos_and_sum_eq_one hm₀ hpos).1
      (configWeight_pos_and_sum_eq_one hm₀ hpos).2 h0 hm hb hb0 hu ht
  · filter_upwards [ae_cascadeLaw_cascadeWeight_pos_and_hasSum hζ0 hζ1 hmono]
      with u_c ⟨hpos, hsum⟩
    exact tendsto_enrichedMeanLogPartition_truncatedCascadeWeight hN hf hC hm₀ h0 hm hb hb0 hu t
      hpos hsum

/-- **Convergence of the expected one-pattern increment** for fixed cascade weights and a fixed
number `n` of patterns. -/
theorem tendsto_integral_enrichedLogPartition_succ_sub
    (hN : N ≠ 0) {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0}
    (hC : ∀ σ y, |f σ y| ≤ C) {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    {u_c : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞} (hpos : ∀ α : Fin r → ℕ, 0 < cascadeWeight(r, u_c; α))
    (hsum : HasSum (fun α : Fin r → ℕ => cascadeWeight(r, u_c; α)) 1) (n : ℕ) :
    Tendsto (fun L : Finset (Fin r → ℕ) =>
        ∫ ω, (enrichedLogPartition f configWeight[m₀, L, u_c] h b u (n + 1) ω -
          enrichedLogPartition f configWeight[m₀, L, u_c] h b u n ω)
          ∂enrichedLaw[N, L, ρ])
      atTop (𝓝 (∫ ω, (Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
            ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f m₀ h b u (n + 1) ω (σ, α))) -
          Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
            ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f m₀ h b u n ω (σ, α))))
          ∂fullEnrichedLaw[r, N, ρ])) := by
  have h1 := integrable_and_tendsto_integral_enrichedLogPartition_truncatedCascadeWeight (ρ := ρ)
    hN hf hC hm₀ h0 hm hb hb0 hu hpos hsum
  rw [integral_sub (h1 (n + 1)).1 (h1 n).1]
  refine ((h1 (n + 1)).2.sub (h1 n).2).congr' ?_
  filter_upwards [eventually_finset_mem_atTop (fun _ : Fin r => (0 : ℕ))] with L hL
  have : Nonempty L := ⟨⟨fun _ => 0, hL⟩⟩
  have hi := integrable_enrichedLogPartition (ρ := ρ) hN hf hC configWeight[m₀, L, u_c]
    h0 hm hb hb0 hu
  exact (integral_sub (hi (n + 1)) (hi n)).symm

/-- **Convergence of the `t`-derivative of `cascadeTruncatedMeanLogPartition`** as `L → atTop`
in `Finset (Fin r → ℕ)`: the expected one-pattern increment `𝔼[L_{N,L}(n + 1) - L_{N,L}(n)]`
converges to its full-cascade value. -/
theorem tendsto_cascade_time_derivative
    (hN : N ≠ 0) {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r))
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    (t : ℝ) :
    Tendsto (fun L : Finset (Fin r → ℕ) =>
        ∫ u_c, ∫ n : ℕ, ∫ ω,
          (enrichedLogPartition f configWeight[m₀, L, u_c] h b u (n + 1) ω -
            enrichedLogPartition f configWeight[m₀, L, u_c] h b u n ω)
          ∂enrichedLaw[N, L, ρ]
          ∂poissonMeasure (N * t).toNNReal ∂cascadeLaw(ζ))
      atTop (𝓝 (∫ u_c, ∫ n : ℕ, ∫ ω,
          (Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
              ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f m₀ h b u (n + 1) ω (σ, α))) -
            Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
              ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f m₀ h b u n ω (σ, α))))
        ∂fullEnrichedLaw[r, N, ρ] ∂poissonMeasure (N * t).toNNReal ∂cascadeLaw(ζ))) := by
  refine tendsto_integral_integral_of_dominated_convergence
    (F := fun L p => ∫ ω, (enrichedLogPartition f configWeight[m₀, L, p.1] h b u (p.2 + 1) ω -
      enrichedLogPartition f configWeight[m₀, L, p.1] h b u p.2 ω) ∂enrichedLaw[N, L, ρ])
    (f := fun p => ∫ ω, (Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, p.1; α) *
        ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f m₀ h b u (p.2 + 1) ω (σ, α))) -
      Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, p.1; α) *
        ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f m₀ h b u p.2 ω (σ, α))))
      ∂fullEnrichedLaw[r, N, ρ])
    (fun _ => (C : ℝ)) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [eventually_finset_mem_atTop (fun _ : Fin r => (0 : ℕ))] with L hL
    have : Nonempty L := ⟨⟨fun _ => 0, hL⟩⟩
    have hs := stronglyMeasurable_integral_enrichedLogPartition_uncurry (N := N) (ρ := ρ) hf
      (measurable_configWeight m₀ L) h b u
    refine ((hs.comp_measurable (measurable_fst.prodMk (measurable_snd.add_const 1))).sub
      hs).aestronglyMeasurable.congr (ae_of_all _ fun p => ?_)
    have hi := integrable_enrichedLogPartition (ρ := ρ) hN hf hC configWeight[m₀, L, p.1]
      h0 hm hb hb0 hu
    exact (integral_sub (hi (p.2 + 1)) (hi p.2)).symm
  · filter_upwards [eventually_finset_mem_atTop (fun _ : Fin r => (0 : ℕ))] with L hL
    have : Nonempty L := ⟨⟨fun _ => 0, hL⟩⟩
    refine ae_of_all _ fun p => ?_
    have hi := integrable_enrichedLogPartition (ρ := ρ) hN hf hC configWeight[m₀, L, p.1]
      h0 hm hb hb0 hu
    rw [integral_sub (hi (p.2 + 1)) (hi p.2)]
    exact norm_integral_enrichedLogPartition_succ_sub_le hN hf hC _ h0 hm hb hb0 hu p.2
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_cascadeLaw_cascadeWeight_pos_and_hasSum hζ0 hζ1 hmono)] with p ⟨hpos, hsum⟩
    exact tendsto_integral_enrichedLogPartition_succ_sub hN hf hC hm₀ h0 hm hb hb0 hu hpos hsum p.2

end SpinGlasses
