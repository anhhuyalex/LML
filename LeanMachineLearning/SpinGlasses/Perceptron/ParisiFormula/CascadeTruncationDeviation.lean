/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MeanAbsoluteDeviation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.CascadeTruncationLimit
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FullTreeDisorder
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogTsum
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Moments
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FullTreeLeafWeights

/-!
# Convergence of the deviation of the finite-leaf log-partition function

As the finite leaf set `L ⊆ Fin r → ℕ` increases to the whole tree, the mean absolute deviation of
the log-partition function of the finite-leaf enriched model converges to its value for the full
cascade. The mean is taken over the Gaussian disorder, the patterns and their Poisson number, for
fixed cascade weights.

* `SpinGlasses.tendsto_integral_abs_enrichedLogPartition_sub_const`: for a fixed number of patterns,
  the mean distance to any convergent sequence of constants converges;
* `SpinGlasses.tendsto_integral_abs_enrichedLogPartition_sub_mean`: the convergence of the deviation
  from the mean, with a Poisson number of patterns.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 5.1–5.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Function Filter Topology
open scoped Matrix NNReal ENNReal

namespace SpinGlasses

variable {r N : ℕ}
  {𝒳 : Type*} [MeasurableSpace 𝒳] {ρ : Measure 𝒳} [IsProbabilityMeasure ρ]

/-- **Convergence of the mean distance to a constant** for fixed cascade weights and a fixed number
`n` of patterns: if `c L → d`, then `𝔼 |L_{N, L}(n) - c L| → 𝔼 |L_N(n) - d|`. -/
theorem tendsto_integral_abs_enrichedLogPartition_sub_const
    (hN : N ≠ 0) {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0}
    (hC : ∀ σ y, |f σ y| ≤ C) {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    {u_c : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞} (hpos : ∀ α : Fin r → ℕ, 0 < cascadeWeight(r, u_c; α))
    (hsum : HasSum (fun α : Fin r → ℕ => cascadeWeight(r, u_c; α)) 1) (n : ℕ)
    {c : Finset (Fin r → ℕ) → ℝ} {d : ℝ} (hc : Tendsto c atTop (𝓝 d)) :
    Tendsto (fun L : Finset (Fin r → ℕ) =>
        ∫ ω, |enrichedLogPartition f configWeight[m₀, L, u_c] h b u n ω - c L|
        ∂enrichedLaw[N, L, ρ])
      atTop (𝓝 (∫ ω, |Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
        ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f m₀ h b u n ω (σ, α))) - d|
        ∂fullEnrichedLaw[r, N, ρ])) := by
  obtain ⟨hint, hsumm, hlog0⟩ :=
    integrable_fullCascade_leafWeights (ρ := ρ) hN hf hC hm₀ h0 hm hb hb0 hu hpos hsum n
  have hnn := fun α => ae_of_all fullEnrichedLaw[r, N, ρ] fun ω => mul_nonneg (hpos α).le
    (Finset.sum_nonneg fun (σ : Fin N → ℤˣ) (_ : σ ∈ Finset.univ) =>
      (Real.exp_pos (fullLeafEnergy f m₀ h b u n ω (σ, α))).le)
  have hpos0 := ae_of_all fullEnrichedLaw[r, N, ρ] fun ω => mul_pos (hpos fun _ => 0)
    (Finset.sum_pos (fun (σ : Fin N → ℤˣ) _ =>
      Real.exp_pos (fullLeafEnergy f m₀ h b u n ω (σ, fun _ => 0))) Finset.univ_nonempty)
  have hlogS := hsum.log one_ne_zero
  rw [Real.log_one] at hlogS
  have hmem := eventually_finset_mem_atTop (fun _ : Fin r => (0 : ℕ))
  have hlim := tendsto_integral_norm_sub_of_tendsto
    (hmem.mono fun L hL => integrable_log_sum_of_mem (fun α _ => hnn α) (fun α _ => hint α) hL
      hpos0 hlog0)
    (integrable_log_tsum_and_tendsto_integral_log_sum hnn hint hsumm hpos0 hlog0).1
    (tendsto_integral_abs_log_sum_sub_log_tsum hnn hint hsumm hpos0 hlog0) (hc.add hlogS)
  rw [add_zero] at hlim
  refine hlim.congr' (hmem.mono fun L hL => ?_)
  have hLne : Nonempty L := ⟨⟨fun _ => 0, hL⟩⟩
  have hi := integrable_enrichedLogPartition (ρ := ρ) hN hf hC configWeight[m₀, L, u_c]
    h0 hm hb hb0 hu n
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun ω => ?_))
    ((measurePreserving_restrictDisorder_prod L patternSeqLaw[ρ]
      ).integral_comp_of_aestronglyMeasurable (hi.sub (integrable_const (c L))).abs.1)
  simp only [Real.norm_eq_abs, enrichedLogPartition_restrict_truncatedCascadeWeight
    f hm₀.1 h b u hpos ⟨_, hL⟩, sub_sub, add_comm (c L)]

/-- **A bound for the deviation from the Poisson mean that is linear in the number of patterns** and
does not depend on the set of leaves. -/
theorem integral_abs_enrichedLogPartition_sub_enrichedMeanLogPartition_le
    (hN : N ≠ 0) {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0}
    (hC : ∀ σ y, |f σ y| ≤ C) {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K) (t : ℝ)
    {L : Finset (Fin r → ℕ)} [Nonempty L] {u_c : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞}
    (hpos : ∀ α : Fin r → ℕ, 0 < cascadeWeight(r, u_c; α)) (n : ℕ) :
    ∫ ω, |enrichedLogPartition f configWeight[m₀, L, u_c] h b u n ω -
        enrichedMeanLogPartition (N := N) ρ f configWeight[m₀, L, u_c] b t h u|
        ∂enrichedLaw[N, L, ρ] ≤
      (√(N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2) + 2 * ((C : ℝ) * ((N * t).toNNReal : ℝ) +
        (3 / 2 : ℝ) * N * h (Fin.last r) + 2 * K ^ 2 * ∑' p, b p ^ 2)) + 3 * (C : ℝ) * n := by
  have hi := integrable_enrichedLogPartition (ρ := ρ) hN hf hC configWeight[m₀, L, u_c]
    h0 hm hb hb0 hu n
  have hlin := abs_integral_enrichedLogPartition_truncated_le (ρ := ρ) (L := L) hN hf hC hm₀ h0 hm
    hb
    hb0 hu hpos
  have hPo := norm_integral_poissonMeasure_le_of_norm_le
    (fun m => (Real.norm_eq_abs _).trans_le (hlin m)) (N * t).toNNReal
  have hdev := integral_abs_enrichedLogPartition_sub_integral_le (ρ := ρ) hN hf hC
    configWeight[m₀, L, u_c] h0 hm hb hb0 hu n
  have hc := integral_norm_sub_le_add_norm_sub (hi.sub (integrable_const
    (∫ ω, enrichedLogPartition f configWeight[m₀, L, u_c] h b u n ω ∂enrichedLaw[N, L, ρ])))
    (enrichedMeanLogPartition (N := N) ρ f configWeight[m₀, L, u_c] b t h u)
  have htri := norm_sub_le
    (∫ ω, enrichedLogPartition f configWeight[m₀, L, u_c] h b u n ω ∂enrichedLaw[N, L, ρ])
    (enrichedMeanLogPartition (N := N) ρ f configWeight[m₀, L, u_c] b t h u)
  have hC0 : 0 ≤ (C : ℝ) * ((N * t).toNNReal : ℝ) := by positivity
  rw [enrichedMeanLogPartition] at hc htri ⊢
  simp only [Real.norm_eq_abs] at hc htri hPo
  linarith only [hc, htri, hPo, hdev, hlin n, hC0]

/-- **Convergence of the `L¹` deviation of `enrichedLogPartition` at fixed `u_c` and `t`** as
`L → atTop` in `Finset (Fin r → ℕ)`:
`𝔼_{n, ω} |L_{N, L}(n, ω) - 𝔼_{n, ω} L_{N, L}| → 𝔼_{n, ω} |L_N(n, ω) - 𝔼_{n, ω} L_N|`. -/
theorem tendsto_integral_abs_enrichedLogPartition_sub_mean
    (hN : N ≠ 0) {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0}
    (hC : ∀ σ y, |f σ y| ≤ C) {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K) (t : ℝ)
    {u_c : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞} (hpos : ∀ α : Fin r → ℕ, 0 < cascadeWeight(r, u_c; α))
    (hsum : HasSum (fun α : Fin r → ℕ => cascadeWeight(r, u_c; α)) 1) :
    Tendsto (fun L : Finset (Fin r → ℕ) =>
        ∫ n : ℕ, ∫ ω,
          |enrichedLogPartition f configWeight[m₀, L, u_c] h b u n ω -
            enrichedMeanLogPartition (N := N) ρ f configWeight[m₀, L, u_c] b t h u|
          ∂enrichedLaw[N, L, ρ] ∂poissonMeasure ((N * t).toNNReal))
      atTop (𝓝 (∫ n : ℕ, ∫ ω,
          |Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
            ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f m₀ h b u n ω (σ, α))) -
          (∫ n : ℕ, ∫ ω, Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
            ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f m₀ h b u n ω (σ, α)))
            ∂fullEnrichedLaw[r, N, ρ] ∂poissonMeasure (N * t).toNNReal)|
        ∂fullEnrichedLaw[r, N, ρ] ∂poissonMeasure ((N * t).toNNReal))) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun n : ℕ => (√(N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2) +
      2 * ((C : ℝ) * ((N * t).toNNReal : ℝ) + (3 / 2 : ℝ) * N * h (Fin.last r) +
        2 * K ^ 2 * ∑' p, b p ^ 2)) + 3 * (C : ℝ) * n)
    (Eventually.of_forall fun _ => .of_discrete) ?_
    ((integrable_const _).add
      ((TauCeti.Probability.integrable_natCast_poissonMeasure _).const_mul _))
    (ae_of_all _ fun n => tendsto_integral_abs_enrichedLogPartition_sub_const hN hf hC hm₀ h0 hm hb
      hb0
      hu hpos hsum n (tendsto_enrichedMeanLogPartition_truncatedCascadeWeight hN hf hC hm₀ h0 hm hb
        hb0
        hu t hpos hsum))
  filter_upwards [eventually_finset_mem_atTop (fun _ : Fin r => (0 : ℕ))] with L hL
  have : Nonempty L := ⟨⟨fun _ => 0, hL⟩⟩
  refine ae_of_all _ fun n => ?_
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  exact integral_abs_enrichedLogPartition_sub_enrichedMeanLogPartition_le hN hf hC hm₀ h0 hm hb hb0
    hu t
    hpos n

end SpinGlasses
