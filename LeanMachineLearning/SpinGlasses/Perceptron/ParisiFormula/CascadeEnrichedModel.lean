/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EnrichedGhirlandaGuerra
public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.TruncatedCascadeWeight
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EnrichedMeanLogPartition

/-!
# Cascade-averaged finite-leaf enriched model

This file connects the deterministic-weight finite-leaf enriched model (`EnrichedModel.lean`) with
a depth-`r` Ruelle probability cascade (`cascadeLaw(ζ)`). For a finite nonempty subset of leaves
`L ⊆ Fin r → ℕ`, we use the cascade weights restricted and renormalized to `L`
(`truncatedCascadeWeight`, in `RuelleCascade/TruncatedCascadeWeight.lean`), and average the
enriched log-partition function over `cascadeLaw(ζ)` (`cascadeTruncatedMeanLogPartition`).

## Main declarations

* `SpinGlasses.abs_enrichedMeanLogPartition_le_of_prob`: uniform bound on
  `|enrichedMeanLogPartition|` over any probability weight vector `w`.
* `SpinGlasses.cascadeTruncatedMeanLogPartition`: the cascade-averaged finite-leaf enriched mean
  log-partition function.
* `SpinGlasses.cascadeTruncatedMeanLogPartition_zero_eq_poisson_patternFreeEnergy`: at `h = 0`,
  `u = 0`, it equals the expected Poissonized perceptron free energy.
* `SpinGlasses.abs_cascadeTruncatedMeanLogPartition_sub_t_le`,
  `SpinGlasses.abs_cascadeTruncatedMeanLogPartition_sub_hu_le`,
  `SpinGlasses.cascadeTruncatedMeanLogPartition_mem_Icc_of_perturbation`: continuity in `(t, h, u)`
  and perturbation bounds inherited from `EnrichedModel.lean`.

The case `t = 0`, `u = 0` is in `ZeroTimeTruncation.lean`, the derivatives (Lemma 5.3) are in
`CascadeEnrichedDerivatives.lean`, and the comparison functional is in
`CascadeComparisonFunctional.lean`.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 5.1–5.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Function Filter Topology
open scoped Matrix NNReal ENNReal

namespace SpinGlasses

section CascadeAveragedModel

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ρ : Measure 𝒳} [IsProbabilityMeasure ρ]

/-- **Uniform bound on `|enrichedMeanLogPartition|`** for any probability weights `w : L → ℝ`:
`|𝔼 L_N(t, h, u)| ≤ C N t + (3/2) N h_r + 2 K² ∑ b²`. -/
theorem abs_enrichedMeanLogPartition_le_of_prob {r N : ℕ} {V : Type*} [DecidableEq V]
    (hN : N ≠ 0) {L : Finset (Fin r → V)} [Nonempty L]
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    {w : (Fin N → ℤˣ) × L → ℝ} (hw : ∀ x, 0 < w x) (hwsum : ∑ x, w x = 1)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    {t : ℝ} (ht : 0 ≤ t) :
    |enrichedMeanLogPartition (N := N) ρ f w b t h u| ≤
      (C : ℝ) * N * t + (3 / 2 : ℝ) * N * h (Fin.last r) + 2 * K ^ 2 * ∑' p, b p ^ 2 := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hu (0, 0))
  have h00 : enrichedMeanLogPartition (N := N) ρ f w b 0 0 0 = 0 := by
    rw [enrichedMeanLogPartition_zero_eq_poisson_patternFreeEnergy hw fun _ => rfl]
    have hs : ∑ σ, ∑ γ, w (σ, γ) = 1 := by rw [← Fintype.sum_prod_type, hwsum]
    simp only [mul_zero, Real.toNNReal_zero, TauCeti.Probability.poissonMeasure_zero,
      integral_dirac, Finset.univ_eq_empty, Finset.sum_empty, Real.exp_zero, mul_one, hs,
      Real.log_one, integral_zero]
  have h1 := abs_enrichedMeanLogPartition_sub_t_le (ρ := ρ) hN hf hC w h0 hm hb hb0 hu ht le_rfl
  rw [sub_zero, abs_of_nonneg ht] at h1
  have h2 := abs_enrichedMeanLogPartition_sub_hu_le (ρ := ρ) hN hf hC w h0 hm (h₂ := 0) (le_refl 0)
    monotone_const hb hb0 hu (fun _ => by simpa using hK0 : ∀ p, |(0 : ℕ × ℕ → ℝ) p| ≤ K)
    (δh := h (Fin.last r)) (fun i => by
      simp only [Pi.zero_apply, sub_zero, abs_of_nonneg (h0.trans (hm (Fin.zero_le i)))]
      exact hm (Fin.le_last i))
    (δu := K) (fun p => by simpa using hu p) 0
  rw [h00, sub_zero] at h2
  have htri := abs_sub_le (enrichedMeanLogPartition (N := N) ρ f w b t h u)
    (enrichedMeanLogPartition (N := N) ρ f w b 0 h u) 0
  simp only [sub_zero] at htri
  rw [mul_assoc 2 K K, ← sq] at h2
  linarith [htri, h1, h2]

/-- The weights `m₀ σ * v γ` of the pairs `(σ, γ)`: the weights `m₀` of the spin configurations and
the weights of the cascade `u`, restricted to the leaf set `L` and normalized. -/
scoped notation "configWeight[" m₀ ", " L ", " u "]" =>
  fun x : (Fin _ → ℤˣ) × _ => m₀ (Prod.fst x) * truncatedCascadeWeight L u (Prod.snd x)

/-- If the spin weights `m₀` are positive with the sum `1`, and all weights of the cascade are
positive, then the weights of the pairs are positive with the sum `1`. -/
theorem configWeight_pos_and_sum_eq_one {r N : ℕ} {L : Finset (Fin r → ℕ)} [Nonempty L]
    {m₀ : (Fin N → ℤˣ) → ℝ} (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1)
    {u : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞} (hpos : ∀ α : Fin r → ℕ, 0 < cascadeWeight(r, u; α)) :
    (∀ x, 0 < configWeight[m₀, L, u] x) ∧ ∑ x, configWeight[m₀, L, u] x = 1 := by
  refine ⟨fun x => mul_pos (hm₀.1 _) (truncatedCascadeWeight_pos hpos _), ?_⟩
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum, sum_truncatedCascadeWeight, mul_one, hm₀.2]

/-- The uniform weights `2⁻ᴺ` of the spin configurations are positive with the sum `1`. -/
theorem uniform_pos_and_sum_eq_one {N : ℕ} :
    (∀ _ : Fin N → ℤˣ, (0 : ℝ) < (2 ^ N)⁻¹) ∧ ∑ _ : Fin N → ℤˣ, ((2 : ℝ) ^ N)⁻¹ = 1 :=
  ⟨fun _ => by positivity, by simp⟩

/-- The weights of the pairs are measurable functions of the cascade. -/
theorem measurable_configWeight {r N : ℕ} (m₀ : (Fin N → ℤˣ) → ℝ) (L : Finset (Fin r → ℕ))
    (x : (Fin N → ℤˣ) × L) :
    Measurable fun u : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞ => configWeight[m₀, L, u] x :=
  (measurable_truncatedCascadeWeight L x.2).const_mul _

/-- **Mean of the truncated cascade enriched log-partition function**, averaged over the cascade
weights `u_c ~ cascadeLaw(ζ)`. -/
noncomputable def cascadeTruncatedMeanLogPartition {𝒳 : Type*} [MeasurableSpace 𝒳]
    (ρ : Measure 𝒳) {r N : ℕ} (ζ : ℕ → ℝ)
    (L : Finset (Fin r → ℕ)) (f : (Fin N → ℤˣ) → 𝒳 → ℝ) (m₀ : (Fin N → ℤˣ) → ℝ)
    (b : ℕ × ℕ → ℝ) (t : ℝ) (h : Fin (r + 1) → ℝ) (u : ℕ × ℕ → ℝ) : ℝ :=
  ∫ u_c, enrichedMeanLogPartition (N := N) ρ f configWeight[m₀, L, u_c] b t h u
    ∂cascadeLaw(ζ)

theorem measurable_enrichedMeanLogPartition_truncatedCascadeWeight {r N : ℕ}
    (L : Finset (Fin r → ℕ)) {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ))
    (m₀ : (Fin N → ℤˣ) → ℝ) (b : ℕ × ℕ → ℝ) (t : ℝ) (h : Fin (r + 1) → ℝ) (u : ℕ × ℕ → ℝ) :
    Measurable fun u_c : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞ =>
      enrichedMeanLogPartition (N := N) ρ f configWeight[m₀, L, u_c] b t h u := by
  exact (stronglyMeasurable_integral_enrichedLogPartition_uncurry (N := N) (ρ := ρ) hf
    (measurable_configWeight m₀ L) h b u).integral_prod_right'.measurable

theorem integrable_enrichedMeanLogPartition_truncatedCascadeWeight {r N : ℕ}
    (hN : N ≠ 0) {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) {L : Finset (Fin r → ℕ)} [Nonempty L]
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun u_c =>
        enrichedMeanLogPartition (N := N) ρ f configWeight[m₀, L, u_c] b t h u)
      cascadeLaw(ζ) := by
  refine Integrable.of_bound
    (measurable_enrichedMeanLogPartition_truncatedCascadeWeight L hf m₀ b t h
      u).aestronglyMeasurable
    ((C : ℝ) * N * t + (3 / 2 : ℝ) * N * h (Fin.last r) + 2 * K ^ 2 * ∑' p, b p ^ 2) ?_
  filter_upwards [ae_cascadeLaw_cascadeWeight_pos_and_hasSum hζ0 hζ1 hmono]
    with u_c ⟨hpos, _⟩
  rw [Real.norm_eq_abs]
  exact abs_enrichedMeanLogPartition_le_of_prob hN hf hC
    (configWeight_pos_and_sum_eq_one hm₀ hpos).1
    (configWeight_pos_and_sum_eq_one hm₀ hpos).2 h0 hm hb hb0 hu ht

/-- **At `h = 0` and `u = 0`, `cascadeTruncatedMeanLogPartition` is the Poissonized free energy**
with the spin weights `m₀`, for any `L` and `ζ`. -/
theorem cascadeTruncatedMeanLogPartition_zero_eq_poisson_patternFreeEnergy {r N : ℕ}
    {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) {L : Finset (Fin r → ℕ)} [Nonempty L]
    (f : (Fin N → ℤˣ) → 𝒳 → ℝ) {m₀ : (Fin N → ℤˣ) → ℝ} (hm₀ : ∀ σ, 0 < m₀ σ) (b : ℕ × ℕ → ℝ)
    (t : ℝ) :
    cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f m₀ b t 0 0 =
      ∫ n, ∫ x, Real.log (∑ σ, m₀ σ * Real.exp (∑ a : Fin n, f σ (x a))) ∂patternSeqLaw[ρ]
        ∂poissonMeasure (N * t).toNNReal := by
  have hae : (fun u_c => enrichedMeanLogPartition (N := N) ρ f configWeight[m₀, L, u_c] b t 0 0)
      =ᵐ[cascadeLaw(ζ)] fun _ => ∫ n, ∫ x, Real.log (∑ σ, m₀ σ * Real.exp (∑ a : Fin n, f σ (x a)))
        ∂patternSeqLaw[ρ] ∂poissonMeasure (N * t).toNNReal := by
    filter_upwards [ae_cascadeLaw_cascadeWeight_pos_and_hasSum hζ0 hζ1 hmono] with u_c ⟨hpos, _⟩
    exact enrichedMeanLogPartition_zero_eq_poisson_patternFreeEnergy
      (fun x => mul_pos (hm₀ _) (truncatedCascadeWeight_pos hpos _))
      (fun σ => by simp only [← Finset.mul_sum, sum_truncatedCascadeWeight, mul_one]) b t
  rw [cascadeTruncatedMeanLogPartition, integral_congr_ae hae]
  simp

/-- **Lipschitz dependence of `cascadeTruncatedMeanLogPartition` on `t ≥ 0`.** -/
theorem abs_cascadeTruncatedMeanLogPartition_sub_t_le {r N : ℕ} (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {L : Finset (Fin r → ℕ)} [Nonempty L] {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ))
    {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    |cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f m₀ b t₁ h u -
      cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f m₀ b t₂ h u| ≤ (C : ℝ) * N * |t₁ - t₂| := by
  simp only [cascadeTruncatedMeanLogPartition]
  rw [← integral_sub
    (integrable_enrichedMeanLogPartition_truncatedCascadeWeight hN hζ0 hζ1 hmono hf hC hm₀ h0 hm hb
      hb0 hu ht₁)
    (integrable_enrichedMeanLogPartition_truncatedCascadeWeight hN hζ0 hζ1 hmono hf hC hm₀ h0 hm hb
      hb0 hu ht₂)]
  refine (abs_integral_le_integral_abs).trans ?_
  have hle : ∀ u_c, |enrichedMeanLogPartition (N := N) ρ f configWeight[m₀, L, u_c] b t₁ h u -
      enrichedMeanLogPartition (N := N) ρ f configWeight[m₀, L, u_c] b t₂ h u| ≤
      (C : ℝ) * N * |t₁ - t₂| := fun u_c =>
    abs_enrichedMeanLogPartition_sub_t_le hN hf hC configWeight[m₀, L, u_c] h0 hm hb hb0 hu
      ht₁ ht₂
  refine (integral_mono
    ((integrable_enrichedMeanLogPartition_truncatedCascadeWeight hN hζ0 hζ1 hmono hf hC hm₀ h0 hm hb
      hb0 hu ht₁).sub
      (integrable_enrichedMeanLogPartition_truncatedCascadeWeight hN hζ0 hζ1 hmono hf hC hm₀ h0 hm
        hb hb0 hu ht₂)).abs
    (integrable_const _) hle).trans_eq ?_
  simp

/-- **Joint Lipschitz dependence of `cascadeTruncatedMeanLogPartition` on `(h, u)`.** -/
theorem abs_cascadeTruncatedMeanLogPartition_sub_hu_le {r N : ℕ} (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {L : Finset (Fin r → ℕ)} [Nonempty L] {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ))
    {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1) {h₁ h₂ : Fin (r + 1) → ℝ} (h₁0 : 0 ≤ h₁ 0)
    (hm₁ : Monotone h₁) (h₂0 : 0 ≤ h₂ 0) (hm₂ : Monotone h₂) {b u₁ u₂ : ℕ × ℕ → ℝ} (hb : Summable b)
    (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu₁ : ∀ p, |u₁ p| ≤ K) (hu₂ : ∀ p, |u₂ p| ≤ K) {δh δu : ℝ}
    (hδh : ∀ i : Fin (r + 1), |h₁ i - h₂ i| ≤ δh) (hδu : ∀ p : ℕ × ℕ, |u₁ p - u₂ p| ≤ δu) {t : ℝ}
    (ht : 0 ≤ t) :
    |cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f m₀ b t h₁ u₁ -
      cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f m₀ b t h₂ u₂| ≤
      (3 / 2 : ℝ) * N * δh + 2 * K * δu * ∑' p, b p ^ 2 := by
  simp only [cascadeTruncatedMeanLogPartition]
  rw [← integral_sub
    (integrable_enrichedMeanLogPartition_truncatedCascadeWeight hN hζ0 hζ1 hmono hf hC hm₀ h₁0 hm₁
      hb hb0 hu₁ ht)
    (integrable_enrichedMeanLogPartition_truncatedCascadeWeight hN hζ0 hζ1 hmono hf hC hm₀ h₂0 hm₂
      hb hb0 hu₂ ht)]
  refine (abs_integral_le_integral_abs).trans ?_
  have hle : ∀ u_c,
      |enrichedMeanLogPartition (N := N) ρ f configWeight[m₀, L, u_c] b t h₁ u₁ -
      enrichedMeanLogPartition (N := N) ρ f configWeight[m₀, L, u_c] b t h₂ u₂| ≤
      (3 / 2 : ℝ) * N * δh + 2 * K * δu * ∑' p, b p ^ 2 := fun u_c =>
    abs_enrichedMeanLogPartition_sub_hu_le hN hf hC configWeight[m₀, L, u_c] h₁0 hm₁ h₂0 hm₂
      hb hb0 hu₁ hu₂ hδh hδu t
  refine (integral_mono
    ((integrable_enrichedMeanLogPartition_truncatedCascadeWeight hN hζ0 hζ1 hmono hf hC hm₀ h₁0 hm₁
      hb hb0 hu₁ ht).sub
      (integrable_enrichedMeanLogPartition_truncatedCascadeWeight hN hζ0 hζ1 hmono hf hC hm₀ h₂0 hm₂
        hb hb0 hu₂ ht)).abs
    (integrable_const _) hle).trans_eq ?_
  simp

/-- **Perturbation bound for `cascadeTruncatedMeanLogPartition`.** -/
theorem cascadeTruncatedMeanLogPartition_mem_Icc_of_perturbation {r N : ℕ} (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {L : Finset (Fin r → ℕ)} [Nonempty L] {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ))
    {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K) {t : ℝ}
    (ht : 0 ≤ t) :
    cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f m₀ b t h u ∈
      Set.Icc (cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f m₀ b t h 0)
        (cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f m₀ b t h 0 +
          (K ^ 2 * ∑' p, b p ^ 2) / 2) := by
  have hi_u := integrable_enrichedMeanLogPartition_truncatedCascadeWeight (ρ := ρ) (L := L) hN hζ0
    hζ1 hmono hf hC hm₀ h0 hm hb hb0 hu ht
  have hi_0 := integrable_enrichedMeanLogPartition_truncatedCascadeWeight (ρ := ρ) (L := L) hN hζ0
    hζ1 hmono hf hC hm₀ h0 hm hb hb0 (u := 0) (K := 0) (fun _ => by simp) ht
  constructor
  · exact integral_mono hi_0 hi_u fun u_c =>
      (enrichedMeanLogPartition_mem_Icc_of_perturbation hN hf hC configWeight[m₀, L, u_c] h0
        hm hb hb0 hu t).1
  · calc cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f m₀ b t h u
        ≤ ∫ u_c, (enrichedMeanLogPartition (N := N) ρ f configWeight[m₀, L, u_c] b t h 0 +
            (K ^ 2 * ∑' p, b p ^ 2) / 2) ∂cascadeLaw(ζ) :=
          integral_mono hi_u (hi_0.add (integrable_const _)) fun u_c =>
            (enrichedMeanLogPartition_mem_Icc_of_perturbation hN hf hC
              configWeight[m₀, L, u_c] h0 hm hb hb0 hu t).2
      _ = cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f m₀ b t h 0 +
            (K ^ 2 * ∑' p, b p ^ 2) / 2 := by
          rw [integral_add hi_0 (integrable_const _), integral_const, probReal_univ, one_smul]
          rfl

end CascadeAveragedModel

end SpinGlasses
