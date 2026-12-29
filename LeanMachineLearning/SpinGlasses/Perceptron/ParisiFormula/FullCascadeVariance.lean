/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.TripleProduct
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ProdBound
import LeanMachineLearning.ForMathlib.Probability.Moments.EVarianceLowerSemicontinuity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.CascadeTruncationLimit
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FullCascadeInvariance
import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.CascadeTotalMass
import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.ParisiRecursion
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FullTreeLeafWeights

/-!
# Variance of the full-cascade log-partition function (Lemma 5.2)

The full-cascade enriched model of OpenAI (2026), Section 5.1, has the log-partition function
`log ∑ α, w_α ∑ σ, exp (fullLeafEnergy … (σ, α))`, where `w` are the weights of a Ruelle cascade.
This file bounds its variance over all the disorder: the cascade, the Poisson number of patterns,
the Gaussian fields and perturbations, and the patterns.

* `SpinGlasses.memLp_two_and_variance_log_sum_mul_sum_exp_fullLeafEnergy_le`: the bound
  `N h_r + K² ∑ b² + 2 C² r_Po` for a finite leaf set, on the full-tree disorder;
* `SpinGlasses.memLp_two_and_variance_log_tsum_mul_sum_exp_fullLeafEnergy_le`: the same bound for
  positive summable weights on all leaves, by the lower semicontinuity of the variance, and
  `SpinGlasses.memLp_two_and_variance_log_tsum_fullLeafEnergy_le` for the weights of a cascade;
* `SpinGlasses.abs_integral_log_tsum_fullLeafEnergy_le` and
  `SpinGlasses.memLp_two_cascade_log_tsum_fullLeafEnergy`: the mean at a fixed cascade realization
  is bounded uniformly, so the log-partition function is square integrable over all the disorder;
* `SpinGlasses.memLp_two_and_variance_log_tsum_fullLeafEnergy_assemble_le`: with the root data
  (pattern count, root mark, patterns) fixed, the variance over the cascade and the marks of the
  other vertices is at most `4 Var[log ∑ α, ∏ i, u_i(α)]`, by the invariance of the cascade
  (`memLp_two_and_variance_log_tsum_cascade_mul_le`);
* `SpinGlasses.variance_integral_log_tsum_fullLeafEnergy_le`: the variance, over the cascade, of
  the mean at a fixed cascade realization has the same bound;
* `SpinGlasses.memLp_two_and_variance_cascade_log_tsum_fullLeafEnergy_le`: Lemma 5.2 over all the
  disorder, by the law of total variance;
* `SpinGlasses.integral_abs_integral_log_tsum_fullLeafEnergy_sub_le`: the `L¹` form of the cascade
  bound, `𝔼 |m - 𝔼 m| ≤ 2 √(Var log W)` for the mean `m` at a fixed cascade realization.

The model with the cascade weights truncated to a finite leaf set is in
`CascadeJointDeviation.lean`.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Lemma 5.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Function Filter Topology
open scoped Matrix NNReal ENNReal

namespace SpinGlasses

variable {r N : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳] {ρ : Measure 𝒳} [IsProbabilityMeasure ρ]

/-- **The finite-leaf variance bound on the full-tree disorder**: for positive weights `v` and a
finite nonempty leaf set `L`, the log-partition function `log ∑_{α ∈ L} v_α ∑_σ exp (…)` is square
integrable, with the variance bound `N h_r + K² ∑ b² + 2 C² r_Po` of the finite-leaf model
(`variance_enrichedLogPartition_poisson_le`). The restriction of the full-tree disorder to `L` has
the law of the disorder of the finite-leaf model. -/
theorem memLp_two_and_variance_log_sum_mul_sum_exp_fullLeafEnergy_le (hN : N ≠ 0)
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h) {b u : ℕ × ℕ → ℝ} (hb : Summable b)
    (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K) {v : (Fin r → ℕ) → ℝ} (hv : ∀ α, 0 < v α)
    (rPo : ℝ≥0) (L : Finset (Fin r → ℕ)) [Nonempty L] :
    MemLp (fun d : ℕ × ((FullFieldDisorder r N × FullPerturbDisorder r N) × (ℕ → 𝒳)) =>
        Real.log (∑ α ∈ L, v α * ∑ σ, Real.exp (fullLeafEnergy f m₀ h b u d.1 d.2 (σ, α))))
      2 ((poissonMeasure rPo).prod fullEnrichedLaw[r, N, ρ]) ∧
    Var[fun d : ℕ × ((FullFieldDisorder r N × FullPerturbDisorder r N) × (ℕ → 𝒳)) =>
        Real.log (∑ α ∈ L, v α * ∑ σ, Real.exp (fullLeafEnergy f m₀ h b u d.1 d.2 (σ, α)));
      (poissonMeasure rPo).prod fullEnrichedLaw[r, N, ρ]] ≤
      N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2 + 2 * (C : ℝ) ^ 2 * rPo := by
  have hmp := (MeasurePreserving.id (poissonMeasure rPo)).prod
    (measurePreserving_restrictDisorder_prod (N := N) L patternSeqLaw[ρ])
  have hmem := memLp_two_enrichedLogPartition_poisson (ρ := ρ) hN hf hC
    (fun x : (Fin N → ℤˣ) × L => m₀ x.1 * v x.2)
    h0 hm hb hb0 hu rPo
  have h1 := hmem.comp_measurePreserving hmp
  have h2 := hmp.variance_fun_comp hmem.aestronglyMeasurable.aemeasurable
  simp only [Function.comp_def, Prod.map_apply', id_eq,
    enrichedLogPartition_restrict f hm₀.1 (w := fun α : L => v α) (fun α => hv α)] at h1 h2
  simp only [← Finset.sum_coe_sort L]
  exact ⟨h1, h2.trans_le (variance_enrichedLogPartition_poisson_le hN hf hC _ h0 hm hb hb0 hu rPo)⟩

/-- **The variance at fixed leaf weights** (the general form of OpenAI 2026, Lemma 5.2, for a fixed
cascade): for positive summable weights `v` on the leaves of the full tree, the log-partition
function with a Poisson number of patterns is square integrable, with variance at most
`N h_r + K² ∑ b² + 2 C² r_Po`. The proof passes to the limit `L → ℕ^r` in the bound for finite leaf
sets, by the lower semicontinuity of the variance. -/
theorem memLp_two_and_variance_log_tsum_mul_sum_exp_fullLeafEnergy_le (hN : N ≠ 0)
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h) {b u : ℕ × ℕ → ℝ} (hb : Summable b)
    (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K) {v : (Fin r → ℕ) → ℝ} (hv : ∀ α, 0 < v α)
    (hvs : Summable v) (rPo : ℝ≥0) :
    MemLp (fun d : ℕ × ((FullFieldDisorder r N × FullPerturbDisorder r N) × (ℕ → 𝒳)) =>
        Real.log (∑' α, v α * ∑ σ, Real.exp (fullLeafEnergy f m₀ h b u d.1 d.2 (σ, α))))
      2 ((poissonMeasure rPo).prod fullEnrichedLaw[r, N, ρ]) ∧
    Var[fun d : ℕ × ((FullFieldDisorder r N × FullPerturbDisorder r N) × (ℕ → 𝒳)) =>
        Real.log (∑' α, v α * ∑ σ, Real.exp (fullLeafEnergy f m₀ h b u d.1 d.2 (σ, α)));
      (poissonMeasure rPo).prod fullEnrichedLaw[r, N, ρ]] ≤
      N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2 + 2 * (C : ℝ) ^ 2 * rPo := by
  refine memLp_two_and_variance_le_of_ae_tendsto (l := atTop)
    (X := fun (L : Finset (Fin r → ℕ)) d =>
      Real.log (∑ α ∈ L, v α * ∑ σ, Real.exp (fullLeafEnergy f m₀ h b u d.1 d.2 (σ, α)))) ?_ ?_
  · filter_upwards [eventually_finset_mem_atTop (fun _ => 0)] with L hL
    have : Nonempty L := ⟨⟨_, hL⟩⟩
    exact memLp_two_and_variance_log_sum_mul_sum_exp_fullLeafEnergy_le hN hf hC hm₀ h0 hm hb hb0 hu
      hv
      rPo L
  · refine Measure.ae_prod_of_forall_ae fun n => ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := patternSeqLaw[ρ])).ae
      (ae_forall_summable_mul_exp_fullLeafEnergy hN (fun σ y => (le_abs_self _).trans (hC σ y)) hm₀
        h0
        hm hb hb0 hu (fun α => (hv α).le) hvs)] with ω hω
    have hs : Summable fun α => v α * ∑ σ, Real.exp (fullLeafEnergy f m₀ h b u n ω (σ, α)) := by
      refine ((Equiv.prodComm (Fin r → ℕ) (Fin N → ℤˣ)).summable_iff.2 (hω n ω.2)).prod.congr
        fun α => ?_
      rw [tsum_fintype, Finset.mul_sum]
      rfl
    have hpos : ∀ α, 0 < v α * ∑ σ, Real.exp (fullLeafEnergy f m₀ h b u n ω (σ, α)) := fun α =>
      mul_pos (hv α) (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)
    exact (hs.hasSum : Tendsto _ _ _).log
      (hs.tsum_pos (fun α => (hpos α).le) (fun _ => 0) (hpos _)).ne'

/-- **Lemma 5.2 of OpenAI (2026), at a fixed cascade realization.** For cascade weights that are
positive and sum to `1`, the full-cascade log-partition function with a Poisson number of patterns
is square integrable, and its variance over the pattern count, the Gaussian disorder and the
patterns is at most `N h_r + K² ∑ b² + 2 C² r_Po`, the bound of the finite-leaf model
(`variance_enrichedLogPartition_poisson_le`). The proof passes to the limit `L → ℕ^r` in that bound,
by the lower semicontinuity of the variance under almost sure convergence; it holds for all positive
summable leaf weights (`memLp_two_and_variance_log_tsum_mul_sum_exp_fullLeafEnergy_le`). -/
theorem memLp_two_and_variance_log_tsum_fullLeafEnergy_le (hN : N ≠ 0) {f : (Fin N → ℤˣ) → 𝒳 → ℝ}
    (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1) {h : Fin (r + 1) → ℝ}
    (h0 : 0 ≤ h 0) (hm : Monotone h) {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    {K : ℝ} (hu : ∀ p, |u p| ≤ K) {u_c : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞}
    (hpos : ∀ α : Fin r → ℕ, 0 < cascadeWeight(r, u_c; α))
    (hsum : HasSum (fun α : Fin r → ℕ => cascadeWeight(r, u_c; α)) 1) (rPo : ℝ≥0) :
    MemLp (fun d : ℕ × ((FullFieldDisorder r N × FullPerturbDisorder r N) × (ℕ → 𝒳)) =>
        Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
          ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f m₀ h b u d.1 d.2 (σ, α))))
      2 ((poissonMeasure rPo).prod fullEnrichedLaw[r, N, ρ]) ∧
    Var[fun d : ℕ × ((FullFieldDisorder r N × FullPerturbDisorder r N) × (ℕ → 𝒳)) =>
        Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
          ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f m₀ h b u d.1 d.2 (σ, α)));
      (poissonMeasure rPo).prod fullEnrichedLaw[r, N, ρ]] ≤
      N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2 + 2 * (C : ℝ) ^ 2 * rPo :=
  memLp_two_and_variance_log_tsum_mul_sum_exp_fullLeafEnergy_le hN hf hC hm₀ h0 hm hb hb0 hu hpos
    hsum.summable rPo

/-- **The full-cascade mean log-partition function is bounded uniformly in the cascade
realization**, by the bound of the finite-leaf model (`abs_enrichedMeanLogPartition_le_of_prob`),
passed to the limit `L → ℕ^r`. -/
theorem abs_integral_log_tsum_fullLeafEnergy_le (hN : N ≠ 0) {f : (Fin N → ℤˣ) → 𝒳 → ℝ}
    (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1) {h : Fin (r + 1) → ℝ}
    (h0 : 0 ≤ h 0) (hm : Monotone h) {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    {K : ℝ} (hu : ∀ p, |u p| ≤ K) {u_c : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞}
    (hpos : ∀ α : Fin r → ℕ, 0 < cascadeWeight(r, u_c; α))
    (hsum : HasSum (fun α : Fin r → ℕ => cascadeWeight(r, u_c; α)) 1) {t : ℝ} (ht : 0 ≤ t) :
    |∫ d, Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
        ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f m₀ h b u d.1 d.2 (σ, α)))
      ∂(poissonMeasure (N * t).toNNReal).prod fullEnrichedLaw[r, N, ρ]| ≤
      (C : ℝ) * N * t + (3 / 2 : ℝ) * N * h (Fin.last r) + 2 * K ^ 2 * ∑' p, b p ^ 2 := by
  have hint := ((memLp_two_and_variance_log_tsum_fullLeafEnergy_le (ρ := ρ) hN hf hC hm₀ h0 hm hb
    hb0 hu
    hpos hsum (N * t).toNNReal).1.integrable one_le_two)
  rw [integral_prod _ hint]
  refine le_of_tendsto (tendsto_enrichedMeanLogPartition_truncatedCascadeWeight hN hf hC hm₀ h0 hm
    hb
    hb0 hu t hpos hsum).abs ?_
  filter_upwards [eventually_finset_mem_atTop (fun _ => 0)] with L hL
  have : Nonempty L := ⟨⟨fun _ => 0, hL⟩⟩
  exact abs_enrichedMeanLogPartition_le_of_prob hN hf hC
    (configWeight_pos_and_sum_eq_one hm₀ hpos).1
    (configWeight_pos_and_sum_eq_one hm₀ hpos).2 h0 hm hb hb0 hu ht

/-- **The full-cascade log-partition function is square integrable over the cascade, the pattern
count, the Gaussian disorder and the patterns jointly.** -/
theorem memLp_two_cascade_log_tsum_fullLeafEnergy (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h) {b u : ℕ × ℕ → ℝ} (hb : Summable b)
    (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun q : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) ×
        (ℕ × ((FullFieldDisorder r N × FullPerturbDisorder r N) × (ℕ → 𝒳))) =>
        Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, q.1; α) *
          ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f m₀ h b u q.2.1 q.2.2 (σ, α))))
      2 (cascadeLaw(ζ).prod ((poissonMeasure (N * t).toNNReal).prod fullEnrichedLaw[r, N, ρ])) := by
  have hE : ∀ α σ, Measurable fun d : ℕ × ((FullFieldDisorder r N × FullPerturbDisorder r N) ×
      (ℕ → 𝒳)) => fullLeafEnergy f m₀ h b u d.1 d.2 (σ, α) := fun α σ =>
    measurable_from_prod_countable_right fun n => measurable_fullLeafEnergy hf m₀ h b u n (σ, α)
  refine memLp_two_prod_of_ae_variance_le (Real.measurable_log.comp (Measurable.tsum fun α =>
    ((by fun_prop : Measurable fun u_c : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞ =>
      cascadeWeight(r, u_c; α)).comp measurable_fst).mul (Finset.measurable_sum _ fun σ _ =>
        Real.measurable_exp.comp ((hE α σ).comp measurable_snd)))).aestronglyMeasurable
    (V := N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2 + 2 * (C : ℝ) ^ 2 * (N * t).toNNReal)
    (B := (C : ℝ) * N * t + (3 / 2 : ℝ) * N * h (Fin.last r) + 2 * K ^ 2 * ∑' p, b p ^ 2)
    ((ae_cascadeLaw_cascadeWeight_pos_and_hasSum hζ0 hζ1 hmono).mono fun u_c ⟨hpos, hsum⟩ => ?_)
  obtain ⟨hmem, hvar⟩ := memLp_two_and_variance_log_tsum_fullLeafEnergy_le (ρ := ρ) hN hf hC hm₀ h0
    hm
    hb hb0 hu hpos hsum (N * t).toNNReal
  exact ⟨hmem, hvar, abs_integral_log_tsum_fullLeafEnergy_le hN hf hC hm₀ h0 hm hb hb0 hu hpos hsum
    ht⟩

/-- For almost every pattern count, root mark and pattern sequence, the leaf spin partition function
has a finite integral over the path marks. -/
theorem ae_lintegral_leafSpinPartition_lt_top_prod (hN : N ≠ 0) {f : (Fin N → ℤˣ) → 𝒳 → ℝ}
    (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1) {h : Fin (r + 1) → ℝ}
    (h0 : 0 ≤ h 0) (hm : Monotone h) {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    {K : ℝ} (hu : ∀ p, |u p| ≤ K) (κ : Measure ℕ) :
    ∀ᵐ z ∂κ.prod (vertexMarkLaw[N].prod patternSeqLaw[ρ]),
      ∫⁻ θ, leafSpinPartition f m₀ h b u z.1 z.2.1 z.2.2 θ
        ∂(Measure.pi fun _ : Fin r => vertexMarkLaw[N]) < ∞ := by
  refine Measure.ae_prod_of_forall_ae fun n => ?_
  have hmeas : Measurable fun q : VertexMark N × (ℕ → 𝒳) =>
      ∫⁻ θ, leafSpinPartition f m₀ h b u n q.1 q.2 θ
        ∂(Measure.pi fun _ : Fin r => vertexMarkLaw[N]) := by
    refine Measurable.lintegral_prod_right' (f := fun p : (VertexMark N × (ℕ → 𝒳)) ×
      (Fin r → VertexMark N) => leafSpinPartition f m₀ h b u n p.1.1 p.1.2 p.2) ?_
    simp only [leafSpinPartition]
    refine ENNReal.measurable_ofReal.comp
      (Finset.measurable_sum _ fun σ _ => Real.measurable_exp.comp ?_)
    exact (measurable_const.add ((measurable_pathRandomField_uncurry h b u σ).comp
      (measurable_fst.fst.prodMk measurable_snd))).add (by fun_prop)
  have hset := measurableSet_lt hmeas (measurable_const (a := (∞ : ℝ≥0∞)))
  rw [Measure.ae_prod_iff_ae_ae hset, Measure.ae_ae_comm hset]
  exact ae_of_all _ fun g => ae_lintegral_leafSpinPartition_lt_top hN hC hm₀ h0 hm hb hb0 hu n g

omit [MeasurableSpace 𝒳] in
/-- **The cascade part of Lemma 5.2 of OpenAI (2026).** Fix the pattern count `n`, the root mark
`η₀` and the patterns `g`, with the leaf spin partition function integrable over the path marks.
Over the cascade and the marks of the non-root vertices, the full-cascade log-partition function is
square integrable with variance at most `4 Var[log ∑ α, ∏ i, u_i(α)]`, a constant of the cascade
alone. This is `memLp_two_and_variance_log_tsum_cascade_mul_le` for the Parisi recursion of the
leaf spin partition function. -/
theorem memLp_two_and_variance_log_tsum_fullLeafEnergy_assemble_le {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    (f : (Fin N → ℤˣ) → 𝒳 → ℝ) (m₀ : (Fin N → ℤˣ) → ℝ) (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ)
    (n : ℕ) (η₀ : VertexMark N)
    (g : ℕ → 𝒳) (hfin : ∫⁻ θ, leafSpinPartition f m₀ h b u n η₀ g θ
      ∂(Measure.pi fun _ : Fin r => vertexMarkLaw[N]) < ∞) :
    MemLp (fun q : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) ×
        ((Σ l : ℕ, Fin l → ℕ) → ℕ → VertexMark N) =>
        Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, q.1; α) * ∑ σ : Fin N → ℤˣ,
          Real.exp (fullLeafEnergy f m₀ h b u n (assembleFullDisorder r N (η₀, q.2), g) (σ, α))))
      2 (cascadeLaw(ζ).prod labelLaw(fun _ => vertexMarkLaw[N])) ∧
    Var[fun q : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) ×
        ((Σ l : ℕ, Fin l → ℕ) → ℕ → VertexMark N) =>
        Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, q.1; α) * ∑ σ : Fin N → ℤˣ,
          Real.exp (fullLeafEnergy f m₀ h b u n (assembleFullDisorder r N (η₀, q.2), g) (σ, α)));
      cascadeLaw(ζ).prod labelLaw(fun _ => vertexMarkLaw[N])] ≤
      4 * Var[fun u_c => Real.log (∑' α : Fin r → ℕ, ∏ i, leafLabel u_c α i).toReal;
        cascadeLaw(ζ)] := by
  set Y := parisiRecursionENNReal ζ (fun _ => vertexMarkLaw[N])
    (leafSpinPartition f m₀ h b u n η₀ g)
  have hYself : ∀ θ, Y r θ = leafSpinPartition f m₀ h b u n η₀ g θ :=
    parisiRecursionENNReal_self _ _ _
  have hYr : Measurable (Y r) := by
    rw [funext hYself]; exact measurable_leafSpinPartition f m₀ h b u n η₀ g
  obtain ⟨hY0, hYtop⟩ := parisiRecursionENNReal_pos_and_lt_top (τ := fun _ => vertexMarkLaw[N])
    hζ0 (fun p hp => (hζ1 p hp).le) (measurable_leafSpinPartition f m₀ h b u n η₀ g)
    (leafSpinPartition_pos f m₀ h b u n η₀ g) hfin
  obtain ⟨hmem, hvar⟩ := memLp_two_and_variance_log_tsum_cascade_mul_le (u := Prod.fst)
    (η := Prod.snd) hζ0 hζ1 hmono hYr
    (fun l hl => ae_of_all _ fun θ => parisiRecursionENNReal_lt _ _ _ hl θ) hY0.ne' hYtop.ne
    (HasLaw.id (μ := cascadeLaw(ζ).prod labelLaw(fun _ => vertexMarkLaw[N])))
  have hae := (Measure.quasiMeasurePreserving_fst (μ := cascadeLaw(ζ))
    (ν := labelLaw(fun _ => vertexMarkLaw[N]))).ae
    (ae_cascade_pos_and_tsum_lt_top hζ0 hζ1 hmono (HasLaw.id (μ := cascadeLaw(ζ))))
  have heq : (fun q : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) ×
      ((Σ l : ℕ, Fin l → ℕ) → ℕ → VertexMark N) =>
      Real.log (∑' α : Fin r → ℕ, (∏ i, leafLabel q.1 α i) /
        (∑' β : Fin r → ℕ, ∏ i, leafLabel q.1 β i) * Y r (leafLabel q.2 α)).toReal)
      =ᵐ[cascadeLaw(ζ).prod labelLaw(fun _ => vertexMarkLaw[N])]
      fun q => Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, q.1; α) * ∑ σ : Fin N → ℤˣ,
        Real.exp (fullLeafEnergy f m₀ h b u n (assembleFullDisorder r N (η₀, q.2), g) (σ, α))) := by
    filter_upwards [hae] with q ⟨hq0, hqtop⟩
    have hS0 : ∑' β : Fin r → ℕ, ∏ i, leafLabel q.1 β i ≠ 0 := fun h0 =>
      hq0 (fun _ => 0) (tsum_eq_zero_iff.1 h0 _)
    congr 1
    rw [ENNReal.tsum_toReal_eq fun α => ENNReal.mul_ne_top (ENNReal.div_ne_top
      ((le_tsum (fun α => ∏ i, leafLabel q.1 α i) α).trans_lt hqtop).ne hS0)
      (by rw [hYself]; exact ENNReal.ofReal_ne_top)]
    refine tsum_congr fun α => ?_
    rw [ENNReal.toReal_mul, hYself, leafSpinPartition,
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)]
    simp only [fullLeafEnergy, fullRandomField_assembleFullDisorder]
  have hB : Measurable fun u_c : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞ =>
      Real.log (∑' α : Fin r → ℕ, ∏ i, leafLabel u_c α i).toReal := by fun_prop
  refine ⟨hmem.ae_eq heq, (variance_congr heq).symm.trans_le (hvar.trans_eq ?_)⟩
  rw [(measurePreserving_fst (μ := cascadeLaw(ζ))
    (ν := labelLaw(fun _ => vertexMarkLaw[N]))).variance_fun_comp hB.aemeasurable]

/-- **The disorder through the vertex marks, with the marks of the non-root vertices first**: the
map that assembles the full-tree disorder from the marks `e.1` of the non-root vertices and the root
data (a further variable, the root mark, the patterns) preserves the product measures. -/
theorem measurePreserving_assembleFullDisorder_prod {S T : Type*} [MeasurableSpace S]
    [MeasurableSpace T] (κ : Measure S) (μ : Measure T) [SFinite κ] [SFinite μ] :
    MeasurePreserving
      (fun e : ((Σ l : ℕ, Fin l → ℕ) → ℕ → VertexMark N) × (S × (VertexMark N × T)) =>
        (e.2.1, (assembleFullDisorder r N (e.2.2.1, e.1), e.2.2.2)))
      (labelLaw(fun _ => vertexMarkLaw[N]).prod (κ.prod (vertexMarkLaw[N].prod μ)))
      (κ.prod (fullDisorderLaw[r, N].prod μ)) :=
  ((MeasurePreserving.id κ).prod
    (((measurePreserving_assembleFullDisorder r N).prod (MeasurePreserving.id μ)).comp
      ((measurePreserving_prodAssoc _ _ _).symm.comp (measurePreserving_prodLeftComm
        labelLaw(fun _ => vertexMarkLaw[N]) vertexMarkLaw[N] μ)))).comp
    (measurePreserving_prodLeftComm _ _ _)

/-- **The cascade part of Lemma 5.2 of OpenAI (2026), averaged over the root data.** The variance,
over the cascade, of the full-cascade mean log-partition function is at most
`4 Var[log ∑ α, ∏ i, u_i(α)]`. The proof writes the disorder through the vertex marks
(`measurePreserving_assembleFullDisorder_prod`), moves the marks of the non-root vertices from the
mean to the variance
(`ProbabilityTheory.variance_integral_le_integral_variance_of_measurePreserving`), and applies
`memLp_two_and_variance_log_tsum_fullLeafEnergy_assemble_le` at almost every root datum. -/
theorem variance_integral_log_tsum_fullLeafEnergy_le (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h) {b u : ℕ × ℕ → ℝ} (hb : Summable b)
    (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K) {t : ℝ} (ht : 0 ≤ t) :
    Var[fun u_c => ∫ d, Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
        ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f m₀ h b u d.1 d.2 (σ, α)))
        ∂(poissonMeasure (N * t).toNNReal).prod fullEnrichedLaw[r, N, ρ]; cascadeLaw(ζ)] ≤
      4 * Var[fun u_c => Real.log (∑' α : Fin r → ℕ, ∏ i, leafLabel u_c α i).toReal;
        cascadeLaw(ζ)] := by
  have h1 := variance_integral_le_integral_variance_of_measurePreserving
    (measurePreserving_assembleFullDisorder_prod (r := r) (N := N) (poissonMeasure (N * t).toNNReal)
      patternSeqLaw[ρ])
    (memLp_two_cascade_log_tsum_fullLeafEnergy hN hζ0 hζ1 hmono hf hC hm₀ h0 hm hb hb0 hu ht)
  refine h1.trans ((integral_mono_of_nonneg (ae_of_all _ fun _ => variance_nonneg _ _)
    (integrable_const (4 * Var[fun u_c => Real.log (∑' α : Fin r → ℕ, ∏ i,
      leafLabel u_c α i).toReal; cascadeLaw(ζ)])) ?_).trans_eq (by simp))
  filter_upwards [ae_lintegral_leafSpinPartition_lt_top_prod hN hf hC hm₀ h0 hm hb hb0 hu
    (poissonMeasure (N * t).toNNReal)] with z hz
  exact (memLp_two_and_variance_log_tsum_fullLeafEnergy_assemble_le hζ0 hζ1 hmono f m₀ h b u z.1
    z.2.1 z.2.2 hz).2

/-- **Lemma 5.2 of OpenAI (2026), over all the disorder.** The full-cascade log-partition function
with a Poisson number of patterns is square integrable over the cascade, the pattern count, the
Gaussian disorder and the patterns, and its variance is at most the fixed-cascade bound
`N h_r + K² ∑ b² + 2 C² N t` plus `4 Var[log ∑ α, ∏ i, u_i(α)]`, a constant of the cascade. -/
theorem memLp_two_and_variance_cascade_log_tsum_fullLeafEnergy_le (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h) {b u : ℕ × ℕ → ℝ} (hb : Summable b)
    (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun q : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) ×
        (ℕ × ((FullFieldDisorder r N × FullPerturbDisorder r N) × (ℕ → 𝒳))) =>
        Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, q.1; α) *
          ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f m₀ h b u q.2.1 q.2.2 (σ, α))))
      2 (cascadeLaw(ζ).prod ((poissonMeasure (N * t).toNNReal).prod fullEnrichedLaw[r, N, ρ])) ∧
    Var[fun q : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) ×
        (ℕ × ((FullFieldDisorder r N × FullPerturbDisorder r N) × (ℕ → 𝒳))) =>
        Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, q.1; α) *
          ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f m₀ h b u q.2.1 q.2.2 (σ, α)));
      cascadeLaw(ζ).prod ((poissonMeasure (N * t).toNNReal).prod fullEnrichedLaw[r, N, ρ])] ≤
      N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2 + 2 * (C : ℝ) ^ 2 * (N * t).toNNReal +
        4 * Var[fun u_c => Real.log (∑' α : Fin r → ℕ, ∏ i, leafLabel u_c α i).toReal;
          cascadeLaw(ζ)] := by
  have hmem := memLp_two_cascade_log_tsum_fullLeafEnergy (ρ := ρ) hN hζ0 hζ1 hmono hf hC hm₀ h0 hm
    hb
      hb0 hu ht
  refine ⟨hmem, ?_⟩
  rw [variance_prod_eq hmem]
  refine add_le_add ?_ (variance_integral_log_tsum_fullLeafEnergy_le hN hζ0 hζ1 hmono hf hC hm₀ h0
    hm
    hb hb0 hu ht)
  exact (integral_mono_of_nonneg (ae_of_all _ fun _ => variance_nonneg _ _) (integrable_const _)
    ((ae_cascadeLaw_cascadeWeight_pos_and_hasSum hζ0 hζ1 hmono).mono fun u_c ⟨hpos, hsum⟩ =>
      (memLp_two_and_variance_log_tsum_fullLeafEnergy_le (ρ := ρ) hN hf hC hm₀ h0 hm hb hb0 hu hpos
        hsum
        _).2)).trans_eq (by simp)

/-- **Mean absolute deviation, over the cascade, of the mean at a fixed cascade realization**: the
`L¹` form of `variance_integral_log_tsum_fullLeafEnergy_le`, at most `2 √(Var log W)`. -/
theorem integral_abs_integral_log_tsum_fullLeafEnergy_sub_le (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h) {b u : ℕ × ℕ → ℝ} (hb : Summable b)
    (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K) {t : ℝ} (ht : 0 ≤ t) :
    ∫ u_c, |(∫ d, Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
          ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f m₀ h b u d.1 d.2 (σ, α)))
          ∂(poissonMeasure (N * t).toNNReal).prod fullEnrichedLaw[r, N, ρ]) -
        ∫ u_c', (∫ d, Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c'; α) *
          ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f m₀ h b u d.1 d.2 (σ, α)))
          ∂(poissonMeasure (N * t).toNNReal).prod fullEnrichedLaw[r, N, ρ]) ∂cascadeLaw(ζ)|
      ∂cascadeLaw(ζ) ≤
      2 * √(Var[fun u_c => Real.log (∑' α : Fin r → ℕ, ∏ i, leafLabel u_c α i).toReal;
        cascadeLaw(ζ)]) := by
  have hmem := (ae_memLp_two_and_memLp_two_integral_prod_right
    (memLp_two_cascade_log_tsum_fullLeafEnergy (ρ := ρ) hN hζ0 hζ1 hmono hf hC hm₀ h0 hm hb hb0 hu
      ht)).2
  refine (TauCeti.integral_abs_sub_integral_le_sqrt_variance hmem).trans ?_
  refine (Real.sqrt_le_sqrt (variance_integral_log_tsum_fullLeafEnergy_le hN hζ0 hζ1 hmono hf hC hm₀
    h0 hm hb hb0 hu ht)).trans_eq ?_
  rw [Real.sqrt_mul' _ (variance_nonneg _ _), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq zero_le_two]

end SpinGlasses
