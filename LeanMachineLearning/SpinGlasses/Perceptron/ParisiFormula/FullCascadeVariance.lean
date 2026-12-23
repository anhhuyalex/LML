/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.Order.BigOperators.MonomialBound
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanAbsoluteDeviation
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.TripleProduct
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ProdBound
public import LeanMachineLearning.ForMathlib.Probability.Moments.EVarianceLowerSemicontinuity
public import LeanMachineLearning.ForMathlib.Topology.MetricSpace.EventuallyUniformOnCompact
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FullCascadeInvariance

/-!
# Variance of the full-cascade log-partition function (Lemma 5.2)

The full-cascade enriched model of OpenAI (2026), Section 5.1, has the log-partition function
`log ∑ α, w_α ∑ σ, exp (fullLeafEnergy … (σ, α))`, where `w` are the weights of a Ruelle cascade.
This file bounds its variance over all the disorder: the cascade, the Poisson number of patterns,
the Gaussian fields and perturbations, and the patterns.

* `SpinGlasses.memLp_two_and_variance_log_tsum_fullLeafEnergy_le`: at a fixed cascade realization
  the variance is at most `N h_r + K² ∑ b² + 2 C² r_Po`, the bound of the finite-leaf model,
  passed to the limit `L → ℕ^r` by the lower semicontinuity of the variance;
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

The second part of the file treats the model with the cascade weights truncated to a finite leaf
set `L` (the deviation input of the proof of Proposition 5.1):

* `SpinGlasses.memLp_two_cascade_enrichedLogPartition_truncatedCascadeWeight` and
  `SpinGlasses.integral_cascade_enrichedLogPartition_truncatedCascadeWeight`: it is square
  integrable over all the disorder, with joint mean `cascadeTruncatedMeanLogPartition`;
* `SpinGlasses.eventually_integral_abs_cascade_enrichedLogPartition_sub_le`: for all large `L`, its
  mean absolute deviation over all the disorder is at most
  `√(N h_r + K² ∑ b² + 2 C² N t) + 2 √(Var log W) + ε`;
* `SpinGlasses.eventually_abs_cascade_enriched_ghirlandaGuerra_defect_le`: hence, by
  `abs_enriched_ghirlandaGuerra_defect_le_of_random_weights`, the joint Ghirlanda–Guerra defect
  averaged over the cascade is at most `(log 2 + Δ² + 3 (√V + 2 √(Var log W) + ε)) / (s u_p b_p²)`,
  with `Δ²` the second difference of `cascadeTruncatedMeanLogPartition` (Lemma 5.5).

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Lemmas 5.2 and 5.5 and the proof
  of Proposition 5.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Function Filter Topology
open scoped Matrix NNReal ENNReal

namespace SpinGlasses

universe u

variable {r N : ℕ}
  {𝒳 : Type*} [MeasurableSpace 𝒳] {ρ : Measure 𝒳} [IsProbabilityMeasure ρ]

/-- **Lemma 5.2 of OpenAI (2026), at a fixed cascade realization.** For cascade weights that are
positive and sum to `1`, the full-cascade log-partition function with a Poisson number of patterns
is square integrable, and its variance over the pattern count, the Gaussian disorder and the
patterns is at most `N h_r + K² ∑ b² + 2 C² r_Po`, the bound of the finite-leaf model
(`variance_enrichedLogPartition_poisson_le`). The proof passes to the limit `L → ℕ^r` in that bound,
by the lower semicontinuity of the variance under almost sure convergence. -/
theorem memLp_two_and_variance_log_tsum_fullLeafEnergy_le (hN : N ≠ 0) {f : (Fin N → ℤˣ) → 𝒳 → ℝ}
    (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) {h : Fin (r + 1) → ℝ}
    (h0 : 0 ≤ h 0) (hm : Monotone h) {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    {K : ℝ} (hu : ∀ p, |u p| ≤ K) {u_c : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞}
    (hpos : ∀ α : Fin r → ℕ, 0 < cascadeWeight(r, u_c; α))
    (hsum : HasSum (fun α : Fin r → ℕ => cascadeWeight(r, u_c; α)) 1) (rPo : ℝ≥0) :
    MemLp (fun d : ℕ × ((FullFieldDisorder r N × FullPerturbDisorder r N) × (ℕ → 𝒳)) =>
        Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
          ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u d.1 d.2 (σ, α))))
      2 ((poissonMeasure rPo).prod fullEnrichedLaw[r, N, ρ]) ∧
    Var[fun d : ℕ × ((FullFieldDisorder r N × FullPerturbDisorder r N) × (ℕ → 𝒳)) =>
        Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
          ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u d.1 d.2 (σ, α)));
      (poissonMeasure rPo).prod fullEnrichedLaw[r, N, ρ]] ≤
      N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2 + 2 * (C : ℝ) ^ 2 * rPo := by
  set Q := (poissonMeasure rPo).prod fullEnrichedLaw[r, N, ρ]
  set V := N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2 + 2 * (C : ℝ) ^ 2 * rPo
  set Z : (Fin r → ℕ) →
      ℕ × ((FullFieldDisorder r N × FullPerturbDisorder r N) × (ℕ → 𝒳)) → ℝ :=
    fun α d => cascadeWeight(r, u_c; α) *
      ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u d.1 d.2 (σ, α))
  have hZ_pos : ∀ α d, 0 < Z α d := fun α d =>
    mul_pos (hpos α) (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)
  have hZm : ∀ α, Measurable (Z α) := fun α =>
    measurable_from_prod_countable_right fun n => by
      simp only [Z]
      exact measurable_const.mul (Finset.measurable_sum _ fun σ _ =>
        Real.measurable_exp.comp (measurable_fullLeafEnergy hf h b u n (σ, α)))
  -- the series converges almost surely, so the finite-leaf log-partition functions converge
  have hlim : ∀ᵐ d ∂Q, Tendsto (fun L : Finset (Fin r → ℕ) => Real.log (∑ α ∈ L, Z α d)) atTop
      (𝓝 (Real.log (∑' α, Z α d))) := by
    refine Measure.ae_prod_of_forall_ae fun n => ?_
    obtain ⟨hint, hsi, -⟩ := integrable_fullCascade_leafWeights (ρ := ρ) hN hf hC h0 hm hb hb0 hu
      hpos hsum n
    filter_upwards [(ae_summable_and_integrable_tsum_of_nonneg
      (fun α ω => (hZ_pos α (n, ω)).le) hint hsi).1] with ω hd
    exact (hd.hasSum : Tendsto _ _ _).log
      (hd.tsum_pos (fun α => (hZ_pos α _).le) (fun _ => 0) (hZ_pos _ _)).ne'
  -- the finite-leaf bound, carried over by the restriction of the disorder to the leaves `L`
  have hY : ∀ L : Finset (Fin r → ℕ), L.Nonempty →
      MemLp (fun d => Real.log (∑ α ∈ L, Z α d)) 2 Q ∧
        Var[fun d => Real.log (∑ α ∈ L, Z α d); Q] ≤ V := by
    intro L hL
    have : Nonempty L := hL.coe_sort
    have hmp : MeasurePreserving (fun d : ℕ × ((FullFieldDisorder r N × FullPerturbDisorder r N) ×
        (ℕ → 𝒳)) =>
          (d.1, ((restrictFieldDisorder L d.2.1.1, restrictPerturbDisorder L d.2.1.2), d.2.2)))
        Q ((poissonMeasure rPo).prod enrichedLaw[N, L, ρ]) :=
      (MeasurePreserving.id _).prod (measurePreserving_restrictDisorder_prod L patternSeqLaw[ρ])
    have hpt : ∀ d : ℕ × ((FullFieldDisorder r N × FullPerturbDisorder r N) × (ℕ → 𝒳)),
        Real.log (∑ α ∈ L, Z α d) = enrichedLogPartition f
            (fun α : L => cascadeWeight(r, u_c; α.val))
          h b u d.1 ((restrictFieldDisorder L d.2.1.1, restrictPerturbDisorder L d.2.1.2), d.2.2) :=
      fun d => by
        rw [enrichedLogPartition_restrict f (fun α => hpos α.val), ← Finset.sum_coe_sort L]
    have hmem := memLp_two_enrichedLogPartition_poisson (ρ := ρ) hN hf hC
      (fun α : L => cascadeWeight(r, u_c; α.val)) h0 hm hb hb0 hu rPo
    have hvar := variance_enrichedLogPartition_poisson_le (ρ := ρ) hN hf hC
      (fun α : L => cascadeWeight(r, u_c; α.val)) h0 hm hb hb0 hu rPo
    have h1 := hmem.comp_measurePreserving hmp
    have h2 := hmp.variance_fun_comp hmem.aestronglyMeasurable.aemeasurable
    simp only [Function.comp_def] at h1 h2
    simp_rw [hpt]
    exact ⟨h1, h2.trans_le hvar⟩
  have hL0 : ({fun _ => 0} : Finset (Fin r → ℕ)).Nonempty := singleton_nonempty _
  have hV0 : 0 ≤ V := (variance_nonneg _ _).trans (hY _ hL0).2
  -- lower semicontinuity of the variance
  have hev : evariance (fun d => Real.log (∑' α, Z α d)) Q ≤ ENNReal.ofReal V := by
    refine (evariance_le_liminf_of_ae_tendsto (fun L => Measurable.aemeasurable ?_) hlim).trans
      (liminf_le_of_frequently_le' (Eventually.frequently ?_))
    · exact Real.measurable_log.comp (Finset.measurable_sum _ fun α _ => hZm α)
    filter_upwards [eventually_finset_mem_atTop (fun _ => 0)] with L hL
    obtain ⟨hmem, hvar⟩ := hY L ⟨_, hL⟩
    rw [← hmem.ofReal_variance_eq]
    exact ENNReal.ofReal_le_ofReal hvar
  have hXm : Measurable fun d => Real.log (∑' α, Z α d) :=
    Real.measurable_log.comp (Measurable.tsum hZm)
  have hmemX := (evariance_lt_top_iff_memLp hXm.aestronglyMeasurable).1
    (hev.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨hmemX, ENNReal.toReal_le_of_le_ofReal hV0 hev⟩

/-- **The full-cascade mean log-partition function is bounded uniformly in the cascade
realization**, by the bound of the finite-leaf model (`abs_enrichedMeanLogPartition_le_of_prob`),
passed to the limit `L → ℕ^r`. -/
theorem abs_integral_log_tsum_fullLeafEnergy_le (hN : N ≠ 0) {f : (Fin N → ℤˣ) → 𝒳 → ℝ}
    (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) {h : Fin (r + 1) → ℝ}
    (h0 : 0 ≤ h 0) (hm : Monotone h) {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    {K : ℝ} (hu : ∀ p, |u p| ≤ K) {u_c : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞}
    (hpos : ∀ α : Fin r → ℕ, 0 < cascadeWeight(r, u_c; α))
    (hsum : HasSum (fun α : Fin r → ℕ => cascadeWeight(r, u_c; α)) 1) {t : ℝ} (ht : 0 ≤ t) :
    |∫ d, Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
        ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u d.1 d.2 (σ, α)))
      ∂(poissonMeasure (N * t).toNNReal).prod fullEnrichedLaw[r, N, ρ]| ≤
      (C : ℝ) * N * t + (3 / 2 : ℝ) * N * h (Fin.last r) + 2 * K ^ 2 * ∑' p, b p ^ 2 := by
  have hint := ((memLp_two_and_variance_log_tsum_fullLeafEnergy_le (ρ := ρ) hN hf hC h0 hm hb hb0 hu
    hpos hsum (N * t).toNNReal).1.integrable one_le_two)
  rw [integral_prod _ hint]
  refine le_of_tendsto (tendsto_enrichedMeanLogPartition_truncatedCascadeWeight hN hf hC h0 hm hb
    hb0 hu t hpos hsum).abs ?_
  filter_upwards [eventually_finset_mem_atTop (fun _ => 0)] with L hL
  have : Nonempty L := ⟨⟨fun _ => 0, hL⟩⟩
  exact abs_enrichedMeanLogPartition_le_of_prob hN hf hC (truncatedCascadeWeight_pos hpos)
    (sum_truncatedCascadeWeight u_c) h0 hm hb hb0 hu ht

/-- **The full-cascade log-partition function is square integrable over the cascade, the pattern
count, the Gaussian disorder and the patterns jointly.** -/
theorem memLp_two_cascade_log_tsum_fullLeafEnergy (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h) {b u : ℕ × ℕ → ℝ} (hb : Summable b)
    (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun q : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) ×
        (ℕ × ((FullFieldDisorder r N × FullPerturbDisorder r N) × (ℕ → 𝒳))) =>
        Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, q.1; α) *
          ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u q.2.1 q.2.2 (σ, α))))
      2 (cascadeLaw(ζ).prod ((poissonMeasure (N * t).toNNReal).prod fullEnrichedLaw[r, N, ρ])) := by
  set Q := (poissonMeasure (N * t).toNNReal).prod fullEnrichedLaw[r, N, ρ]
  set H : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) ×
      (ℕ × ((FullFieldDisorder r N × FullPerturbDisorder r N) × (ℕ → 𝒳))) → ℝ :=
    fun q => Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, q.1; α) *
      ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u q.2.1 q.2.2 (σ, α)))
  set B := (C : ℝ) * N * t + (3 / 2 : ℝ) * N * h (Fin.last r) + 2 * K ^ 2 * ∑' p, b p ^ 2
  set V := N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2 + 2 * (C : ℝ) ^ 2 * (N * t).toNNReal
  have hE : ∀ α σ, Measurable fun d : ℕ × ((FullFieldDisorder r N × FullPerturbDisorder r N) ×
      (ℕ → 𝒳)) => fullLeafEnergy f h b u d.1 d.2 (σ, α) := fun α σ =>
    measurable_from_prod_countable_right fun n => measurable_fullLeafEnergy hf h b u n (σ, α)
  have hHm : Measurable H := Real.measurable_log.comp (Measurable.tsum fun α =>
    ((by fun_prop : Measurable fun u_c : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞ =>
      cascadeWeight(r, u_c; α)).comp measurable_fst).mul
      (Finset.measurable_sum _ fun σ _ => Real.measurable_exp.comp ((hE α σ).comp measurable_snd)))
  have hgood := ae_cascadeLaw_cascadeWeight_pos_and_hasSum hζ0 hζ1 hmono
  have hsq : ∀ᵐ u_c ∂cascadeLaw(ζ), MemLp (fun d => H (u_c, d)) 2 Q ∧
      ∫ d, H (u_c, d) ^ 2 ∂Q ≤ V + B ^ 2 := by
    filter_upwards [hgood] with u_c ⟨hpos, hsum⟩
    obtain ⟨hmem, hvar⟩ := memLp_two_and_variance_log_tsum_fullLeafEnergy_le (ρ := ρ) hN hf hC h0 hm
      hb hb0 hu hpos hsum (N * t).toNNReal
    have hmem' : MemLp (fun d => H (u_c, d)) 2 Q := hmem
    have hvar' : Var[fun d => H (u_c, d); Q] ≤ V := hvar
    have hmean : |∫ d, H (u_c, d) ∂Q| ≤ B :=
      abs_integral_log_tsum_fullLeafEnergy_le hN hf hC h0 hm hb hb0 hu hpos hsum ht
    refine ⟨hmem', ?_⟩
    have heq := variance_eq_sub hmem'
    simp only [Pi.pow_apply] at heq
    nlinarith [sq_abs (∫ d, H (u_c, d) ∂Q), abs_nonneg (∫ d, H (u_c, d) ∂Q)]
  refine (memLp_two_iff_integrable_sq hHm.aestronglyMeasurable).2 ?_
  refine (integrable_prod_iff (hHm.pow_const 2).aestronglyMeasurable).2
    ⟨hsq.mono fun u_c hu_c => hu_c.1.integrable_sq, ?_⟩
  refine Integrable.of_bound
    ((hHm.pow_const 2).norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    (V + B ^ 2)
    (hsq.mono fun u_c hu_c => ?_)
  simp only [Real.norm_eq_abs, abs_pow, sq_abs]
  rw [abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  exact hu_c.2

/-- For almost every pattern count, root mark and pattern sequence, the leaf spin partition function
has a finite integral over the path marks. -/
theorem ae_lintegral_leafSpinPartition_lt_top_prod (hN : N ≠ 0) {f : (Fin N → ℤˣ) → 𝒳 → ℝ}
    (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) {h : Fin (r + 1) → ℝ}
    (h0 : 0 ≤ h 0) (hm : Monotone h) {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    {K : ℝ} (hu : ∀ p, |u p| ≤ K) (κ : Measure ℕ) :
    ∀ᵐ z ∂κ.prod (vertexMarkLaw[N].prod patternSeqLaw[ρ]),
      ∫⁻ θ, leafSpinPartition f h b u z.1 z.2.1 z.2.2 θ
        ∂(Measure.pi fun _ : Fin r => vertexMarkLaw[N]) < ∞ := by
  refine Measure.ae_prod_of_forall_ae fun n => ?_
  have hmeas : Measurable fun q : VertexMark N × (ℕ → 𝒳) =>
      ∫⁻ θ, leafSpinPartition f h b u n q.1 q.2 θ
        ∂(Measure.pi fun _ : Fin r => vertexMarkLaw[N]) := by
    refine Measurable.lintegral_prod_right' (f := fun p : (VertexMark N × (ℕ → 𝒳)) ×
      (Fin r → VertexMark N) => leafSpinPartition f h b u n p.1.1 p.1.2 p.2) ?_
    simp only [leafSpinPartition]
    refine ENNReal.measurable_ofReal.comp
      (Finset.measurable_sum _ fun σ _ => Real.measurable_exp.comp ?_)
    exact (measurable_const.add ((measurable_pathRandomField_uncurry h b u σ).comp
      (measurable_fst.fst.prodMk measurable_snd))).add (by fun_prop)
  have hset := measurableSet_lt hmeas (measurable_const (a := (∞ : ℝ≥0∞)))
  rw [Measure.ae_prod_iff_ae_ae hset, Measure.ae_ae_comm hset]
  exact ae_of_all _ fun g => ae_lintegral_leafSpinPartition_lt_top hN hC h0 hm hb hb0 hu n g

omit [MeasurableSpace 𝒳] in
/-- **The cascade part of Lemma 5.2 of OpenAI (2026).** Fix the pattern count `n`, the root mark
`η₀` and the patterns `g`, with the leaf spin partition function integrable over the path marks.
Over the cascade and the marks of the non-root vertices, the full-cascade log-partition function is
square integrable with variance at most `4 Var[log ∑ α, ∏ i, u_i(α)]`, a constant of the cascade
alone. This is `memLp_two_and_variance_log_tsum_cascade_mul_le` for the Parisi recursion of the
leaf spin partition function. -/
theorem memLp_two_and_variance_log_tsum_fullLeafEnergy_assemble_le {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    (f : (Fin N → ℤˣ) → 𝒳 → ℝ) (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ) (n : ℕ) (η₀ : VertexMark N)
    (g : ℕ → 𝒳) (hfin : ∫⁻ θ, leafSpinPartition f h b u n η₀ g θ
      ∂(Measure.pi fun _ : Fin r => vertexMarkLaw[N]) < ∞) :
    MemLp (fun q : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) ×
        ((Σ l : ℕ, Fin l → ℕ) → ℕ → VertexMark N) =>
        Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, q.1; α) * ∑ σ : Fin N → ℤˣ,
          Real.exp (fullLeafEnergy f h b u n (assembleFullDisorder r N (η₀, q.2), g) (σ, α))))
      2 (cascadeLaw(ζ).prod labelLaw(fun _ => vertexMarkLaw[N])) ∧
    Var[fun q : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) ×
        ((Σ l : ℕ, Fin l → ℕ) → ℕ → VertexMark N) =>
        Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, q.1; α) * ∑ σ : Fin N → ℤˣ,
          Real.exp (fullLeafEnergy f h b u n (assembleFullDisorder r N (η₀, q.2), g) (σ, α)));
      cascadeLaw(ζ).prod labelLaw(fun _ => vertexMarkLaw[N])] ≤
      4 * Var[fun u_c => Real.log (∑' α : Fin r → ℕ, ∏ i, leafLabel u_c α i).toReal;
        cascadeLaw(ζ)] := by
  set Y := parisiRecursionENNReal ζ (fun _ => vertexMarkLaw[N]) (leafSpinPartition f h b u n η₀ g)
  have hYself : ∀ θ, Y r θ = leafSpinPartition f h b u n η₀ g θ :=
    parisiRecursionENNReal_self _ _ _
  have hYr : Measurable (Y r) := by
    rw [funext hYself]; exact measurable_leafSpinPartition f h b u n η₀ g
  obtain ⟨hY0, hYtop⟩ := parisiRecursionENNReal_pos_and_lt_top (τ := fun _ => vertexMarkLaw[N])
    hζ0 (fun p hp => (hζ1 p hp).le) (measurable_leafSpinPartition f h b u n η₀ g)
    (leafSpinPartition_pos f h b u n η₀ g) hfin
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
        Real.exp (fullLeafEnergy f h b u n (assembleFullDisorder r N (η₀, q.2), g) (σ, α))) := by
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

/-- **The cascade part of Lemma 5.2 of OpenAI (2026), averaged over the root data.** The variance,
over the cascade, of the full-cascade mean log-partition function is at most
`4 Var[log ∑ α, ∏ i, u_i(α)]`. The proof writes the disorder through the vertex marks
(`measurePreserving_assembleFullDisorder`), averages out the marks of the non-root vertices and the
root data, which does not increase the variance, and applies
`memLp_two_and_variance_log_tsum_fullLeafEnergy_assemble_le` at almost every root datum. -/
theorem variance_integral_log_tsum_fullLeafEnergy_le (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h) {b u : ℕ × ℕ → ℝ} (hb : Summable b)
    (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K) {t : ℝ} (ht : 0 ≤ t) :
    Var[fun u_c => ∫ d, Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
        ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u d.1 d.2 (σ, α)))
        ∂(poissonMeasure (N * t).toNNReal).prod fullEnrichedLaw[r, N, ρ]; cascadeLaw(ζ)] ≤
      4 * Var[fun u_c => Real.log (∑' α : Fin r → ℕ, ∏ i, leafLabel u_c α i).toReal;
        cascadeLaw(ζ)] := by
  set Q := (poissonMeasure (N * t).toNNReal).prod fullEnrichedLaw[r, N, ρ]
  set R := (poissonMeasure (N * t).toNNReal).prod (vertexMarkLaw[N].prod patternSeqLaw[ρ])
  set H : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) ×
      (ℕ × ((FullFieldDisorder r N × FullPerturbDisorder r N) × (ℕ → 𝒳))) → ℝ :=
    fun q => Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, q.1; α) *
      ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u q.2.1 q.2.2 (σ, α)))
  set Ψ : ((Σ l : ℕ, Fin l → ℕ) → ℕ → VertexMark N) × (ℕ × (VertexMark N × (ℕ → 𝒳))) →
      ℕ × ((FullFieldDisorder r N × FullPerturbDisorder r N) × (ℕ → 𝒳)) :=
    fun e => (e.2.1, (assembleFullDisorder r N (e.2.2.1, e.1), e.2.2.2))
  have hT : MeasurePreserving (fun e : ((Σ l : ℕ, Fin l → ℕ) → ℕ → VertexMark N) ×
      (VertexMark N × (ℕ → 𝒳)) => (assembleFullDisorder r N (e.2.1, e.1), e.2.2))
      (labelLaw(fun _ => vertexMarkLaw[N]).prod (vertexMarkLaw[N].prod patternSeqLaw[ρ]))
      fullEnrichedLaw[r, N, ρ] :=
    ((measurePreserving_assembleFullDisorder r N).prod (MeasurePreserving.id _)).comp
      ((measurePreserving_prodAssoc _ _ _).symm.comp
        (measurePreserving_prod_left_comm vertexMarkLaw[N] labelLaw(fun _ => vertexMarkLaw[N])
          patternSeqLaw[ρ]))
  have hΨ : MeasurePreserving Ψ (labelLaw(fun _ => vertexMarkLaw[N]).prod R) Q :=
    ((MeasurePreserving.id _).prod hT).comp (measurePreserving_prod_left_comm _ _ _)
  have hΦ : MeasurePreserving (fun x : (((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) ×
      ((Σ l : ℕ, Fin l → ℕ) → ℕ → VertexMark N)) × (ℕ × (VertexMark N × (ℕ → 𝒳))) =>
      (x.1.1, Ψ (x.1.2, x.2)))
      ((cascadeLaw(ζ).prod labelLaw(fun _ => vertexMarkLaw[N])).prod R) (cascadeLaw(ζ).prod Q) :=
    ((MeasurePreserving.id _).prod hΨ).comp (measurePreserving_prodAssoc _ _ _)
  have hmemH : MemLp H 2 (cascadeLaw(ζ).prod Q) :=
    memLp_two_cascade_log_tsum_fullLeafEnergy hN hζ0 hζ1 hmono hf hC h0 hm hb hb0 hu ht
  have hmemF : MemLp (fun x : (((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) ×
      ((Σ l : ℕ, Fin l → ℕ) → ℕ → VertexMark N)) × (ℕ × (VertexMark N × (ℕ → 𝒳))) =>
      H (x.1.1, Ψ (x.1.2, x.2))) 2
      ((cascadeLaw(ζ).prod labelLaw(fun _ => vertexMarkLaw[N])).prod R) :=
    hmemH.comp_measurePreserving hΦ
  have hmemK : MemLp (fun q : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) ×
      ((Σ l : ℕ, Fin l → ℕ) → ℕ → VertexMark N) => ∫ z, H (q.1, Ψ (q.2, z)) ∂R) 2
      (cascadeLaw(ζ).prod labelLaw(fun _ => vertexMarkLaw[N])) :=
    (ae_memLp_two_and_memLp_two_integral_prod_right hmemF).2
  obtain ⟨hsecH, -⟩ := ae_memLp_two_and_memLp_two_integral_prod_right hmemH
  have hmean : (fun u_c => ∫ d, H (u_c, d) ∂Q) =ᵐ[cascadeLaw(ζ)]
      fun u_c => ∫ η, ∫ z, H (u_c, Ψ (η, z)) ∂R ∂labelLaw(fun _ => vertexMarkLaw[N]) := by
    filter_upwards [hsecH] with u_c hu_c
    rw [← hΨ.map_eq, integral_map hΨ.measurable.aemeasurable
      (by rw [hΨ.map_eq]; exact hu_c.aestronglyMeasurable)]
    exact integral_prod _ ((hu_c.comp_measurePreserving hΨ).integrable one_le_two)
  have hroot : ∀ᵐ z ∂R, Var[fun q => H (q.1, Ψ (q.2, z));
      cascadeLaw(ζ).prod labelLaw(fun _ => vertexMarkLaw[N])] ≤
      4 * Var[fun u_c => Real.log (∑' α : Fin r → ℕ, ∏ i, leafLabel u_c α i).toReal;
        cascadeLaw(ζ)] := by
    filter_upwards [ae_lintegral_leafSpinPartition_lt_top_prod hN hf hC h0 hm hb hb0 hu
      (poissonMeasure (N * t).toNNReal)] with z hz
    exact (memLp_two_and_variance_log_tsum_fullLeafEnergy_assemble_le hζ0 hζ1 hmono f h b u z.1
      z.2.1 z.2.2 hz).2
  have h2 := variance_integral_prod_right_le_variance (μ := cascadeLaw(ζ))
    (ν := labelLaw(fun _ => vertexMarkLaw[N])) hmemK
  have h3 := variance_integral_prod_right_le
    (μ := cascadeLaw(ζ).prod labelLaw(fun _ => vertexMarkLaw[N])) (ν := R) hmemF
  have h4 := norm_integral_le_of_norm_le_const (μ := R)
    (C := 4 * Var[fun u_c => Real.log (∑' α : Fin r → ℕ, ∏ i, leafLabel u_c α i).toReal;
      cascadeLaw(ζ)]) (hroot.mono fun z hz => by
        rwa [Real.norm_of_nonneg (variance_nonneg _ _)])
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h4
  rw [variance_congr hmean]
  exact h2.trans (h3.trans ((le_abs_self _).trans h4))

/-- **Lemma 5.2 of OpenAI (2026), over all the disorder.** The full-cascade log-partition function
with a Poisson number of patterns is square integrable over the cascade, the pattern count, the
Gaussian disorder and the patterns, and its variance is at most the fixed-cascade bound
`N h_r + K² ∑ b² + 2 C² N t` plus `4 Var[log ∑ α, ∏ i, u_i(α)]`, a constant of the cascade. -/
theorem memLp_two_and_variance_cascade_log_tsum_fullLeafEnergy_le (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h) {b u : ℕ × ℕ → ℝ} (hb : Summable b)
    (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun q : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) ×
        (ℕ × ((FullFieldDisorder r N × FullPerturbDisorder r N) × (ℕ → 𝒳))) =>
        Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, q.1; α) *
          ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u q.2.1 q.2.2 (σ, α))))
      2 (cascadeLaw(ζ).prod ((poissonMeasure (N * t).toNNReal).prod fullEnrichedLaw[r, N, ρ])) ∧
    Var[fun q : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) ×
        (ℕ × ((FullFieldDisorder r N × FullPerturbDisorder r N) × (ℕ → 𝒳))) =>
        Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, q.1; α) *
          ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u q.2.1 q.2.2 (σ, α)));
      cascadeLaw(ζ).prod ((poissonMeasure (N * t).toNNReal).prod fullEnrichedLaw[r, N, ρ])] ≤
      N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2 + 2 * (C : ℝ) ^ 2 * (N * t).toNNReal +
        4 * Var[fun u_c => Real.log (∑' α : Fin r → ℕ, ∏ i, leafLabel u_c α i).toReal;
          cascadeLaw(ζ)] := by
  have hmem := memLp_two_cascade_log_tsum_fullLeafEnergy (ρ := ρ) hN hζ0 hζ1 hmono hf hC h0 hm hb
      hb0 hu ht
  refine ⟨hmem, ?_⟩
  rw [variance_prod_eq hmem]
  refine add_le_add ?_ (variance_integral_log_tsum_fullLeafEnergy_le hN hζ0 hζ1 hmono hf hC h0 hm
    hb hb0 hu ht)
  have hle := norm_integral_le_of_norm_le_const (μ := cascadeLaw(ζ))
    (C := N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2 + 2 * (C : ℝ) ^ 2 * (N * t).toNNReal)
    ((ae_cascadeLaw_cascadeWeight_pos_and_hasSum hζ0 hζ1 hmono).mono
      fun u_c ⟨hpos, hsum⟩ => by
        rw [Real.norm_of_nonneg (variance_nonneg _ _)]
        exact (memLp_two_and_variance_log_tsum_fullLeafEnergy_le (ρ := ρ) hN hf hC h0 hm hb hb0 hu
          hpos hsum _).2)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at hle
  exact (le_abs_self _).trans hle

/-- **Mean absolute deviation, over the cascade, of the mean at a fixed cascade realization**: the
`L¹` form of `variance_integral_log_tsum_fullLeafEnergy_le`, at most `2 √(Var log W)`. -/
theorem integral_abs_integral_log_tsum_fullLeafEnergy_sub_le (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h) {b u : ℕ × ℕ → ℝ} (hb : Summable b)
    (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K) {t : ℝ} (ht : 0 ≤ t) :
    ∫ u_c, |(∫ d, Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
          ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u d.1 d.2 (σ, α)))
          ∂(poissonMeasure (N * t).toNNReal).prod fullEnrichedLaw[r, N, ρ]) -
        ∫ u_c', (∫ d, Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c'; α) *
          ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u d.1 d.2 (σ, α)))
          ∂(poissonMeasure (N * t).toNNReal).prod fullEnrichedLaw[r, N, ρ]) ∂cascadeLaw(ζ)|
      ∂cascadeLaw(ζ) ≤
      2 * √(Var[fun u_c => Real.log (∑' α : Fin r → ℕ, ∏ i, leafLabel u_c α i).toReal;
        cascadeLaw(ζ)]) := by
  have hmem := (ae_memLp_two_and_memLp_two_integral_prod_right
    (memLp_two_cascade_log_tsum_fullLeafEnergy (ρ := ρ) hN hζ0 hζ1 hmono hf hC h0 hm hb hb0 hu
      ht)).2
  refine (TauCeti.integral_abs_sub_integral_le_sqrt_variance hmem).trans ?_
  refine (Real.sqrt_le_sqrt (variance_integral_log_tsum_fullLeafEnergy_le hN hζ0 hζ1 hmono hf hC
    h0 hm hb hb0 hu ht)).trans_eq ?_
  rw [Real.sqrt_mul' _ (variance_nonneg _ _), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq zero_le_two]

/-- **The log-partition function with truncated cascade weights is square integrable over the
cascade and the rest of the disorder**, for every nonempty leaf set `L`. -/
theorem memLp_two_cascade_enrichedLogPartition_truncatedCascadeWeight (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h) {b u : ℕ × ℕ → ℝ} (hb : Summable b)
    (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K) {t : ℝ} (ht : 0 ≤ t) {L : Finset (Fin r → ℕ)}
    [Nonempty L] :
    MemLp (fun q : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) ×
        (ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → 𝒳))) =>
        enrichedLogPartition f (truncatedCascadeWeight L q.1) h b u q.2.1 q.2.2)
      2 (cascadeLaw(ζ).prod ((poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L, ρ])) := by
  refine memLp_two_prod_of_ae_variance_le
    (measurable_enrichedLogPartition_uncurry hf (measurable_truncatedCascadeWeight L) h b u
      ).aestronglyMeasurable
    (V := N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2 + 2 * (C : ℝ) ^ 2 * (N * t).toNNReal)
    (B := (C : ℝ) * N * t + (3 / 2 : ℝ) * N * h (Fin.last r) + 2 * K ^ 2 * ∑' p, b p ^ 2) ?_
  filter_upwards [ae_cascadeLaw_cascadeWeight_pos_and_hasSum hζ0 hζ1 hmono]
    with u_c ⟨hpos, _⟩
  have hmem := memLp_two_enrichedLogPartition_poisson (ρ := ρ) hN hf hC
    (truncatedCascadeWeight L u_c) h0 hm hb hb0 hu (N * t).toNNReal
  refine ⟨hmem, variance_enrichedLogPartition_poisson_le hN hf hC _ h0 hm hb hb0 hu _, ?_⟩
  rw [integral_prod _ (hmem.integrable one_le_two)]
  exact abs_enrichedMeanLogPartition_le_of_prob hN hf hC (truncatedCascadeWeight_pos hpos)
    (sum_truncatedCascadeWeight u_c) h0 hm hb hb0 hu ht

/-- **The joint mean of the model with truncated cascade weights** over the cascade, the pattern
count, the Gaussian disorder and the patterns is `cascadeTruncatedMeanLogPartition`. -/
theorem integral_cascade_enrichedLogPartition_truncatedCascadeWeight (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h) {b u : ℕ × ℕ → ℝ} (hb : Summable b)
    (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K) {t : ℝ} (ht : 0 ≤ t) {L : Finset (Fin r → ℕ)}
    [Nonempty L] :
    ∫ q, enrichedLogPartition f (truncatedCascadeWeight L q.1) h b u q.2.1 q.2.2
      ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L, ρ])) =
      cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f b t h u := by
  have hmem := memLp_two_cascade_enrichedLogPartition_truncatedCascadeWeight (ρ := ρ) hN hζ0 hζ1
    hmono hf hC h0 hm hb hb0 hu ht (L := L)
  have hsec : ∀ u_c, ∫ d, enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u d.1 d.2
      ∂(poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L, ρ] =
      enrichedMeanLogPartition (N := N) ρ f (truncatedCascadeWeight L u_c) b t h u := fun u_c =>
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
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h) {b u : ℕ × ℕ → ℝ} (hb : Summable b)
    (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K) {t : ℝ} (ht : 0 ≤ t) {L : Finset (Fin r → ℕ)}
    [Nonempty L] :
    ∫ q, |enrichedLogPartition f (truncatedCascadeWeight L q.1) h b u q.2.1 q.2.2 -
        cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f b t h u|
      ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L, ρ])) ≤
      √(N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2 + 2 * (C : ℝ) ^ 2 * (N * t).toNNReal) +
        ∫ u_c, |enrichedMeanLogPartition (N := N) ρ f (truncatedCascadeWeight L u_c) b t h u -
          cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f b t h u| ∂cascadeLaw(ζ) := by
  have hmem := memLp_two_cascade_enrichedLogPartition_truncatedCascadeWeight (ρ := ρ) hN hζ0 hζ1
    hmono hf hC h0 hm hb hb0 hu ht (L := L)
  have hsec : ∀ u_c, ∫ d, enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u d.1 d.2
      ∂(poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L, ρ] =
      enrichedMeanLogPartition (N := N) ρ f (truncatedCascadeWeight L u_c) b t h u := fun u_c =>
    integral_prod _ ((memLp_two_enrichedLogPartition_poisson hN hf hC _ h0 hm hb hb0 hu
      _).integrable one_le_two)
  have hjoint := integral_cascade_enrichedLogPartition_truncatedCascadeWeight (ρ := ρ) hN hζ0 hζ1
    hmono hf hC h0 hm hb hb0 hu ht (L := L)
  have hsplit := integral_norm_sub_integral_prod_le (hmem.integrable one_le_two)
    (∫ q, enrichedLogPartition f (truncatedCascadeWeight L q.1) h b u q.2.1 q.2.2
      ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L, ρ])))
  simp only [Real.norm_eq_abs, hsec, hjoint] at hsplit
  refine hsplit.trans (add_le_add_left ?_ _)
  have hle := norm_integral_le_of_norm_le_const (μ := cascadeLaw(ζ))
    (C := √(N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2 + 2 * (C : ℝ) ^ 2 * (N * t).toNNReal))
    (ae_of_all _ fun u_c => by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
      exact integral_abs_enrichedLogPartition_sub_le_poisson (ρ := ρ) hN hf hC
        (truncatedCascadeWeight L u_c) h0 hm hb hb0 hu _)
  simp only [hsec] at hle
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at hle
  exact (le_abs_self _).trans hle

/-- **The cascade deviation of the mean at a fixed cascade realization, for large leaf sets**: for
every `ε > 0` and all large enough finite leaf sets `L`, the mean absolute deviation over the
cascade of `enrichedMeanLogPartition` with truncated weights is at most `2 √(Var log W) + ε`. The
proof passes to the limit `L → ∞` by dominated convergence
(`tendsto_integral_norm_sub_integral_of_ae_tendsto`) and bounds the limit by
`integral_abs_integral_log_tsum_fullLeafEnergy_sub_le`. -/
theorem eventually_integral_abs_cascade_enrichedMeanLogPartition_sub_le (hN : N ≠ 0)
    {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ))
    {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K) {t : ℝ}
    (ht : 0 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : Finset (Fin r → ℕ) in atTop,
      ∫ u_c, |enrichedMeanLogPartition (N := N) ρ f (truncatedCascadeWeight L u_c) b t h u -
          cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f b t h u| ∂cascadeLaw(ζ) ≤
        2 * √(Var[fun u_c => Real.log (∑' α : Fin r → ℕ, ∏ i, leafLabel u_c α i).toReal;
          cascadeLaw(ζ)]) + ε := by
  have hgood := ae_cascadeLaw_cascadeWeight_pos_and_hasSum hζ0 hζ1 hmono
  have hlim : ∀ᵐ u_c ∂cascadeLaw(ζ), Tendsto (fun L : Finset (Fin r → ℕ) =>
      enrichedMeanLogPartition (N := N) ρ f (truncatedCascadeWeight L u_c) b t h u) atTop
      (𝓝 (∫ d, Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
        ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u d.1 d.2 (σ, α)))
        ∂(poissonMeasure (N * t).toNNReal).prod fullEnrichedLaw[r, N, ρ])) := by
    filter_upwards [hgood] with u_c ⟨hpos, hsum⟩
    rw [integral_prod _ ((memLp_two_and_variance_log_tsum_fullLeafEnergy_le hN hf hC h0 hm hb hb0
      hu hpos hsum _).1.integrable one_le_two)]
    exact tendsto_enrichedMeanLogPartition_truncatedCascadeWeight hN hf hC h0 hm hb hb0 hu t
      hpos hsum
  have hbound : ∀ᶠ L : Finset (Fin r → ℕ) in atTop, ∀ᵐ u_c ∂cascadeLaw(ζ),
      ‖enrichedMeanLogPartition (N := N) ρ f (truncatedCascadeWeight L u_c) b t h u‖ ≤
        (C : ℝ) * N * t + (3 / 2 : ℝ) * N * h (Fin.last r) + 2 * K ^ 2 * ∑' p, b p ^ 2 := by
    filter_upwards [eventually_finset_mem_atTop (fun _ => 0)] with L hL
    have : Nonempty L := ⟨⟨fun _ => 0, hL⟩⟩
    filter_upwards [hgood] with u_c ⟨hpos, _⟩
    exact (Real.norm_eq_abs _).trans_le (abs_enrichedMeanLogPartition_le_of_prob hN hf hC
      (truncatedCascadeWeight_pos hpos) (sum_truncatedCascadeWeight u_c) h0 hm hb hb0 hu ht)
  have hdev := tendsto_integral_norm_sub_integral_of_ae_tendsto (Eventually.of_forall fun L =>
    (measurable_enrichedMeanLogPartition_truncatedCascadeWeight (N := N) L hf b t h
      u).aestronglyMeasurable) hbound hlim
  simp only [Real.norm_eq_abs] at hdev
  exact hdev.eventually (Iic_mem_nhds ((integral_abs_integral_log_tsum_fullLeafEnergy_sub_le hN hζ0
    hζ1 hmono hf hC h0 hm hb hb0 hu ht).trans_lt (lt_add_of_pos_right _ hε)))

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
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h) {b u : ℕ × ℕ → ℝ} (hb : Summable b)
    (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K) {t : ℝ} (ht : 0 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : Finset (Fin r → ℕ) in atTop,
      ∫ q, |enrichedLogPartition f (truncatedCascadeWeight L q.1) h b u q.2.1 q.2.2 -
          cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f b t h u|
        ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L, ρ])) ≤
      √(N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2 + 2 * (C : ℝ) ^ 2 * (N * t).toNNReal) +
        2 * √(Var[fun u_c => Real.log (∑' α : Fin r → ℕ, ∏ i, leafLabel u_c α i).toReal;
          cascadeLaw(ζ)]) + ε := by
  filter_upwards [eventually_finset_mem_atTop (fun _ => 0),
    eventually_integral_abs_cascade_enrichedMeanLogPartition_sub_le (ρ := ρ) hN hζ0 hζ1 hmono hf hC
      h0 hm hb hb0 hu ht hε] with L hL hdev
  have : Nonempty L := ⟨⟨fun _ => 0, hL⟩⟩
  linarith [integral_abs_cascade_enrichedLogPartition_sub_le_add (ρ := ρ) hN hζ0 hζ1 hmono hf hC h0
    hm hb hb0 hu ht (L := L)]


/-- **The cascade deviation of the mean is Lipschitz on the comparison box**, uniformly in the leaf
set `L`: the mean absolute deviation, over the cascade, of the mean at a fixed cascade realization
changes by at most `2 (C N + 3/2 N + 4 ∑ b²)` times the distance of the parameters. -/
theorem integral_abs_cascade_enrichedMeanLogPartition_sub_le_add_mul_dist (hN : N ≠ 0)
    {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) {L : Finset (Fin r → ℕ)} [Nonempty L]
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {m : ℕ} (enum : Fin m ↪ ℕ × ℕ) {α H : ℝ}
    {x y : ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ)} (hx : x ∈ comparisonBox[r, m, α, H])
    (hy : y ∈ comparisonBox[r, m, α, H]) :
    ∫ u_c, |enrichedMeanLogPartition (N := N) ρ f (truncatedCascadeWeight L u_c) b x.1 x.2.1
        (extend enum x.2.2 fun _ => (3 / 2 : ℝ)) - cascadeTruncatedMeanLogPartition ρ ζ L f b
        x.1 x.2.1 (extend enum x.2.2 fun _ => (3 / 2 : ℝ))| ∂cascadeLaw(ζ) ≤
      ∫ u_c, |enrichedMeanLogPartition (N := N) ρ f (truncatedCascadeWeight L u_c) b y.1 y.2.1
        (extend enum y.2.2 fun _ => (3 / 2 : ℝ)) - cascadeTruncatedMeanLogPartition ρ ζ L f b
        y.1 y.2.1 (extend enum y.2.2 fun _ => (3 / 2 : ℝ))| ∂cascadeLaw(ζ) +
      2 * ((C : ℝ) * N + (3 / 2 : ℝ) * N + 4 * ∑' p, b p ^ 2) * dist x y := by
  have hint : ∀ z ∈ comparisonBox[r, m, α, H], Integrable (fun u_c =>
      |enrichedMeanLogPartition (N := N) ρ f (truncatedCascadeWeight L u_c) b z.1 z.2.1
        (extend enum z.2.2 fun _ => (3 / 2 : ℝ)) - cascadeTruncatedMeanLogPartition ρ ζ L f b
        z.1 z.2.1 (extend enum z.2.2 fun _ => (3 / 2 : ℝ))|) cascadeLaw(ζ) := fun z hz =>
    ((integrable_enrichedMeanLogPartition_truncatedCascadeWeight hN hζ0 hζ1 hmono hf hC hz.2.1.1
      hz.2.1.2.1 hb hb0 (abs_extend_perturbation_le_two enum fun j => hz.2.2 j (Set.mem_univ j))
      hz.1.1 (L := L)).sub (integrable_const _)).abs
  have hc := abs_cascadeTruncatedMeanLogPartition_sub_le_mul_dist (ρ := ρ) hN hζ0 hζ1 hmono hf hC hb
    hb0 enum hx hy (L := L)
  refine (integral_mono (hint x hx) ((hint y hy).add (integrable_const
    (2 * ((C : ℝ) * N + (3 / 2 : ℝ) * N + 4 * ∑' p, b p ^ 2) * dist x y))) fun u_c => ?_).trans_eq
    ((integral_add (hint y hy) (integrable_const _)).trans (by simp))
  rw [Pi.add_apply]
  have hm := abs_enrichedMeanLogPartition_sub_le_mul_dist (ρ := ρ) hN hf hC
    (truncatedCascadeWeight L u_c) hb hb0 enum hx hy
  set mx := enrichedMeanLogPartition (N := N) ρ f (truncatedCascadeWeight L u_c) b x.1 x.2.1
    (extend enum x.2.2 fun _ => (3 / 2 : ℝ))
  set my := enrichedMeanLogPartition (N := N) ρ f (truncatedCascadeWeight L u_c) b y.1 y.2.1
    (extend enum y.2.2 fun _ => (3 / 2 : ℝ))
  set cx := cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f b x.1 x.2.1
    (extend enum x.2.2 fun _ => (3 / 2 : ℝ))
  set cy := cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f b y.1 y.2.1
    (extend enum y.2.2 fun _ => (3 / 2 : ℝ))
  have h3 := abs_sub_abs_le_abs_sub (mx - cx) (my - cy)
  have h4 := abs_sub (mx - my) (cx - cy)
  rw [show mx - my - (cx - cy) = mx - cx - (my - cy) by ring] at h4
  linarith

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
    {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    {m : ℕ} (enum : Fin m ↪ ℕ × ℕ) {α H ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : Finset (Fin r → ℕ) in atTop, ∀ x ∈ comparisonBox[r, m, α, H],
      ∫ u_c, |enrichedMeanLogPartition (N := N) ρ f (truncatedCascadeWeight L u_c) b x.1 x.2.1
          (extend enum x.2.2 fun _ => (3 / 2 : ℝ)) - cascadeTruncatedMeanLogPartition (N := N) ρ ζ L
          f b x.1 x.2.1 (extend enum x.2.2 fun _ => (3 / 2 : ℝ))| ∂cascadeLaw(ζ) ≤
        2 * √(Var[fun u_c => Real.log (∑' α : Fin r → ℕ, ∏ i, leafLabel u_c α i).toReal;
          cascadeLaw(ζ)]) + ε := by
  have hunif := isCompact_comparisonBox.eventually_forall_le_add (half_pos hε)
    (l := atTop) (M := 2 * ((C : ℝ) * N + (3 / 2 : ℝ) * N + 4 * ∑' p, b p ^ 2))
    (c := 2 * √(Var[fun u_c => Real.log (∑' α : Fin r → ℕ, ∏ i, leafLabel u_c α i).toReal;
      cascadeLaw(ζ)]) + ε / 2)
    (F := fun (L : Finset (Fin r → ℕ)) (x : ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ)) =>
      ∫ u_c, |enrichedMeanLogPartition (N := N) ρ f (truncatedCascadeWeight L u_c) b x.1 x.2.1
        (extend enum x.2.2 fun _ => (3 / 2 : ℝ)) - cascadeTruncatedMeanLogPartition (N := N) ρ ζ L
        f b x.1 x.2.1 (extend enum x.2.2 fun _ => (3 / 2 : ℝ))| ∂cascadeLaw(ζ))
    (S := comparisonBox[r, m, α, H]) ?_ fun x hx =>
      eventually_integral_abs_cascade_enrichedMeanLogPartition_sub_le hN hζ0 hζ1 hmono hf hC
        hx.2.1.1 hx.2.1.2.1 hb hb0
        (abs_extend_perturbation_le_two enum fun j => hx.2.2 j (Set.mem_univ j)) hx.1.1
        (half_pos hε)
  · filter_upwards [hunif] with L hL x hx
    rw [← add_halves ε, ← add_assoc]
    exact hL x hx
  · filter_upwards [eventually_finset_mem_atTop (fun _ => 0)] with L hL
    have : Nonempty L := ⟨⟨fun _ => 0, hL⟩⟩
    exact fun x hx y hy => integral_abs_cascade_enrichedMeanLogPartition_sub_le_add_mul_dist hN
      hζ0 hζ1 hmono hf hC hb hb0 enum hx hy

/-- **The joint Ghirlanda–Guerra defect bound at a fixed leaf set** (OpenAI, Lemma 5.5 with the
deviation bound of the proof of Proposition 5.1): if, over the cascade and the rest of the disorder
jointly, the mean absolute deviation of the log-partition function with truncated cascade weights
is at most `D` at `u` and at the two displaced perturbations `u ± s e_p`, then the defect for the
mixed monomial `R^{p.1} T^{p.2}` is at most `(log 2 + Δ² + 3 D) / (s u_p b_p²)`, where `Δ²` is the
second difference of `cascadeTruncatedMeanLogPartition` in `u p` with step `s`. -/
theorem abs_cascade_enriched_ghirlandaGuerra_defect_le (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h) {b u : ℕ × ℕ → ℝ} (hb : Summable b)
    (hb0 : ∀ q, 0 ≤ b q) {K : ℝ} (hu : ∀ q, |u q| ≤ K) {p : ℕ × ℕ} (hbp : 0 < b p) (hup : 0 < u p)
    {s : ℝ} (hs : 0 < s) (hplusK : |u p + s| ≤ K) (hminusK : |u p - s| ≤ K) {t : ℝ} (ht : 0 ≤ t)
    {L : Finset (Fin r → ℕ)} [Nonempty L] {D : ℝ}
    (hdev : ∀ y0 ∈ ({u p - s, u p, u p + s} : Set ℝ),
      ∫ q, |enrichedLogPartition f (truncatedCascadeWeight L q.1) h b (update u p y0) q.2.1 q.2.2 -
          cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f b t h (update u p y0)|
        ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L, ρ])) ≤ D)
    {R : Type*} [Fintype R] [DecidableEq R] (r₀ : R) {Φ : (R → (Fin N → ℤˣ) × L) → ℝ}
    (hΦ : ∀ σ, |Φ σ| ≤ 1) :
    |(∫ q, ∫ σ, Φ (fun i => σ (some i)) *
          (∑ i ∈ univ.erase r₀, overlapMonomial[N, r, p, σ (some r₀), σ (some i)] -
            Fintype.card R * overlapMonomial[N, r, p, σ (some r₀), σ none])
          ∂(Measure.pi fun _ : Option R =>
            enrichedGibbs[N, f, truncatedCascadeWeight L q.1, h, b, u, q.2.1, q.2.2])
          ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L, ρ]))) +
        (∫ q, ∫ σ, Φ σ ∂(Measure.pi fun _ : R =>
            enrichedGibbs[N, f, truncatedCascadeWeight L q.1, h, b, u, q.2.1, q.2.2])
          ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L, ρ]))) *
        (∫ q, ∫ σ, overlapMonomial[N, r, p, σ 0, σ 1] ∂(Measure.pi fun _ : Fin 2 =>
            enrichedGibbs[N, f, truncatedCascadeWeight L q.1, h, b, u, q.2.1, q.2.2])
          ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L, ρ])))| ≤
      (Real.log 2 + (cascadeTruncatedMeanLogPartition ρ ζ L f b t h (update u p (u p + s)) +
          cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f b t h (update u p (u p - s)) -
          2 * cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f b t h u) + 3 * D) /
        (s * u p * b p ^ 2) := by
  have hupd : ∀ y0 ∈ ({u p - s, u p, u p + s} : Set ℝ), ∀ q, |update u p y0 q| ≤ K := by
    rintro y0 hy0
    refine (Function.forall_update_iff u fun _ z => |z| ≤ K).2 ⟨?_, fun q _ => hu q⟩
    rcases hy0 with rfl | rfl | rfl
    exacts [hminusK, hu p, hplusK]
  have hjoint := fun y0 hy0 =>
    integral_cascade_enrichedLogPartition_truncatedCascadeWeight (ρ := ρ) hN hζ0 hζ1 hmono hf hC h0
      hm hb hb0 (hupd y0 hy0) ht (L := L)
  have hplus := hjoint _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  have hminus := hjoint _ (Set.mem_insert _ _)
  have hzero := hjoint _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  rw [update_eq_self] at hzero
  refine abs_enriched_ghirlandaGuerra_defect_le_of_random_weights hN hf (μ := cascadeLaw(ζ))
    (measurable_truncatedCascadeWeight L) hb hb0 hu hbp hup hs _
    ((memLp_two_cascade_enrichedLogPartition_truncatedCascadeWeight (K := 0) hN hζ0 hζ1 hmono
      hf hC h0 hm hb hb0 (fun _ => by simp) ht).integrable one_le_two) (fun y0 hy0 => ?_) ?_ r₀ hΦ
  · rw [hjoint y0 hy0]
    exact hdev y0 hy0
  · rw [hplus, hminus, hzero]

/-- **The joint Ghirlanda–Guerra defect bound for the model with truncated cascade weights,
averaged over the cascade** (OpenAI, Lemma 5.5 with the deviation bound of the proof of
Proposition 5.1): for every `ε > 0` and all large enough finite leaf sets `L`, the defect for the
mixed monomial `R^{p.1} T^{p.2}`, with all Gibbs averages taken over the cascade and the rest of the
disorder jointly, is at most `(log 2 + Δ² + 3 (√V + 2 √(Var log W) + ε)) / (s u_p b_p²)`. Here `Δ²`
is the second difference in `u p` with step `s` of `cascadeTruncatedMeanLogPartition` and
`V = N h_r + K² ∑ b² + 2 C² N t`. -/
theorem eventually_abs_cascade_enriched_ghirlandaGuerra_defect_le (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h) {b u : ℕ × ℕ → ℝ} (hb : Summable b)
    (hb0 : ∀ q, 0 ≤ b q) {K : ℝ} (hu : ∀ q, |u q| ≤ K) {p : ℕ × ℕ} (hbp : 0 < b p) (hup : 0 < u p)
    {s : ℝ} (hs : 0 < s) (hplusK : |u p + s| ≤ K) (hminusK : |u p - s| ≤ K) {t : ℝ} (ht : 0 ≤ t)
    {ε : ℝ} (hε : 0 < ε) {R : Type*} [Fintype R] [DecidableEq R] (r₀ : R)
    {Φ : ∀ L : Finset (Fin r → ℕ), (R → (Fin N → ℤˣ) × L) → ℝ} (hΦ : ∀ L σ, |Φ L σ| ≤ 1) :
    ∀ᶠ L : Finset (Fin r → ℕ) in atTop,
      |(∫ q, ∫ σ, Φ L (fun i => σ (some i)) *
          (∑ i ∈ univ.erase r₀, overlapMonomial[N, r, p, σ (some r₀), σ (some i)] -
            Fintype.card R * overlapMonomial[N, r, p, σ (some r₀), σ none])
          ∂(Measure.pi fun _ : Option R =>
            enrichedGibbs[N, f, truncatedCascadeWeight L q.1, h, b, u, q.2.1, q.2.2])
          ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L, ρ]))) +
        (∫ q, ∫ σ, Φ L σ ∂(Measure.pi fun _ : R =>
            enrichedGibbs[N, f, truncatedCascadeWeight L q.1, h, b, u, q.2.1, q.2.2])
          ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L, ρ]))) *
        (∫ q, ∫ σ, overlapMonomial[N, r, p, σ 0, σ 1] ∂(Measure.pi fun _ : Fin 2 =>
            enrichedGibbs[N, f, truncatedCascadeWeight L q.1, h, b, u, q.2.1, q.2.2])
          ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L, ρ])))| ≤
      (Real.log 2 + (cascadeTruncatedMeanLogPartition ρ ζ L f b t h (update u p (u p + s)) +
          cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f b t h (update u p (u p - s)) -
          2 * cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f b t h u) +
        3 * (√(N * h (Fin.last r) + K ^ 2 * ∑' q, b q ^ 2 + 2 * (C : ℝ) ^ 2 * (N * t).toNNReal) +
          2 * √(Var[fun u_c => Real.log (∑' α : Fin r → ℕ, ∏ i, leafLabel u_c α i).toReal;
            cascadeLaw(ζ)]) + ε)) / (s * u p * b p ^ 2) := by
  have hupd : ∀ y0, |y0| ≤ K → ∀ q, |update u p y0 q| ≤ K := fun y0 hy0 =>
    (Function.forall_update_iff u fun _ z => |z| ≤ K).2 ⟨hy0, fun q _ => hu q⟩
  have hdev := fun y0 (hy0 : |y0| ≤ K) =>
    eventually_integral_abs_cascade_enrichedLogPartition_sub_le (ρ := ρ) hN hζ0 hζ1 hmono hf hC h0
      hm hb hb0 (hupd y0 hy0) ht hε
  filter_upwards [eventually_finset_mem_atTop (fun _ => 0), hdev _ hminusK, hdev _ hplusK,
    eventually_integral_abs_cascade_enrichedLogPartition_sub_le (ρ := ρ) hN hζ0 hζ1 hmono hf hC h0
      hm hb hb0 hu ht hε] with L hL hdm hdp hd0
  have : Nonempty L := ⟨⟨fun _ => 0, hL⟩⟩
  refine abs_cascade_enriched_ghirlandaGuerra_defect_le hN hζ0 hζ1 hmono hf hC h0 hm hb hb0 hu hbp
    hup hs hplusK hminusK ht (fun y0 hy0 => ?_) r₀ (hΦ L)
  rcases hy0 with rfl | rfl | rfl
  · exact hdm
  · rw [update_eq_self]; exact hd0
  · exact hdp

/-- **The joint Ghirlanda–Guerra defect bound, uniformly on the comparison box** (OpenAI, Lemma 5.5
with the deviation bound of the proof of Proposition 5.1): for every `ε > 0` and all large enough
finite leaf sets `L`, the bound of `abs_cascade_enriched_ghirlandaGuerra_defect_le` holds at every
parameter `x = (t, h, v)` of the box and every coordinate `j` with `1 ≤ v_j - s` and
`v_j + s ≤ 2`, with `D = √(N h_r + 4 ∑ b² + 2 C² N t) + 2 √(Var log W) + ε`. The perturbation is
`u = extend enum v (3/2)`, and `Δ²` is the second difference along the box coordinate `j`. Since the
threshold on `L` does not depend on `x`, the bound applies at minimizers that depend on `L`. -/
theorem eventually_forall_comparisonBox_abs_cascade_enriched_ghirlandaGuerra_defect_le
    (hN : N ≠ 0) {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ))
    {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    {m : ℕ} (enum : Fin m ↪ ℕ × ℕ) {α H ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : Finset (Fin r → ℕ) in atTop, ∀ x ∈ comparisonBox[r, m, α, H], ∀ j : Fin m,
      0 < b (enum j) → ∀ s > 0, 1 ≤ x.2.2 j - s → x.2.2 j + s ≤ 2 →
      ∀ (R : Type u) [Fintype R] [DecidableEq R] (r₀ : R) (Φ : (R → (Fin N → ℤˣ) × L) → ℝ),
      (∀ σ, |Φ σ| ≤ 1) →
      |(∫ q, ∫ σ, Φ (fun i => σ (some i)) *
          (∑ i ∈ univ.erase r₀, overlapMonomial[N, r, enum j, σ (some r₀), σ (some i)] -
            Fintype.card R * overlapMonomial[N, r, enum j, σ (some r₀), σ none])
          ∂(Measure.pi fun _ : Option R => enrichedGibbs[N, f, truncatedCascadeWeight L q.1,
            x.2.1, b, extend enum x.2.2 fun _ => (3 / 2 : ℝ), q.2.1, q.2.2])
          ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * x.1).toNNReal).prod enrichedLaw[N, L, ρ]))) +
        (∫ q, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => enrichedGibbs[N, f,
            truncatedCascadeWeight L q.1, x.2.1, b, extend enum x.2.2 fun _ => (3 / 2 : ℝ), q.2.1,
            q.2.2])
          ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * x.1).toNNReal).prod enrichedLaw[N, L, ρ]))) *
        (∫ q, ∫ σ, overlapMonomial[N, r, enum j, σ 0, σ 1] ∂(Measure.pi fun _ : Fin 2 =>
            enrichedGibbs[N, f, truncatedCascadeWeight L q.1, x.2.1, b,
              extend enum x.2.2 fun _ => (3 / 2 : ℝ), q.2.1, q.2.2])
          ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * x.1).toNNReal).prod enrichedLaw[N, L, ρ])))| ≤
      (Real.log 2 + (cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f b x.1 x.2.1
            (extend enum (update x.2.2 j (x.2.2 j + s)) fun _ => (3 / 2 : ℝ)) +
          cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f b x.1 x.2.1
            (extend enum (update x.2.2 j (x.2.2 j - s)) fun _ => (3 / 2 : ℝ)) -
          2 * cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f b x.1 x.2.1
            (extend enum x.2.2 fun _ => (3 / 2 : ℝ))) +
        3 * (√(N * x.2.1 (Fin.last r) + 2 ^ 2 * ∑' p, b p ^ 2 +
            2 * (C : ℝ) ^ 2 * (N * x.1).toNNReal) +
          2 * √(Var[fun u_c => Real.log (∑' α : Fin r → ℕ, ∏ i, leafLabel u_c α i).toReal;
            cascadeLaw(ζ)]) + ε)) / (s * x.2.2 j * b (enum j) ^ 2) := by
  filter_upwards [eventually_finset_mem_atTop (fun _ => 0),
    eventually_forall_comparisonBox_integral_abs_cascade_enrichedMeanLogPartition_sub_le (ρ := ρ) hN
      hζ0
      hζ1 hmono hf hC hb hb0 enum hε (α := α) (H := H)] with L hL hU x hx j hbj s hs hminus hplus
    R _ _ r₀ Φ hΦ
  have : Nonempty L := ⟨⟨fun _ => 0, hL⟩⟩
  have hv := fun i => hx.2.2 i (Set.mem_univ i)
  have huj : extend enum x.2.2 (fun _ => (3 / 2 : ℝ)) (enum j) = x.2.2 j :=
    enum.injective.extend_apply _ _ _
  have hupd := fun y0 => (enum.injective.extend_update x.2.2 (fun _ => (3 / 2 : ℝ)) j y0).symm
  have hup : 0 < extend enum x.2.2 (fun _ => (3 / 2 : ℝ)) (enum j) := by
    rw [huj]; linarith [(hv j).1]
  have hplusK : |extend enum x.2.2 (fun _ => (3 / 2 : ℝ)) (enum j) + s| ≤ 2 := by
    rw [huj]; exact abs_le.2 ⟨by linarith [(hv j).1], hplus⟩
  have hminusK : |extend enum x.2.2 (fun _ => (3 / 2 : ℝ)) (enum j) - s| ≤ 2 := by
    rw [huj]; exact abs_le.2 ⟨by linarith [(hv j).1], by linarith [(hv j).2]⟩
  have hdefect := abs_cascade_enriched_ghirlandaGuerra_defect_le (ρ := ρ) hN hζ0 hζ1 hmono hf hC
    hx.2.1.1 hx.2.1.2.1 hb hb0 (abs_extend_perturbation_le_two enum hv) hbj hup hs hplusK hminusK
    hx.1.1 (L := L) (D := √(N * x.2.1 (Fin.last r) + 2 ^ 2 * ∑' p, b p ^ 2 +
      2 * (C : ℝ) ^ 2 * (N * x.1).toNNReal) +
        2 * √(Var[fun u_c => Real.log (∑' α : Fin r → ℕ, ∏ i, leafLabel u_c α i).toReal;
          cascadeLaw(ζ)]) + ε) (fun y0 hy0 => ?_) r₀ hΦ
  · rwa [huj, hupd, hupd] at hdefect
  · have hy : y0 ∈ Set.Icc (1 : ℝ) 2 := by
      rw [huj] at hy0
      rcases hy0 with rfl | rfl | rfl
      exacts [⟨hminus, by linarith [(hv j).2]⟩, hv j, ⟨by linarith [(hv j).1], hplus⟩]
    have hz := update_mem_comparisonBox hx j hy
    rw [hupd]
    exact (integral_abs_cascade_enrichedLogPartition_sub_le_add hN hζ0 hζ1 hmono hf hC hz.2.1.1
      hz.2.1.2.1 hb hb0 (abs_extend_perturbation_le_two enum fun i => hz.2.2 i (Set.mem_univ i))
      hz.1.1).trans (by linarith [hU _ hz])

/-- **The joint Ghirlanda–Guerra defect bound at minimizers of the comparison functional**
(OpenAI, Lemma 5.5 with (5.16)): for every `ε > 0` and all large enough finite leaf sets `L`, at
every minimizer `x = (t, h, v)` of `cascadeComparisonFunctional` on the box, and every coordinate
`j` with `1 ≤ v_j - s` and `v_j + s ≤ 2`, the defect for the mixed monomial `R^{p.1} T^{p.2}` with
`p = enum j` is at most `(log 2 + 2 N pen_j s² + 3 D) / (s v_j b_p²)`, where
`D = √(N h_r + 4 ∑ b² + 2 C² N t) + 2 √(Var log W) + ε`. The threshold on `L` does not depend on
the minimizer, which may depend on `L`. -/
theorem eventually_forall_isMinOn_abs_cascade_enriched_ghirlandaGuerra_defect_le
    (hN : N ≠ 0) {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ))
    {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    (q : Fin (r + 1) → ℝ) (S_q V_q δ : ℝ) {m : ℕ} (enum : Fin m ↪ ℕ × ℕ) (pen : Fin m → ℝ)
    {α H ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : Finset (Fin r → ℕ) in atTop, ∀ x ∈ comparisonBox[r, m, α, H],
      IsMinOn (cascadeComparisonFunctional (N := N) ρ ζ L f b q S_q V_q δ enum pen)
        comparisonBox[r, m, α, H] x → ∀ j : Fin m,
      0 < b (enum j) → ∀ s > 0, 1 ≤ x.2.2 j - s → x.2.2 j + s ≤ 2 →
      ∀ (R : Type u) [Fintype R] [DecidableEq R] (r₀ : R) (Φ : (R → (Fin N → ℤˣ) × L) → ℝ),
      (∀ σ, |Φ σ| ≤ 1) →
      |(∫ q, ∫ σ, Φ (fun i => σ (some i)) *
          (∑ i ∈ univ.erase r₀, overlapMonomial[N, r, enum j, σ (some r₀), σ (some i)] -
            Fintype.card R * overlapMonomial[N, r, enum j, σ (some r₀), σ none])
          ∂(Measure.pi fun _ : Option R => enrichedGibbs[N, f, truncatedCascadeWeight L q.1,
            x.2.1, b, extend enum x.2.2 fun _ => (3 / 2 : ℝ), q.2.1, q.2.2])
          ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * x.1).toNNReal).prod enrichedLaw[N, L, ρ]))) +
        (∫ q, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => enrichedGibbs[N, f,
            truncatedCascadeWeight L q.1, x.2.1, b, extend enum x.2.2 fun _ => (3 / 2 : ℝ), q.2.1,
            q.2.2])
          ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * x.1).toNNReal).prod enrichedLaw[N, L, ρ]))) *
        (∫ q, ∫ σ, overlapMonomial[N, r, enum j, σ 0, σ 1] ∂(Measure.pi fun _ : Fin 2 =>
            enrichedGibbs[N, f, truncatedCascadeWeight L q.1, x.2.1, b,
              extend enum x.2.2 fun _ => (3 / 2 : ℝ), q.2.1, q.2.2])
          ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * x.1).toNNReal).prod enrichedLaw[N, L, ρ])))| ≤
      (Real.log 2 + 2 * N * pen j * s ^ 2 +
        3 * (√(N * x.2.1 (Fin.last r) + 2 ^ 2 * ∑' p, b p ^ 2 +
            2 * (C : ℝ) ^ 2 * (N * x.1).toNNReal) +
          2 * √(Var[fun u_c => Real.log (∑' α : Fin r → ℕ, ∏ i, leafLabel u_c α i).toReal;
            cascadeLaw(ζ)]) + ε)) / (s * x.2.2 j * b (enum j) ^ 2) := by
  filter_upwards [eventually_forall_comparisonBox_abs_cascade_enriched_ghirlandaGuerra_defect_le
    (ρ := ρ) hN hζ0 hζ1 hmono hf hC hb hb0 enum hε (α := α) (H := H)] with L hL x hx hmin j hbj s hs
    hminus hplus R _ _ r₀ Φ hΦ
  have hv := hx.2.2 j (Set.mem_univ j)
  have hΔ := second_difference_cascadeTruncatedMeanLogPartition_le hN ζ L f b q S_q V_q δ enum pen
    (isMinOn_iff.1 hmin _ (update_mem_comparisonBox hx j ⟨by linarith [hv.1], hplus⟩))
    (isMinOn_iff.1 hmin _ (update_mem_comparisonBox hx j ⟨hminus, by linarith [hv.2]⟩))
  refine (hL x hx j hbj s hs hminus hplus R r₀ Φ hΦ).trans (div_le_div_of_nonneg_right ?_ ?_)
  · linarith
  · have : 0 < x.2.2 j := by linarith [hv.1]
    positivity

/-- **The joint Ghirlanda–Guerra defect bound at minimizers, with the shifts placed by the
penalty** (OpenAI, Lemma 5.5 with (5.12) and (5.16)): as
`eventually_forall_isMinOn_abs_cascade_enriched_ghirlandaGuerra_defect_le`, but the hypothesis that
`v_j ± s` lies in `[1, 2]` is replaced by `0 < pen_j`, `s ≤ 1/2` and
`2 (∑ b²) / N ≤ pen_j (1/2 - s)²`. At a minimizer the penalty is at most `2 (∑ b²) / N`
(`sum_penalty_le_of_le_cascadeComparisonFunctional`), so `|v_j - 3/2| ≤ 1/2 - s`. -/
theorem eventually_forall_isMinOn_abs_cascade_enriched_ghirlandaGuerra_defect_le_of_penalty
    (hN : N ≠ 0) {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ))
    {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    (q : Fin (r + 1) → ℝ) (S_q V_q δ : ℝ) {m : ℕ} (enum : Fin m ↪ ℕ × ℕ) {pen : Fin m → ℝ}
    (hpen : ∀ i, 0 ≤ pen i) {α H ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : Finset (Fin r → ℕ) in atTop, ∀ x ∈ comparisonBox[r, m, α, H],
      IsMinOn (cascadeComparisonFunctional (N := N) ρ ζ L f b q S_q V_q δ enum pen)
        comparisonBox[r, m, α, H] x → ∀ j : Fin m, 0 < b (enum j) → 0 < pen j →
      ∀ s > 0, s ≤ 1 / 2 →
      2 * (∑' p, b p ^ 2) / N ≤ pen j * (1 / 2 - s) ^ 2 →
      ∀ (R : Type u) [Fintype R] [DecidableEq R] (r₀ : R) (Φ : (R → (Fin N → ℤˣ) × L) → ℝ),
      (∀ σ, |Φ σ| ≤ 1) →
      |(∫ q, ∫ σ, Φ (fun i => σ (some i)) *
          (∑ i ∈ univ.erase r₀, overlapMonomial[N, r, enum j, σ (some r₀), σ (some i)] -
            Fintype.card R * overlapMonomial[N, r, enum j, σ (some r₀), σ none])
          ∂(Measure.pi fun _ : Option R => enrichedGibbs[N, f, truncatedCascadeWeight L q.1,
            x.2.1, b, extend enum x.2.2 fun _ => (3 / 2 : ℝ), q.2.1, q.2.2])
          ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * x.1).toNNReal).prod enrichedLaw[N, L, ρ]))) +
        (∫ q, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => enrichedGibbs[N, f,
            truncatedCascadeWeight L q.1, x.2.1, b, extend enum x.2.2 fun _ => (3 / 2 : ℝ), q.2.1,
            q.2.2])
          ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * x.1).toNNReal).prod enrichedLaw[N, L, ρ]))) *
        (∫ q, ∫ σ, overlapMonomial[N, r, enum j, σ 0, σ 1] ∂(Measure.pi fun _ : Fin 2 =>
            enrichedGibbs[N, f, truncatedCascadeWeight L q.1, x.2.1, b,
              extend enum x.2.2 fun _ => (3 / 2 : ℝ), q.2.1, q.2.2])
          ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * x.1).toNNReal).prod enrichedLaw[N, L, ρ])))| ≤
      (Real.log 2 + 2 * N * pen j * s ^ 2 +
        3 * (√(N * x.2.1 (Fin.last r) + 2 ^ 2 * ∑' p, b p ^ 2 +
            2 * (C : ℝ) ^ 2 * (N * x.1).toNNReal) +
          2 * √(Var[fun u_c => Real.log (∑' α : Fin r → ℕ, ∏ i, leafLabel u_c α i).toReal;
            cascadeLaw(ζ)]) + ε)) / (s * x.2.2 j * b (enum j) ^ 2) := by
  filter_upwards [eventually_finset_mem_atTop (fun _ => 0),
    eventually_forall_isMinOn_abs_cascade_enriched_ghirlandaGuerra_defect_le (ρ := ρ) hN hζ0 hζ1
      hmono hf hC
      hb hb0 q S_q V_q δ enum pen hε (α := α) (H := H)] with L hL hdef x hx hmin j hbj hpj
    s hs hs2 hB R _ _ r₀ Φ hΦ
  have : Nonempty L := ⟨⟨_, hL⟩⟩
  have hsum := sum_penalty_le_of_le_cascadeComparisonFunctional hN hζ0 hζ1 hmono hf hC hb hb0 q
    S_q V_q δ enum pen hx
    (isMinOn_iff.1 hmin _ ⟨hx.1, hx.2.1, fun _ _ => ⟨by norm_num, by norm_num⟩⟩)
  have hj : pen j * (x.2.2 j - 3 / 2) ^ 2 ≤ pen j * (1 / 2 - s) ^ 2 :=
    ((single_le_sum (fun i _ => mul_nonneg (hpen i) (sq_nonneg _)) (mem_univ j)).trans
      hsum).trans hB
  have hv := abs_le.1 (abs_le_of_sq_le_sq (le_of_mul_le_mul_left hj hpj) (by linarith))
  exact hdef x hx hmin j hbj s hs (by linarith [hv.1]) (by linarith [hv.2]) R r₀ Φ hΦ

/-- **The joint Ghirlanda–Guerra defect of the law of the overlap arrays at minimizers** (OpenAI,
Lemma 5.5, before the limit): for every `ε > 0` and all large enough finite leaf sets `L`, at every
minimizer `x = (t, h, v)` of `cascadeComparisonFunctional` on the box and every coordinate `j`
satisfying the conditions of
`eventually_forall_isMinOn_abs_cascade_enriched_ghirlandaGuerra_defect_le_of_penalty`, let `Λ` be
the law of the array of pairs `(R(σˡ, σˡ'), T(γˡ, γˡ'))` of spin and tree overlaps of a sample from
the Gibbs measure, averaged over the cascade and the rest of the disorder. Then the two sides of the
joint Ghirlanda–Guerra identity for a monomial in the entries of the first `n` replicas and
`R^{p₁} T^{p₂}`, `p = enum j`, differ by at most the bound of that theorem. This is the input of
`ghirlandaGuerra_prod_of_tendsto`. -/
theorem eventually_forall_isMinOn_abs_overlapArray_ghirlandaGuerra_defect_le
    (hN : N ≠ 0) {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ))
    {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    (q : Fin (r + 1) → ℝ) (S_q V_q δ : ℝ) {m : ℕ} (enum : Fin m ↪ ℕ × ℕ) {pen : Fin m → ℝ}
    (hpen : ∀ i, 0 ≤ pen i) {α H ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : Finset (Fin r → ℕ) in atTop, ∀ x ∈ comparisonBox[r, m, α, H],
      IsMinOn (cascadeComparisonFunctional (N := N) ρ ζ L f b q S_q V_q δ enum pen)
        comparisonBox[r, m, α, H] x → ∀ j : Fin m, 0 < b (enum j) → 0 < pen j →
      ∀ s > 0, s ≤ 1 / 2 → 2 * (∑' p, b p ^ 2) / N ≤ pen j * (1 / 2 - s) ^ 2 →
      ∀ Λ : Measure (ℕ → ℕ → ℝ × ℝ),
      Λ = (((cascadeLaw(ζ).prod ((poissonMeasure (N * x.1).toNNReal).prod
        enrichedLaw[N, L, ρ])).bind
        fun q => Measure.infinitePi fun _ : ℕ => enrichedGibbs[N, f, truncatedCascadeWeight L q.1,
          x.2.1, b, extend enum x.2.2 fun _ => (3 / 2 : ℝ), q.2.1, q.2.2]).map
        enrichedOverlapArray[N, r]) →
      ∀ (n : ℕ) (k : Fin n) (m₁ m₂ : {p : Fin n × Fin n // p.1 ≠ p.2} → ℕ),
      |n * ∫ B, (∏ e, (offDiag[n, B] e).1 ^ m₁ e * (offDiag[n, B] e).2 ^ m₂ e) *
            ((B k n).1 ^ (enum j).1 * (B k n).2 ^ (enum j).2) ∂Λ -
          ((∫ B, ∏ e, (offDiag[n, B] e).1 ^ m₁ e * (offDiag[n, B] e).2 ^ m₂ e ∂Λ) *
            (∫ B, (B 0 1).1 ^ (enum j).1 * (B 0 1).2 ^ (enum j).2 ∂Λ) +
          ∑ k' ∈ univ.erase k, ∫ B, (∏ e, (offDiag[n, B] e).1 ^ m₁ e *
            (offDiag[n, B] e).2 ^ m₂ e) * ((B k k').1 ^ (enum j).1 * (B k k').2 ^ (enum j).2) ∂Λ)| ≤
      (Real.log 2 + 2 * N * pen j * s ^ 2 +
        3 * (√(N * x.2.1 (Fin.last r) + 2 ^ 2 * ∑' p, b p ^ 2 +
            2 * (C : ℝ) ^ 2 * (N * x.1).toNNReal) +
          2 * √(Var[fun u_c => Real.log (∑' α : Fin r → ℕ, ∏ i, leafLabel u_c α i).toReal;
            cascadeLaw(ζ)]) + ε)) / (s * x.2.2 j * b (enum j) ^ 2) := by
  filter_upwards [eventually_finset_mem_atTop (fun _ => 0),
    eventually_forall_isMinOn_abs_cascade_enriched_ghirlandaGuerra_defect_le_of_penalty (ρ := ρ) hN
      hζ0 hζ1
      hmono hf hC hb hb0 q S_q V_q δ enum hpen hε (α := α) (H := H)] with L hL0 hL x hx hmin j hbj
    hpj s hs hs2 hB Λ hΛ n k m₁ m₂
  have : Nonempty L := ⟨⟨_, hL0⟩⟩
  have e := integral_pi_ghirlandaGuerra_defect_eq
    (measurable_enrichedGibbs_uncurry hf (measurable_truncatedCascadeWeight L) x.2.1 b
      (extend enum x.2.2 fun _ => (3 / 2 : ℝ)))
    (K := enrichedOverlap[N, r])
    (measurable_of_finite _) hΛ k (f := fun z => ∏ e, (z e).1 ^ m₁ e * (z e).2 ^ m₂ e)
    (ψ := fun z : ℝ × ℝ => z.1 ^ (enum j).1 * z.2 ^ (enum j).2) (by fun_prop) (by fun_prop)
    (C := 1) (D := 1)
    (fun σ => abs_prod_pow_mul_pow_le_one _ (fun e _ => (abs_enrichedOverlap_le_one _ _).1)
      (fun e _ => (abs_enrichedOverlap_le_one _ _).2) _ _)
    (fun a a' => abs_pow_mul_pow_le_one (abs_enrichedOverlap_le_one a a').1
      (abs_enrichedOverlap_le_one a a').2 _ _)
  rw [← abs_neg, ← e]
  have h := hL x hx hmin j hbj hpj s hs hs2 hB (Fin n) k
    (fun σ => ∏ e : {p : Fin n × Fin n // p.1 ≠ p.2},
      ((N : ℝ)⁻¹ * ((fun i => (((σ e.val.1).1 i : ℤ) : ℝ)) ⬝ᵥ
        fun i => (((σ e.val.2).1 i : ℤ) : ℝ))) ^ m₁ e *
      (((Fin.prefixOverlap (σ e.val.1).2.val (σ e.val.2).2.val : ℕ) + 1 : ℝ) / (r + 1)) ^ m₂ e)
    (fun σ => abs_prod_pow_mul_pow_le_one _ (fun e _ => (abs_enrichedOverlap_le_one _ _).1)
      (fun e _ => (abs_enrichedOverlap_le_one _ _).2) _ _)
  simp only [Fintype.card_fin] at h
  exact h

end SpinGlasses
