/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SmoothedPosPart
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SoftThresholdStateEvolution
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.HazardLipschitz
public import LeanMachineLearning.ForMathlib.Topology.Order.ParametricRoot
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.Moments
public import TauCeti.Probability.Distributions.Gaussian.PDF

/-!
# Calibration of the threshold of the lasso

State evolution is indexed by the threshold `α` of approximate message passing, the lasso by its
penalty `λ`. The two are related by `λ = ατ (1 - δ⁻¹ P(ατ < |X + τZ|))`, where `τ` solves the
state evolution equation for `α`. This file shows that every penalty `λ > 0` is attained: the two
equations have a solution `α, τ > 0`.

For `α` with `r_α 0 < δ` the solution `τ` is unique and depends continuously on `α`. The right side
of the calibration equation exceeds `λ` for large `α`, and falls below `λ` at the other end: for
`δ < 1` because `τ → ∞` there and the factor in parentheses becomes negative, and for `δ ≥ 1`
because `ατ → 0` as `α → 0`. Only the second case uses a moment of the signal.

## Main results

* `TauCeti.softThresholdRisk_zero_lt_two_mul_measureReal_Ioi`: `r_α 0 < 2 P(Z > α)`.
* `ProbabilityTheory.exists_softThreshold_stateEvolution_calibration`: every `λ > 0` is attained.

## References

* M. Bayati and A. Montanari, *The LASSO risk for Gaussian matrices*, IEEE Trans. Inform. Theory 58,
  2012, Proposition 1.4.
* D. Donoho, A. Maleki and A. Montanari, *The noise-sensitivity phase transition in compressed
  sensing*, IEEE Trans. Inform. Theory 57, 2011.
* S. Mei, *Mean field asymptotics in high-dimensional statistics*, STAT 260 lecture notes,
  UC Berkeley, 2021, Lecture 12.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace TauCeti

/-- The risk of soft thresholding is measurable in the mean. -/
theorem measurable_softThresholdRisk (lam : ℝ) : Measurable (softThresholdRisk lam) := by
  have h : StronglyMeasurable (Function.uncurry fun θ z : ℝ =>
      (softThreshold lam (θ + z) - θ) ^ 2) := by
    refine Measurable.stronglyMeasurable ?_
    exact (((measurable_softThreshold lam).comp (measurable_fst.add measurable_snd)).sub
      measurable_fst).pow_const 2
  simpa only [← softThresholdRisk_def] using
    (h.integral_prod_right (ν := gaussianReal 0 1)).measurable

/-- The risk of soft thresholding at the origin is the second moment of `(|Z| - α)₊`. -/
theorem softThresholdRisk_zero_eq_integral_sq_max {α : ℝ} (hα : 0 ≤ α) :
    softThresholdRisk α 0 = ∫ z, max (|z| - α) 0 ^ 2 ∂gaussianReal 0 1 := by
  rw [softThresholdRisk_def]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change (softThreshold α (0 + z) - 0) ^ 2 = max (|z| - α) 0 ^ 2
  rw [zero_add, sub_zero, softThreshold_def, mul_pow]
  rcases eq_or_ne z 0 with rfl | hz
  · simp [hα]
  · rcases Real.sign_apply_eq_of_ne_zero z hz with h | h <;> simp [h]

/-- The risk of soft thresholding at the origin decreases with the threshold. -/
theorem antitoneOn_softThresholdRisk_zero :
    AntitoneOn (fun α => softThresholdRisk α 0) (Ici 0) := by
  intro a (ha : 0 ≤ a) b (hb : 0 ≤ b) hab
  have hint (c : ℝ) (hc : 0 ≤ c) :
      Integrable (fun z => max (|z| - c) 0 ^ 2) (gaussianReal 0 1) := by
    refine ((memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq).mono'
      (by fun_prop) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), id, ← sq_abs z]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) (abs_nonneg _)) 2
  simp only [softThresholdRisk_zero_eq_integral_sq_max ha,
    softThresholdRisk_zero_eq_integral_sq_max hb]
  exact integral_mono (hint b hb) (hint a ha) fun z =>
    pow_le_pow_left₀ (le_max_right _ _) (max_le_max (by linarith) le_rfl) 2

/-- Near threshold `0` the risk of soft thresholding at the origin drops at least linearly. -/
theorem exists_pos_forall_mul_le_one_sub_softThresholdRisk_zero :
    ∃ c : ℝ, 0 < c ∧ ∀ α ∈ Icc 0 c, α * c ≤ 1 - softThresholdRisk α 0 := by
  have habs : Integrable (fun z : ℝ => |z|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal' 1 (by norm_num)).integrable le_rfl).abs
  have hm : 0 < ∫ z, |z| ∂gaussianReal 0 1 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    refine (integral_pos_iff_support_of_nonneg (fun z => abs_nonneg z) habs).2 ?_
    have : Function.support (fun z : ℝ => |z|) = {0}ᶜ := by
      ext z
      simp
    rw [this, prob_compl_eq_one_sub (measurableSet_singleton _), measure_singleton, tsub_zero]
    exact one_pos
  set m := ∫ z, |z| ∂gaussianReal 0 1
  refine ⟨m / 2, half_pos hm, fun α hα => ?_⟩
  have hsq : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq
  have hη : Integrable (fun z => max (|z| - α) 0 ^ 2) (gaussianReal 0 1) := by
    refine hsq.mono' (by fun_prop) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs z]
    exact pow_le_pow_left₀ (le_max_right _ _)
      (max_le (by linarith [hα.1]) (abs_nonneg _)) 2
  have hpt (z : ℝ) : α * (|z| - α) ≤ z ^ 2 - max (|z| - α) 0 ^ 2 := by
    rw [← sq_abs z]
    rcases le_total α |z| with h | h
    · rw [max_eq_left (sub_nonneg.2 h)]
      nlinarith [hα.1]
    · rw [max_eq_right (sub_nonpos.2 h)]
      nlinarith [hα.1, sq_nonneg |z|]
  have key : α * (m - α) ≤ 1 - softThresholdRisk α 0 := by
    have h : ∫ z, α * (|z| - α) ∂gaussianReal 0 1 ≤
        ∫ z, (z ^ 2 - max (|z| - α) 0 ^ 2) ∂gaussianReal 0 1 :=
      integral_mono ((habs.sub (integrable_const α)).const_mul α) (hsq.sub hη) hpt
    rw [integral_const_mul, integral_sub habs (integrable_const α), integral_sub hsq hη,
      TauCeti.Probability.integral_sq_gaussianReal,
      ← softThresholdRisk_zero_eq_integral_sq_max hα.1] at h
    simpa using h
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith [hα.2]) hα.1) key

/-- **The risk of soft thresholding at the origin is below the probability of not thresholding.**
For `α > 0` one has `r_α 0 < 2 P(Z > α)`. -/
theorem softThresholdRisk_zero_lt_two_mul_measureReal_Ioi {α : ℝ} (hα : 0 < α) :
    softThresholdRisk α 0 < 2 * (gaussianReal 0 1).real (Ioi α) := by
  set p := gaussianPDFReal 0 1 with hp
  have hint (f : ℝ → ℝ) (hf : Integrable f (gaussianReal 0 1)) :
      IntegrableOn (fun z => p z * f z) (Ioi α) := by
    refine Integrable.integrableOn ?_
    simpa [smul_eq_mul] using
      (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        (μ := 0) (v := 1) one_ne_zero).1 hf
  have h1 : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 1 (by norm_num)).integrable le_rfl
  have h2 : Integrable (fun z : ℝ => (z - α) ^ 2) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal' 2 (by norm_num)).sub (memLp_const α)).integrable_sq
  -- the antiderivative `-p z (z - 2α)` of `p z ((z - α)² - 1 - α²)`
  have hderiv (z : ℝ) : HasDerivAt (fun z => -p z * (z - 2 * α))
      (p z * ((z - α) ^ 2 - (1 + α ^ 2))) z := by
    have h := (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 z).neg.mul
      ((hasDerivAt_id z).sub_const (2 * α))
    refine h.congr_deriv ?_
    simp only [sub_zero, NNReal.coe_one, div_one, Pi.neg_apply, id, hp]
    ring
  have hf' : IntegrableOn (fun z => p z * ((z - α) ^ 2 - (1 + α ^ 2))) (Ioi α) :=
    hint _ (h2.sub (integrable_const (1 + α ^ 2)))
  have hf : IntegrableOn (fun z => -p z * (z - 2 * α)) (Ioi α) := by
    refine (hint _ (h1.sub (integrable_const (2 * α)))).neg.congr (ae_of_all _ fun z => ?_)
    simp [neg_mul]
  have hlim := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun z _ => hderiv z) hf' hf
  have hparts := integral_Ioi_of_hasDerivAt_of_tendsto' (fun z _ => hderiv z) hf' hlim
  have hQ : ∫ z in Ioi α, p z = (gaussianReal 0 1).real (Ioi α) :=
    (TauCeti.Probability.measureReal_gaussianReal_eq_setIntegral 0 one_ne_zero _).symm
  have hsplit : ∫ z in Ioi α, p z * (z - α) ^ 2 =
      -(α * p α) * (-1) * (-1) + (1 + α ^ 2) * (gaussianReal 0 1).real (Ioi α) := by
    have hP : IntegrableOn p (Ioi α) := (integrable_gaussianPDFReal 0 1).integrableOn
    have h : ∫ z in Ioi α, p z * (z - α) ^ 2 =
        (∫ z in Ioi α, p z * ((z - α) ^ 2 - (1 + α ^ 2))) + ∫ z in Ioi α, (1 + α ^ 2) * p z := by
      rw [← integral_add hf' (hP.const_mul _)]
      exact integral_congr_ae (ae_of_all _ fun z => by
        change p z * (z - α) ^ 2 = p z * ((z - α) ^ 2 - (1 + α ^ 2)) + (1 + α ^ 2) * p z
        ring)
    rw [h, hparts, integral_const_mul, hQ]
    ring
  have hr : softThresholdRisk α 0 = 2 * ∫ z in Ioi α, p z * (z - α) ^ 2 := by
    have h := softThresholdRisk_sub_sq_eq hα.le 0
    simp only [sub_zero, add_zero, zero_pow two_ne_zero] at h
    rw [h, two_mul]
  have hmills : (gaussianReal 0 1).real (Ioi α) < p α / α := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real]
    exact TauCeti.Probability.one_sub_cdf_gaussianReal_lt_gaussianPDFReal_div hα
  rw [lt_div_iff₀ hα] at hmills
  rw [hr, hsplit]
  nlinarith [mul_lt_mul_of_pos_left hmills hα]

/-- The risk of soft thresholding is jointly continuous in the threshold and the mean. -/
theorem continuousOn_uncurry_softThresholdRisk :
    ContinuousOn (fun p : ℝ × ℝ => softThresholdRisk p.1 p.2) (Ici 0 ×ˢ univ) := by
  intro q hq
  simp only [ContinuousWithinAt, softThresholdRisk_def]
  have hη (z : ℝ) : ContinuousOn (fun p : ℝ × ℝ => (softThreshold p.1 (p.2 + z) - p.2) ^ 2)
      (Ici 0 ×ˢ univ) := by
    have h : Continuous fun p : ℝ × ℝ =>
        (max (p.2 + z - p.1) 0 - max (-(p.2 + z) - p.1) 0 - p.2) ^ 2 := by fun_prop
    refine h.continuousOn.congr fun p hp => ?_
    simp only [softThreshold_eq_max_sub_max (mem_prod.1 hp).1]
  refine tendsto_integral_filter_of_dominated_convergence (fun z => (q.1 + 1 + |z|) ^ 2)
    (Eventually.of_forall fun p => (integrable_softThreshold_add_sub_sq _ _ _ _ _).1) ?_ ?_
    (ae_of_all _ fun z => hη z q hq)
  · have h : ∀ᶠ p : ℝ × ℝ in 𝓝[Ici 0 ×ˢ univ] q, p.1 < q.1 + 1 :=
      mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_fst continuous_const).mem_nhds (lt_add_one q.1))
    filter_upwards [h, self_mem_nhdsWithin] with p hp hp0
    refine ae_of_all _ fun z => ?_
    have hp1 : 0 ≤ p.1 := (mem_prod.1 hp0).1
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have h1 := abs_sub_softThreshold_le p.1 (p.2 + z)
    rw [abs_of_nonneg hp1, abs_sub_comm] at h1
    have h2 : softThreshold p.1 (p.2 + z) - p.2 =
        (softThreshold p.1 (p.2 + z) - (p.2 + z)) + z := by ring
    rw [h2]
    exact (abs_add_le _ _).trans (by linarith)
  · exact ((memLp_const (q.1 + 1)).add
      ((memLp_id_gaussianReal' 2 (by norm_num)).norm)).integrable_sq

/-- The risk of soft thresholding of a rescaled random signal is integrable. -/
theorem integrable_softThresholdRisk_mul {μ : Measure ℝ} [IsFiniteMeasure μ] {α : ℝ} (hα : 0 ≤ α)
    (u : ℝ) : Integrable (fun x => softThresholdRisk α (u * x)) μ := by
  refine Integrable.of_bound ((measurable_softThresholdRisk α).comp
    (measurable_const_mul u)).aestronglyMeasurable (1 + α ^ 2) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (softThresholdRisk_nonneg _ _)]
  exact softThresholdRisk_le_one_add_sq hα _

/-- At large thresholds the risk of soft thresholding at the origin is arbitrarily small. -/
theorem eventually_softThresholdRisk_zero_lt {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ α : ℝ in atTop, 0 ≤ α ∧ softThresholdRisk α 0 < δ := by
  have h : Tendsto (fun α : ℝ => Real.exp (-α ^ 2 / 2)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero)).atBot_div_const two_pos
  filter_upwards [eventually_ge_atTop 0, h.eventually_lt_const hδ] with α h0 h1
  exact ⟨h0, (softThresholdRisk_zero_le h0).trans_lt h1⟩

end TauCeti

namespace ProbabilityTheory

open TauCeti

/-- The probability that a shifted standard Gaussian exceeds a threshold in absolute value. -/
theorem measureReal_gaussianReal_lt_abs_add {α : ℝ} (hα : 0 ≤ α) (θ : ℝ) :
    (gaussianReal 0 1).real {z | α < |θ + z|} =
      1 - cdf (gaussianReal 0 1) (α - θ) + cdf (gaussianReal 0 1) (-α - θ) := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h : {z : ℝ | α < |θ + z|} = Ioi (α - θ) ∪ Iio (-α - θ) := by
    ext z
    simp only [mem_ofPred_eq, lt_abs, mem_union, mem_Ioi, mem_Iio]
    refine or_congr ?_ ?_ <;> constructor <;> intro h <;> linarith
  have hd : Disjoint (Ioi (α - θ)) (Iio (-α - θ)) :=
    disjoint_left.2 fun z (hz : α - θ < z) (hz' : z < -α - θ) => by linarith
  rw [h, measureReal_union hd measurableSet_Iio, ← compl_Iic,
    probReal_compl_eq_one_sub measurableSet_Iic, cdf_eq_real, cdf_eq_real,
    measureReal_congr (Iio_ae_eq_Iic (μ := gaussianReal 0 1))]

/-- The two-sided Gaussian tail is twice the one-sided tail. -/
theorem measureReal_gaussianReal_lt_abs {α : ℝ} (hα : 0 ≤ α) :
    (gaussianReal 0 1).real {z | α < |z|} = 2 * (gaussianReal 0 1).real (Ioi α) := by
  have h := measureReal_gaussianReal_lt_abs_add hα 0
  simp only [zero_add, sub_zero] at h
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hsym : cdf (gaussianReal 0 1) (-α) = (gaussianReal 0 1).real (Ioi α) := by
    rw [← measureReal_gaussianReal_Ici_neg, neg_neg,
      measureReal_congr (Ioi_ae_eq_Ici (μ := gaussianReal 0 1))]
  rw [h, hsym, two_mul, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, cdf_eq_real]

private theorem continuousOn_measureReal_gaussianReal_lt_abs_add :
    ContinuousOn (fun p : ℝ × ℝ => (gaussianReal 0 1).real {z | p.1 < |p.2 + z|})
      (Ici 0 ×ˢ univ) := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hc := MeasureTheory.Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)
  have h : Continuous fun p : ℝ × ℝ =>
      1 - cdf (gaussianReal 0 1) (p.1 - p.2) + cdf (gaussianReal 0 1) (-p.1 - p.2) := by fun_prop
  exact h.continuousOn.congr fun p hp => measureReal_gaussianReal_lt_abs_add (mem_prod.1 hp).1 _

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {σ δ : ℝ}

private theorem continuousOn_integral_softThresholdRisk_mul :
    ContinuousOn (fun p : ℝ × ℝ => ∫ x, softThresholdRisk p.1 (p.2 * x) ∂μ)
      (Ici 0 ×ˢ univ) := by
  intro q hq
  have hc (x : ℝ) : ContinuousOn (fun p : ℝ × ℝ => softThresholdRisk p.1 (p.2 * x))
      (Ici 0 ×ˢ univ) :=
    continuousOn_uncurry_softThresholdRisk.comp
      (continuous_fst.prodMk (continuous_snd.mul continuous_const)).continuousOn
      fun p hp => ⟨(mem_prod.1 hp).1, mem_univ _⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1 + (q.1 + 1) ^ 2)
    (Eventually.of_forall fun p => ?_) ?_ (integrable_const _) (ae_of_all _ fun x => hc x q hq)
  · exact ((measurable_softThresholdRisk p.1).comp
      (measurable_const_mul p.2)).aestronglyMeasurable
  · have h : ∀ᶠ p : ℝ × ℝ in 𝓝[Ici 0 ×ˢ univ] q, p.1 < q.1 + 1 :=
      mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_fst continuous_const).mem_nhds (lt_add_one q.1))
    filter_upwards [h, self_mem_nhdsWithin] with p hp hp0
    refine ae_of_all _ fun x => ?_
    have hp1 : 0 ≤ p.1 := (mem_prod.1 hp0).1
    rw [Real.norm_eq_abs, abs_of_nonneg (softThresholdRisk_nonneg _ _)]
    exact (softThresholdRisk_le_one_add_sq hp1 _).trans (by gcongr)

private theorem continuousOn_integral_measureReal_lt_abs_add_mul :
    ContinuousOn (fun p : ℝ × ℝ => ∫ x, (gaussianReal 0 1).real {z | p.1 < |p.2 * x + z|} ∂μ)
      (Ici 0 ×ˢ univ) := by
  intro q hq
  have hc (x : ℝ) : ContinuousOn
      (fun p : ℝ × ℝ => (gaussianReal 0 1).real {z | p.1 < |p.2 * x + z|}) (Ici 0 ×ˢ univ) :=
    continuousOn_measureReal_gaussianReal_lt_abs_add.comp
      (continuous_fst.prodMk (continuous_snd.mul continuous_const)).continuousOn
      fun p hp => ⟨(mem_prod.1 hp).1, mem_univ _⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun p => ?_) (Eventually.of_forall fun p => ae_of_all _ fun x => ?_)
    (integrable_const _) (ae_of_all _ fun x => hc x q hq)
  · have hs : MeasurableSet {w : ℝ × ℝ | p.1 < |p.2 * w.1 + w.2|} :=
      measurableSet_lt measurable_const (by fun_prop)
    exact (measurable_measure_prodMk_left hs).ennreal_toReal.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one

/-- If `τ α ≥ σ` for large `α`, then the probability of not thresholding the signal tends to `0`. -/
private theorem tendsto_integral_measureReal_lt_abs_add_mul_atTop (hσ : 0 < σ) {τ : ℝ → ℝ}
    (hτ : ∀ᶠ α in atTop, σ ≤ τ α) :
    Tendsto (fun α => ∫ x, (gaussianReal 0 1).real {z | α < |(τ α)⁻¹ * x + z|} ∂μ)
      atTop (𝓝 0) := by
  suffices h : Tendsto (fun α => ∫ x, (gaussianReal 0 1).real {z | α < |(τ α)⁻¹ * x + z|} ∂μ)
      atTop (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂μ)) by rwa [integral_zero] at h
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun α => ?_) (Eventually.of_forall fun α => ae_of_all _ fun x => ?_)
    (integrable_const _) (ae_of_all _ fun x => ?_)
  · have hs : MeasurableSet {w : ℝ × ℝ | α < |(τ α)⁻¹ * w.1 + w.2|} :=
      measurableSet_lt measurable_const (by fun_prop)
    exact (measurable_measure_prodMk_left hs).ennreal_toReal.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  set B := σ⁻¹ * |x|
  have hlim : Tendsto (fun α => 1 - cdf (gaussianReal 0 1) (α - B) +
      cdf (gaussianReal 0 1) (-α + B)) atTop (𝓝 (1 - 1 + 0)) := by
    refine (tendsto_const_nhds.sub ((tendsto_cdf_atTop _).comp ?_)).add
      ((tendsto_cdf_atBot _).comp ?_)
    · exact tendsto_atTop_add_const_right _ (-B) tendsto_id
    · exact tendsto_atBot_add_const_right _ B tendsto_neg_atTop_atBot
  rw [sub_self, add_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hlim
  filter_upwards [hτ, eventually_ge_atTop 0] with α hα hα0
  have hθ : |(τ α)⁻¹ * x| ≤ B := by
    rw [abs_mul, abs_inv, abs_of_pos (hσ.trans_le hα)]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hσ hα) (abs_nonneg _)
  rw [measureReal_gaussianReal_lt_abs_add hα0]
  have h1 := monotone_cdf (gaussianReal 0 1)
    (show α - B ≤ α - (τ α)⁻¹ * x by linarith [(abs_le.1 hθ).2])
  have h2 := monotone_cdf (gaussianReal 0 1)
    (show -α - (τ α)⁻¹ * x ≤ -α + B by linarith [(abs_le.1 hθ).1])
  linarith

/-- The solution of the rescaled state evolution equation, at thresholds with `r_α 0 < δ`. -/
private theorem exists_softThreshold_stateEvolution_solution (hσ : 0 < σ) (hδ : 0 < δ) :
    ∃ τ : ℝ → ℝ, ∀ α, 0 ≤ α → softThresholdRisk α 0 < δ → 0 < τ α ∧
      σ ^ 2 / τ α ^ 2 + ∫ x, δ⁻¹ * softThresholdRisk α ((τ α)⁻¹ * x) ∂μ = 1 := by
  have h (α : ℝ) : ∃ τ : ℝ, 0 ≤ α → softThresholdRisk α 0 < δ → 0 < τ ∧
      σ ^ 2 / τ ^ 2 + ∫ x, δ⁻¹ * softThresholdRisk α (τ⁻¹ * x) ∂μ = 1 := by
    by_cases hα : 0 ≤ α ∧ softThresholdRisk α 0 < δ
    swap
    · exact ⟨0, fun h1 h2 => (hα ⟨h1, h2⟩).elim⟩
    obtain ⟨τ, ⟨hτ, heq⟩, -⟩ :=
      (existsUnique_softThreshold_stateEvolution_iff (μ := μ) hσ hδ hα.1).2 hα.2
    refine ⟨τ, fun _ _ => ⟨hτ, ?_⟩⟩
    simp only [integral_sq_softThreshold_mul_add_mul_sub hτ, integral_const_mul] at heq
    rw [integral_const_mul]
    field_simp at heq ⊢
    linear_combination heq
  choose τ hτ using h
  exact ⟨τ, hτ⟩

/-- The solution of the state evolution equation depends continuously on the threshold. -/
private theorem continuousOn_softThresholdStateEvolution_root (hσ : 0 < σ) (hδ : 0 < δ)
    {τ : ℝ → ℝ} (hτ : ∀ α, 0 ≤ α → softThresholdRisk α 0 < δ → 0 < τ α ∧
      σ ^ 2 / τ α ^ 2 + ∫ x, δ⁻¹ * softThresholdRisk α ((τ α)⁻¹ * x) ∂μ = 1) :
    ContinuousOn τ {α | 0 ≤ α ∧ softThresholdRisk α 0 < δ} := by
  refine continuousOn_of_strictAntiOn_apply_eq (t := Ioi 0) (c := 1) isOpen_Ioi
    (f := fun α t => σ ^ 2 / t ^ 2 + ∫ x, δ⁻¹ * softThresholdRisk α (t⁻¹ * x) ∂μ)
    (fun α hα => ?_) (fun t _ => ?_) fun α hα => hτ α hα.1 hα.2
  · refine strictAntiOn_sq_div_add_integral (ρ := fun θ => δ⁻¹ * softThresholdRisk α θ)
      (fun c hc x => ?_) hσ fun t => ?_
    · refine mul_le_mul_of_nonneg_left (softThresholdRisk_le_of_abs_le hα.1 ?_) (inv_nonneg.2 hδ.le)
      rw [smul_eq_mul, abs_mul, abs_of_nonneg hc.1]
      exact mul_le_of_le_one_left (abs_nonneg x) hc.2
    · exact (integrable_softThresholdRisk_mul hα.1 t⁻¹).const_mul _
  · simp only [integral_const_mul]
    exact continuousOn_const.add (continuousOn_const.mul
      (continuousOn_integral_softThresholdRisk_mul.comp
        (continuousOn_id.prodMk continuousOn_const) fun α hα => ⟨hα.1, mem_univ _⟩))

/-- For large thresholds the calibrated penalty exceeds any bound. -/
private theorem eventually_calibration_gt (hσ : 0 < σ) (hδ : 0 < δ) {lam : ℝ} {τ : ℝ → ℝ}
    (hτ : ∀ α, 0 ≤ α → softThresholdRisk α 0 < δ → 0 < τ α ∧
      σ ^ 2 / τ α ^ 2 + ∫ x, δ⁻¹ * softThresholdRisk α ((τ α)⁻¹ * x) ∂μ = 1) :
    ∀ᶠ α in atTop, α ∈ {α : ℝ | 0 ≤ α ∧ softThresholdRisk α 0 < δ} ∧ lam < α * τ α *
      (1 - δ⁻¹ * ∫ x, (gaussianReal 0 1).real {z | α < |(τ α)⁻¹ * x + z|} ∂μ) := by
  have hmem := eventually_softThresholdRisk_zero_lt hδ
  have hge : ∀ᶠ α in atTop, σ ≤ τ α := by
    filter_upwards [hmem] with α hα
    obtain ⟨hpos, heq⟩ := hτ α hα.1 hα.2
    have h0 : 0 ≤ ∫ x, δ⁻¹ * softThresholdRisk α ((τ α)⁻¹ * x) ∂μ :=
      integral_nonneg fun x => mul_nonneg (inv_nonneg.2 hδ.le) (softThresholdRisk_nonneg _ _)
    have h : σ ^ 2 / τ α ^ 2 ≤ 1 := by linarith
    rw [div_le_one (pow_pos hpos 2)] at h
    exact (pow_le_pow_iff_left₀ hσ.le hpos.le two_ne_zero).1 h
  have hP := (tendsto_integral_measureReal_lt_abs_add_mul_atTop (μ := μ) hσ hge).const_mul δ⁻¹
  rw [mul_zero] at hP
  filter_upwards [hmem, hge, hP.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_gt_atTop (2 * lam / σ), eventually_ge_atTop 0] with α hα hστ hP2 hbig h0
  refine ⟨hα, ?_⟩
  rw [div_lt_iff₀ hσ] at hbig
  have h1 : α * σ ≤ α * τ α := mul_le_mul_of_nonneg_left hστ h0
  nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤
    1 - δ⁻¹ * ∫ x, (gaussianReal 0 1).real {z | α < |(τ α)⁻¹ * x + z|} ∂μ by linarith)
    (mul_nonneg h0 (hσ.le.trans hστ))]

/-- For `δ ≥ 1` the calibrated penalty takes arbitrarily small values: `ατ → 0` as `α → 0`. -/
private theorem exists_calibration_lt_of_one_le (hσ : 0 < σ) (hδ : 1 ≤ δ) {lam : ℝ}
    (hlam : 0 < lam) (hx : Integrable (fun x => x ^ 2) μ) {τ : ℝ → ℝ}
    (hτ : ∀ α, 0 ≤ α → softThresholdRisk α 0 < δ → 0 < τ α ∧
      σ ^ 2 / τ α ^ 2 + ∫ x, δ⁻¹ * softThresholdRisk α ((τ α)⁻¹ * x) ∂μ = 1) :
    ∃ α ∈ {α : ℝ | 0 ≤ α ∧ softThresholdRisk α 0 < δ}, α * τ α *
      (1 - δ⁻¹ * ∫ x, (gaussianReal 0 1).real {z | α < |(τ α)⁻¹ * x + z|} ∂μ) < lam := by
  have hδ0 : 0 < δ := one_pos.trans_le hδ
  obtain ⟨c, hc, hrisk⟩ := exists_pos_forall_mul_le_one_sub_softThresholdRisk_zero
  set K := δ * σ ^ 2 + ∫ x, x ^ 2 ∂μ with hK
  have hKpos : 0 < K :=
    add_pos_of_pos_of_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg x)
  set α := min c (lam ^ 2 * c / (2 * K))
  have hα : 0 < α := lt_min hc (by positivity)
  have h1 := hrisk α ⟨hα.le, min_le_left _ _⟩
  have hr : softThresholdRisk α 0 < δ := by linarith [mul_pos hα hc]
  obtain ⟨hpos, heq⟩ := hτ α hα.le hr
  have hbound : τ α ^ 2 * (δ - softThresholdRisk α 0) ≤ K := by
    have hsq : Integrable (fun x => ((τ α)⁻¹ * x) ^ 2) μ := by
      simpa only [mul_pow] using hx.const_mul _
    have hint := integrable_softThresholdRisk_mul (μ := μ) hα.le (τ α)⁻¹
    have h : ∫ x, softThresholdRisk α ((τ α)⁻¹ * x) ∂μ ≤
        softThresholdRisk α 0 + (τ α)⁻¹ ^ 2 * ∫ x, x ^ 2 ∂μ := by
      refine (integral_mono hint ((integrable_const _).add hsq)
        fun x => softThresholdRisk_le_add_sq _ _).trans_eq ?_
      simp only [Pi.add_apply]
      rw [integral_add (integrable_const _) hsq]
      simp [mul_pow, integral_const_mul]
    rw [integral_const_mul] at heq
    field_simp at heq h
    nlinarith
  have hsmall : (α * τ α) ^ 2 < lam ^ 2 := by
    have h2 : τ α ^ 2 * (α * c) ≤ K :=
      (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)).trans hbound
    have h3 : α * (2 * K) ≤ lam ^ 2 * c := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h4 : (α * τ α) ^ 2 * c ≤ α * K := by
      nlinarith [mul_le_mul_of_nonneg_left h2 hα.le]
    exact lt_of_mul_lt_mul_right (by nlinarith [mul_pos hα hKpos]) hc.le
  refine ⟨α, ⟨hα.le, hr⟩, lt_of_le_of_lt ?_
    ((pow_lt_pow_iff_left₀ (mul_pos hα hpos).le hlam.le two_ne_zero).1 hsmall)⟩
  refine mul_le_of_le_one_right (mul_pos hα hpos).le (sub_le_self 1 ?_)
  exact mul_nonneg (inv_nonneg.2 hδ0.le) (integral_nonneg fun _ => measureReal_nonneg)

/-- For `δ < 1` there is a positive threshold at which the risk at the origin is still at least `δ`,
and right of which it is below `δ`. -/
private theorem exists_softThresholdRisk_zero_boundary (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ α0 : ℝ, 0 < α0 ∧ δ ≤ softThresholdRisk α0 0 ∧
      ∃ α1, α0 < α1 ∧ ∀ α ∈ Ioc α0 α1, softThresholdRisk α 0 < δ := by
  have hrc : ContinuousOn (fun α : ℝ => softThresholdRisk α 0) (Ici 0) :=
    continuousOn_uncurry_softThresholdRisk.comp (continuousOn_id.prodMk continuousOn_const)
      fun α hα => ⟨hα, mem_univ _⟩
  obtain ⟨α1, h1, hr1⟩ := (eventually_softThresholdRisk_zero_lt hδ).exists
  set S := Icc 0 α1 ∩ (fun α : ℝ => softThresholdRisk α 0) ⁻¹' Ici δ
  have hS : IsCompact S := by
    refine isCompact_Icc.of_isClosed_subset ?_ inter_subset_left
    exact (hrc.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have h0S : (0 : ℝ) ∈ S := ⟨left_mem_Icc.2 h1, by simp [hδ1.le]⟩
  obtain ⟨α0, hα0S, hmax⟩ := hS.exists_isGreatest ⟨0, h0S⟩
  have hlt : α0 < α1 := hα0S.1.2.lt_of_ne fun h => (hr1.trans_le (h ▸ hα0S.2)).false
  have hpos : 0 < α0 := by
    have h : ∀ᶠ α in 𝓝[>] (0 : ℝ), δ < softThresholdRisk α 0 := by
      have h0 := (hrc 0 self_mem_Ici).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
      exact h0.eventually_const_lt (by simpa using hδ1)
    have hev : ∀ᶠ α in 𝓝[>] (0 : ℝ), α ∈ Ioc 0 α1 :=
      Ioc_mem_nhdsGT (hα0S.1.1.trans_lt hlt)
    obtain ⟨α, hα, hα'⟩ := (h.and hev).exists
    exact hα'.1.trans_le (hmax ⟨⟨hα'.1.le, hα'.2⟩, hα.le⟩)
  refine ⟨α0, hpos, hα0S.2, α1, hlt, fun α hα => lt_of_not_ge fun h => ?_⟩
  exact hα.1.not_ge (hmax ⟨⟨hpos.le.trans hα.1.le, hα.2⟩, h⟩)

/-- The solution of the state evolution equation blows up at a threshold `α0` where the risk at the
origin is still at least `δ`. -/
private theorem tendsto_softThresholdStateEvolution_root_atTop (hσ : 0 < σ) (hδ : 0 < δ) {α0 : ℝ}
    (hα0 : 0 < α0) (hr0 : δ ≤ softThresholdRisk α0 0) {τ : ℝ → ℝ}
    (hmem : ∀ᶠ α in 𝓝[>] α0, 0 ≤ α ∧ softThresholdRisk α 0 < δ)
    (hτ : ∀ α, 0 ≤ α → softThresholdRisk α 0 < δ → 0 < τ α ∧
      σ ^ 2 / τ α ^ 2 + ∫ x, δ⁻¹ * softThresholdRisk α ((τ α)⁻¹ * x) ∂μ = 1) :
    Tendsto τ (𝓝[>] α0) atTop := by
  have hle : 𝓝[>] α0 ≤ 𝓝[Ici 0] α0 :=
    nhdsWithin_mono _ fun x (hx : α0 < x) => hα0.le.trans hx.le
  refine tendsto_atTop.2 fun T => ?_
  set t := max T 1
  have ht : 0 < t := one_pos.trans_le (le_max_right _ _)
  have hGt : 1 < σ ^ 2 / t ^ 2 + δ⁻¹ * ∫ x, softThresholdRisk α0 (t⁻¹ * x) ∂μ := by
    have h : δ ≤ ∫ x, softThresholdRisk α0 (t⁻¹ * x) ∂μ := by
      have hint := integrable_softThresholdRisk_mul (μ := μ) hα0.le t⁻¹
      refine hr0.trans ?_
      simpa using integral_mono (integrable_const (μ := μ) (softThresholdRisk α0 0)) hint
        fun x => softThresholdRisk_le_of_abs_le hα0.le (abs_zero.trans_le (abs_nonneg _))
    have h1 : 1 ≤ δ⁻¹ * ∫ x, softThresholdRisk α0 (t⁻¹ * x) ∂μ := by
      rwa [inv_mul_eq_div, one_le_div hδ]
    linarith [div_pos (pow_pos hσ 2) (pow_pos ht 2)]
  have hGc : Tendsto (fun α => σ ^ 2 / t ^ 2 + δ⁻¹ * ∫ x, softThresholdRisk α (t⁻¹ * x) ∂μ)
      (𝓝[>] α0) (𝓝 (σ ^ 2 / t ^ 2 + δ⁻¹ * ∫ x, softThresholdRisk α0 (t⁻¹ * x) ∂μ)) := by
    have h : ContinuousOn (fun α => ∫ x, softThresholdRisk α (t⁻¹ * x) ∂μ) (Ici 0) :=
      continuousOn_integral_softThresholdRisk_mul.comp
        (continuousOn_id.prodMk continuousOn_const) fun α hα => ⟨hα, mem_univ _⟩
    exact tendsto_const_nhds.add (((h α0 hα0.le).mono_left hle).const_mul δ⁻¹)
  filter_upwards [hmem, hGc.eventually_const_lt hGt] with α hα hα1
  obtain ⟨hpos, heq⟩ := hτ α hα.1 hα.2
  refine (le_max_left T 1).trans (le_of_not_gt fun hlt => ?_)
  rw [integral_const_mul] at heq
  have h2 : σ ^ 2 / t ^ 2 ≤ σ ^ 2 / τ α ^ 2 := by
    exact div_le_div_of_nonneg_left (sq_nonneg σ) (pow_pos hpos 2)
      (pow_le_pow_left₀ hpos.le hlt.le 2)
  have h3 : ∫ x, softThresholdRisk α (t⁻¹ * x) ∂μ ≤
      ∫ x, softThresholdRisk α ((τ α)⁻¹ * x) ∂μ := by
    refine integral_mono (integrable_softThresholdRisk_mul hα.1 _)
      (integrable_softThresholdRisk_mul hα.1 _) fun x => softThresholdRisk_le_of_abs_le hα.1 ?_
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 ht), abs_of_pos (inv_pos.2 hpos)]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hpos hlt.le) (abs_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hδ.le)]

/-- For `δ < 1` the calibrated penalty takes negative values: `τ → ∞` at the smallest threshold. -/
private theorem exists_calibration_lt_of_lt_one (hσ : 0 < σ) (hδ : 0 < δ) (hδ1 : δ < 1)
    {lam : ℝ} (hlam : 0 < lam) {τ : ℝ → ℝ}
    (hτ : ∀ α, 0 ≤ α → softThresholdRisk α 0 < δ → 0 < τ α ∧
      σ ^ 2 / τ α ^ 2 + ∫ x, δ⁻¹ * softThresholdRisk α ((τ α)⁻¹ * x) ∂μ = 1) :
    ∃ α ∈ {α : ℝ | 0 ≤ α ∧ softThresholdRisk α 0 < δ}, α * τ α *
      (1 - δ⁻¹ * ∫ x, (gaussianReal 0 1).real {z | α < |(τ α)⁻¹ * x + z|} ∂μ) < lam := by
  obtain ⟨α0, hα0, hr0, α1, h01, hsub⟩ := exists_softThresholdRisk_zero_boundary hδ hδ1
  have hmem : ∀ᶠ α in 𝓝[>] α0, 0 ≤ α ∧ softThresholdRisk α 0 < δ := by
    filter_upwards [Ioc_mem_nhdsGT h01] with α hα using ⟨hα0.le.trans hα.1.le, hsub α hα⟩
  have htop := tendsto_softThresholdStateEvolution_root_atTop (μ := μ) hσ hδ hα0 hr0 hmem hτ
  have hP : Tendsto (fun α => ∫ x, (gaussianReal 0 1).real {z | α < |(τ α)⁻¹ * x + z|} ∂μ)
      (𝓝[>] α0) (𝓝 (2 * (gaussianReal 0 1).real (Ioi α0))) := by
    have h := continuousOn_integral_measureReal_lt_abs_add_mul (μ := μ) (α0, 0)
      ⟨hα0.le, mem_univ _⟩
    have hpair : Tendsto (fun α => (α, (τ α)⁻¹)) (𝓝[>] α0) (𝓝[Ici 0 ×ˢ univ] (α0, 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).prodMk_nhds
          (tendsto_inv_atTop_zero.comp htop)
      · filter_upwards [hmem] with α hα using ⟨hα.1, mem_univ _⟩
    have hval : ∫ x : ℝ, (gaussianReal 0 1).real {z | α0 < |0 * x + z|} ∂μ =
        2 * (gaussianReal 0 1).real (Ioi α0) := by
      simp only [zero_mul, zero_add]
      rw [integral_const, probReal_univ, one_smul, measureReal_gaussianReal_lt_abs hα0.le]
    exact hval ▸ h.tendsto.comp hpair
  have hneg : 1 - δ⁻¹ * (2 * (gaussianReal 0 1).real (Ioi α0)) < 0 := by
    have h : δ < 2 * (gaussianReal 0 1).real (Ioi α0) :=
      hr0.trans_lt (softThresholdRisk_zero_lt_two_mul_measureReal_Ioi hα0)
    rw [sub_neg, inv_mul_eq_div, one_lt_div hδ]
    exact h
  have hev := (tendsto_const_nhds.sub (hP.const_mul δ⁻¹)).eventually_lt_const hneg
  obtain ⟨α, hα, hα2⟩ := (hmem.and hev).exists
  refine ⟨α, hα, lt_of_le_of_lt ?_ hlam⟩
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hα.1 (hτ α hα.1 hα.2).1.le) hα2.le

/-- **Every penalty of the lasso is attained by some threshold** (Bayati and Montanari,
Proposition 1.4). For noise `σ > 0`, sampling ratio `δ > 0` and penalty `lam > 0` there are
`α, τ > 0` solving both the state evolution equation and the calibration equation. A second moment
of the signal is needed only if `δ ≥ 1`. -/
theorem exists_softThreshold_stateEvolution_calibration (hσ : 0 < σ) (hδ : 0 < δ) {lam : ℝ}
    (hlam : 0 < lam) (hx : 1 ≤ δ → Integrable (fun x => x ^ 2) μ) :
    ∃ α τ : ℝ, 0 < α ∧ 0 < τ ∧
      σ ^ 2 + δ⁻¹ * ∫ x, ∫ z, (softThreshold (α * τ) (x + τ * z) - x) ^ 2
        ∂gaussianReal 0 1 ∂μ = τ ^ 2 ∧
      α * τ * (1 - δ⁻¹ * ∫ x, (gaussianReal 0 1).real {z | α * τ < |x + τ * z|} ∂μ) = lam := by
  obtain ⟨τ, hτ⟩ := exists_softThreshold_stateEvolution_solution (μ := μ) hσ hδ
  set s : Set ℝ := {α | 0 ≤ α ∧ softThresholdRisk α 0 < δ} with hs
  set Λ : ℝ → ℝ := fun α => α * τ α *
    (1 - δ⁻¹ * ∫ x, (gaussianReal 0 1).real {z | α < |(τ α)⁻¹ * x + z|} ∂μ) with hΛ
  have hG := continuousOn_softThresholdStateEvolution_root (μ := μ) hσ hδ hτ
  have hΛc : ContinuousOn Λ s := by
    refine (continuousOn_id.mul hG).mul (continuousOn_const.sub (continuousOn_const.mul ?_))
    exact continuousOn_integral_measureReal_lt_abs_add_mul.comp
      (continuousOn_id.prodMk (hG.inv₀ fun α hα => (hτ α hα.1 hα.2).1.ne'))
      fun α hα => ⟨hα.1, mem_univ _⟩
  obtain ⟨a, ha, hΛa⟩ : ∃ a ∈ s, Λ a < lam := by
    rcases lt_or_ge δ 1 with hδ1 | hδ1
    · exact exists_calibration_lt_of_lt_one hσ hδ hδ1 hlam hτ
    · exact exists_calibration_lt_of_one_le hσ hδ1 hlam (hx hδ1) hτ
  obtain ⟨b, hb, hΛb, hab⟩ : ∃ b ∈ s, lam < Λ b ∧ a ≤ b := by
    have h := (eventually_calibration_gt (μ := μ) hσ hδ (lam := lam) hτ).and (eventually_ge_atTop a)
    obtain ⟨b, ⟨hb, hΛb⟩, hab⟩ := h.exists
    exact ⟨b, hb, hΛb, hab⟩
  have hsub : Icc a b ⊆ s := fun c hc => ⟨ha.1.trans hc.1,
    (antitoneOn_softThresholdRisk_zero ha.1 (ha.1.trans hc.1) hc.1).trans_lt ha.2⟩
  obtain ⟨α, hα, hΛα⟩ := intermediate_value_Icc hab (hΛc.mono hsub) ⟨hΛa.le, hΛb.le⟩
  have hαs := hsub hα
  have hτα := (hτ α hαs.1 hαs.2).1
  have hα0 : 0 < α := hαs.1.lt_of_ne fun h => by
    rw [← h] at hΛα
    exact hlam.ne (by simpa [hΛ] using hΛα)
  refine ⟨α, τ α, hα0, hτα, ?_, ?_⟩
  · have h := (hτ α hαs.1 hαs.2).2
    simp only [integral_sq_softThreshold_mul_add_mul_sub hτα, integral_const_mul] at h ⊢
    field_simp at h ⊢
    linear_combination h
  · have hset (x : ℝ) : {z : ℝ | α * τ α < |x + τ α * z|} = {z | α < |(τ α)⁻¹ * x + z|} := by
      ext z
      have h : x + τ α * z = τ α * ((τ α)⁻¹ * x + z) := by field_simp
      rw [mem_ofPred_eq, mem_ofPred_eq, h, abs_mul, abs_of_pos hτα, mul_comm α,
        mul_lt_mul_iff_right₀ hτα]
    simp only [hset]
    exact hΛα

end ProbabilityTheory
