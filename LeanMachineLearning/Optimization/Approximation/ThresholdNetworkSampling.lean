/-
Copyright (c) 2025 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Approximation.BarronNorm
public import LeanMachineLearning.Optimization.Approximation.SignedMeasureSampling

/-!
# Threshold networks with `k` nodes by sampling

The integral representations of a function by an infinite-width threshold network, together with
sampling from signed measures, give networks with `k` threshold nodes and an `L₂(P)` error of
order `1 / k`.

## Main results

* `univariateSamplingBound`: Example 3.1, item 1, of Telgarsky's notes, for functions of one
  variable.
* `barronSamplingBound`: Example 3.1, item 2 (Theorem 3.1 with Lemma 3.2). A function with Barron
  norm at most `C` is approximated on the unit ball up to the `L₂(P)` error `ε` by a threshold
  network with at most `⌈4C²/ε²⌉` nodes.

## References

* M. Telgarsky, *Deep learning theory lecture notes*, version 2021-10-27, Section 3.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators

namespace Approximation.Sampling

open Approximation.InfiniteWidth

lemma thresholdActivation_meas : Measurable NeuralNetwork.threshold := by
  simp only [funext NeuralNetwork.threshold_def]
  apply Measurable.ite
  · exact measurableSet_Ici
  · exact measurable_const
  · exact measurable_const

lemma thresholdActivation_bound (x : ℝ) :
    0 ≤ NeuralNetwork.threshold x ∧ NeuralNetwork.threshold x ≤ 1 := by
  simp only [NeuralNetwork.threshold_def]
  split_ifs <;> norm_num

/-- Extract the first `d` coordinates of an augmented weight-bias vector as a weight vector. -/
noncomputable def extractWeights {d : ℕ} (w : Fin (d + 1) → ℝ) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (fun j ↦ w j.castSucc)

/-- Extract the final coordinate of an augmented weight-bias vector as the bias term. -/
noncomputable def extractBias {d : ℕ} (w : Fin (d + 1) → ℝ) : ℝ :=
  w (Fin.last d)

private lemma continuous_extractWeights {d : ℕ} :
    Continuous (fun wb : Fin (d + 1) → ℝ => extractWeights wb) := by
  apply Continuous.comp (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous
  apply continuous_pi
  intro j
  exact continuous_apply _

private lemma continuous_extractBias {d : ℕ} :
    Continuous (fun wb : Fin (d + 1) → ℝ => extractBias wb) :=
  continuous_apply _

lemma barronSamplingBound_measurability
    {d : ℕ} {Ω_x : Type*} [MeasurableSpace Ω_x]
    (x_embed : Ω_x → EuclideanSpace ℝ (Fin d)) (hx_meas : Measurable x_embed) :
    Measurable (fun (p : (Fin (d + 1) → ℝ) × Ω_x) =>
      NeuralNetwork.threshold (inner ℝ (extractWeights p.1) (x_embed p.2) - extractBias p.1)) := by
  apply thresholdActivation_meas.comp
  have hc : Continuous
      (fun p : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) =>
        inner ℝ p.1 p.2) :=
    continuous_inner
  have hm_inner : Measurable
      (fun p : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) =>
        inner ℝ p.1 p.2) :=
    hc.measurable
  have h1 : Measurable
      (fun p : (Fin (d + 1) → ℝ) × Ω_x => (extractWeights p.1, x_embed p.2)) := by
    apply Measurable.prod
    · exact continuous_extractWeights.measurable.comp measurable_fst
    · exact hx_meas.comp measurable_snd
  have hm1 : Measurable
      (fun p : (Fin (d + 1) → ℝ) × Ω_x =>
        inner ℝ (extractWeights p.1) (x_embed p.2)) :=
    hm_inner.comp h1
  apply Measurable.sub
  · exact hm1
  · exact continuous_extractBias.measurable.comp measurable_fst

lemma barronSamplingBound_L2
    {d : ℕ} {Ω_x : Type*} [MeasurableSpace Ω_x]
    (x_embed : Ω_x → EuclideanSpace ℝ (Fin d)) (hx_meas : Measurable x_embed)
    (P : Measure Ω_x) [IsProbabilityMeasure P]
    (w : Fin (d + 1) → ℝ) :
    MemLp
      (fun (x : Ω_x) =>
        NeuralNetwork.threshold (inner ℝ (extractWeights w) (x_embed x) - extractBias w))
      2 P := by
  have h_meas_w : Measurable
      (fun (x : Ω_x) =>
        NeuralNetwork.threshold (inner ℝ (extractWeights w) (x_embed x) - extractBias w)) := by
    have h1 : Continuous
        (fun x : EuclideanSpace ℝ (Fin d) =>
          inner ℝ (extractWeights w) x - extractBias w) := by
      exact (continuous_const.inner continuous_id).sub continuous_const
    exact (thresholdActivation_meas).comp (h1.measurable.comp hx_meas)
  have h_ae : AEStronglyMeasurable
      (fun (x : Ω_x) =>
        NeuralNetwork.threshold (inner ℝ (extractWeights w) (x_embed x) - extractBias w)) P :=
    h_meas_w.aestronglyMeasurable
  have h_bound : ∀ᵐ (x : Ω_x) ∂P,
      ‖NeuralNetwork.threshold (inner ℝ (extractWeights w) (x_embed x) - extractBias w)‖ ≤ 1 := by
    filter_upwards [] with x
    have h_ta := thresholdActivation_bound (inner ℝ (extractWeights w) (x_embed x) - extractBias w)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  exact MemLp.of_bound
    (f := fun (x : Ω_x) =>
      NeuralNetwork.threshold (inner ℝ (extractWeights w) (x_embed x) - extractBias w))
    (p := 2) (μ := P) (C := 1) h_ae h_bound

lemma barronSamplingBound_integrability_pos
    {d : ℕ} {Ω_x : Type*}
    (x_embed : Ω_x → EuclideanSpace ℝ (Fin d))
    (x : Ω_x) (μ : Measure (Fin (d + 1) → ℝ)) [IsFiniteMeasure μ] :
    Integrable
      (fun (w : Fin (d + 1) → ℝ) =>
        NeuralNetwork.threshold (inner ℝ (extractWeights w) (x_embed x) - extractBias w))
      μ := by
  have h_meas_x : Measurable
      (fun (w : Fin (d + 1) → ℝ) =>
        NeuralNetwork.threshold (inner ℝ (extractWeights w) (x_embed x) - extractBias w)) := by
    have h1 : Continuous
        (fun wb : (Fin (d + 1) → ℝ) =>
          inner ℝ (extractWeights wb) (x_embed x) - extractBias wb) := by
      exact (continuous_extractWeights.inner continuous_const).sub continuous_extractBias
    exact thresholdActivation_meas.comp h1.measurable
  have h_ae : AEStronglyMeasurable
      (fun (w : Fin (d + 1) → ℝ) =>
        NeuralNetwork.threshold (inner ℝ (extractWeights w) (x_embed x) - extractBias w)) μ :=
    h_meas_x.aestronglyMeasurable
  have h_bound : ∀ᵐ (w : Fin (d + 1) → ℝ) ∂μ,
      ‖NeuralNetwork.threshold (inner ℝ (extractWeights w) (x_embed x) - extractBias w)‖ ≤ 1 := by
    filter_upwards [] with w
    have h_ta := thresholdActivation_bound (inner ℝ (extractWeights w) (x_embed x) - extractBias w)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have h_mem : MemLp
      (fun (w : Fin (d + 1) → ℝ) =>
        NeuralNetwork.threshold (inner ℝ (extractWeights w) (x_embed x) - extractBias w))
      1 μ :=
    MemLp.of_bound
      (f := fun (w : Fin (d + 1) → ℝ) =>
        NeuralNetwork.threshold (inner ℝ (extractWeights w) (x_embed x) - extractBias w))
      (p := 1) (μ := μ) (C := 1) h_ae h_bound
  exact h_mem.integrable le_rfl

lemma barronSamplingBound_hB
    {d : ℕ} {Ω_x : Type*} [MeasurableSpace Ω_x]
    (x_embed : Ω_x → EuclideanSpace ℝ (Fin d)) (hx_meas : Measurable x_embed)
    (P : Measure Ω_x) [IsProbabilityMeasure P]
    (w : Fin (d + 1) → ℝ) :
    ∫ (x : Ω_x),
        (NeuralNetwork.threshold (inner ℝ (extractWeights w) (x_embed x) - extractBias w)) ^ 2 ∂P
      ≤ 1 := by
  have h_L2 := barronSamplingBound_L2 x_embed hx_meas P w
  have h_int_bound :
      ∫ (x : Ω_x),
          (NeuralNetwork.threshold (inner ℝ (extractWeights w) (x_embed x) - extractBias w)) ^ 2 ∂P
        ≤ ∫ (x : Ω_x), (1 : ℝ) ∂P := by
    apply integral_mono
    · exact MemLp.integrable_sq h_L2
    · exact integrable_const 1
    · intro x
      have h1 :=
        thresholdActivation_bound (inner ℝ (extractWeights w) (x_embed x) - extractBias w)
      nlinarith
  have h_int_1 : ∫ (x : Ω_x), (1 : ℝ) ∂P = 1 := by simp
  linarith

/-- **Barron's sampling bound** (combining Theorem 3.1 + Lemma 3.2).
If f has barronNorm f ≤ C and P is a probability measure supported on ‖x‖ ≤ 1, then
for any k ≥ 1 there exist (w₁, b₁, s₁), …, (wₖ, bₖ, sₖ) with signs sᵢ = ±1 such that the threshold
net

  f̂(x) := f(0) + (2C/k) ∑ᵢ sᵢ · 1[wᵢᵀx ≥ bᵢ]

satisfies the L₂(P) error bound

  ‖f - f̂‖²_{L₂(P)} ≤ 4C² / k.

In particular, to achieve error ε, it suffices to take k ≥ 4C²/ε². -/
theorem barronSamplingBound
    {d : ℕ}
    {f : (EuclideanSpace ℝ (Fin d)) → ℝ}
    {C : ℝ} (hC : 0 < C)
    (hf_cont : Continuous f)
    (hf : f ∈ BarronNorm.BarronClass C d)
    {Ω_x : Type*} {mΩ_x : MeasurableSpace Ω_x}
    (P : Measure Ω_x) [IsProbabilityMeasure P]
    (x_embed : Ω_x → EuclideanSpace ℝ (Fin d))
    (hx_meas : Measurable x_embed) (hx_unit : ∀ ω, ‖x_embed ω‖ ≤ 1)
    {k : ℕ} (hk : 0 < k) :
    ∃ (weights : Fin k → EuclideanSpace ℝ (Fin d)) (biases signs : Fin k → ℝ),
      (∀ i, signs i = 1 ∨ signs i = -1) ∧
      (∫ ω, (f (x_embed ω) - (f 0 + (2 * C / k) * ∑ i, signs i *
        NeuralNetwork.threshold (inner ℝ (weights i) (x_embed ω) - biases i))) ^ 2 ∂P)
          ≤ 4 * C ^ 2 / k := by
  obtain ⟨net, h_mass, h_eval⟩ := BarronNorm.barronTheorem hf_cont hf.1 hf.2.1
  have hmass : net.measure.toJordanDecomposition.posPart.real Set.univ +
      net.measure.toJordanDecomposition.negPart.real Set.univ ≤ 2 * C := by
    have h := h_mass.trans (mul_le_mul_of_nonneg_left hf.2.2 zero_le_two)
    rw [InfiniteWidthNetwork.mass] at h
    exact h
  obtain ⟨w, s, hs, h⟩ := exists_signs_integral_sq_le P _ _ (by positivity) hmass
    (fun wb ω => NeuralNetwork.threshold (inner ℝ (extractWeights wb) (x_embed ω) - extractBias wb))
    (barronSamplingBound_measurability x_embed hx_meas) (barronSamplingBound_L2 x_embed hx_meas P)
    (fun x => barronSamplingBound_integrability_pos x_embed x _)
    (fun x => barronSamplingBound_integrability_pos x_embed x _)
    (barronSamplingBound_hB x_embed hx_meas P) hk
  refine ⟨fun i => extractWeights (w i), fun i => extractBias (w i), s, hs,
    (le_of_eq ?_).trans (h.trans_eq (by ring))⟩
  refine integral_congr_ae (.of_forall fun ω => ?_)
  have e := h_eval (x_embed ω) (hx_unit ω)
  rw [InfiniteWidthNetwork.eval] at e
  simp only [← sub_sub, e]
  rfl

/-- **Univariate sampling bound** (Example 3.1, item 1). Let `g` be continuous on `[0, 1]` with
derivative `g'` on `(0, 1)`, `g 0 = 0`, and let `V = ∫₀¹ |g'|`. For a probability measure on
`[0, 1]` there are `k` threshold nodes with signs `±1` such that the network
`(V / k) ∑ᵢ sᵢ 1[x ≥ bᵢ]` has the squared `L²` error at most `V² / k`. -/
theorem univariateSamplingBound {g g' : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hg_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' x) x) (hg0 : g 0 = 0)
    (hg'_int : IntervalIntegrable g' MeasureTheory.volume 0 1)
    {Ω_x : Type*} {mΩ_x : MeasurableSpace Ω_x} (P : Measure Ω_x) [IsProbabilityMeasure P]
    {x_embed : Ω_x → ℝ} (hx_meas : Measurable x_embed)
    (hx_unit : ∀ ω, x_embed ω ∈ Set.Icc (0 : ℝ) 1) {k : ℕ} (hk : 0 < k) :
    ∃ biases signs : Fin k → ℝ, (∀ i, signs i = 1 ∨ signs i = -1) ∧
      (∫ ω, (g (x_embed ω) - (totalVariationCost g' / k) *
          ∑ i, signs i * NeuralNetwork.threshold (x_embed ω - biases i)) ^ 2 ∂P)
        ≤ totalVariationCost g' ^ 2 / k := by
  have hi : Integrable g' (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 hg'_int
  have hα := isFiniteMeasure_withDensity_ofReal hi.2
  have hβ := isFiniteMeasure_withDensity_ofReal hi.neg.2
  have hth (b x : ℝ) : |NeuralNetwork.threshold (x - b)| ≤ 1 := by
    have h := thresholdActivation_bound (x - b)
    exact abs_le.2 ⟨by linarith, h.2⟩
  have hm : Measurable
      (Function.uncurry fun (b : ℝ) ω => NeuralNetwork.threshold (x_embed ω - b)) :=
    thresholdActivation_meas.comp ((hx_meas.comp measurable_snd).sub measurable_fst)
  have hmb (x : ℝ) : Measurable fun b => NeuralNetwork.threshold (x - b) :=
    thresholdActivation_meas.comp (by fun_prop)
  have hmω (b : ℝ) : Measurable fun ω => NeuralNetwork.threshold (x_embed ω - b) :=
    thresholdActivation_meas.comp (hx_meas.sub_const b)
  have hrep (ω : Ω_x) : g (x_embed ω) =
      ∫ b in Set.Icc (0 : ℝ) 1, g' b * NeuralNetwork.threshold (x_embed ω - b) := by
    rw [univariateIntegralRep hg_cont hg_deriv hg0 hg'_int (hx_unit ω), univariateThresholdRep]
    refine integral_congr_ae (.of_forall fun b => ?_)
    simp [thresholdUnit, NeuralNetwork.threshold_def]
  have hV0 : 0 ≤ totalVariationCost g' := integral_nonneg fun _ => abs_nonneg _
  obtain hV | hV := hV0.eq_or_lt
  · refine ⟨0, 1, fun i => .inl rfl, ?_⟩
    have h0 : g' =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] 0 := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hi.abs).1 hV.symm]
        with b hb using abs_eq_zero.1 hb
    have hg (ω : Ω_x) : g (x_embed ω) = 0 := by
      rw [hrep, integral_eq_zero_of_ae]
      filter_upwards [h0] with b hb
      simp [hb]
    simp [hg, ← hV]
  have hmass : ((volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity
        fun b => ENNReal.ofReal (g' b)).real Set.univ +
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity
        fun b => ENNReal.ofReal (-g' b)).real Set.univ ≤ totalVariationCost g' :=
    (measureReal_withDensity_ofReal_add_neg hi).le
  have hB (b : ℝ) : ∫ ω, NeuralNetwork.threshold (x_embed ω - b) ^ 2 ∂P ≤ 1 := by
    refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrable_const 1)
      (.of_forall fun ω => (sq_le_one_iff_abs_le_one _).2 (hth b _))).trans_eq ?_
    simp
  obtain ⟨b, s, hs, h⟩ := exists_signs_integral_sq_le P
    ((volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity fun b => ENNReal.ofReal (g' b))
    ((volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity fun b => ENNReal.ofReal (-g' b)) hV
    hmass (fun b ω => NeuralNetwork.threshold (x_embed ω - b)) hm
    (fun b => .of_bound (hmω b).aestronglyMeasurable 1 (.of_forall fun ω => hth b _))
    (fun ω => .of_bound (hmb _).aestronglyMeasurable 1 (.of_forall fun b => hth b _))
    (fun ω => .of_bound (hmb _).aestronglyMeasurable 1 (.of_forall fun b => hth b _)) hB hk
  refine ⟨b, s, hs, (integral_congr_ae (.of_forall fun ω => ?_)).trans_le (h.trans_eq (by ring))⟩
  rw [integral_withDensity_ofReal_sub_neg hi (hmb _).aestronglyMeasurable
    (.of_forall fun b => hth b _), hrep]

end Approximation.Sampling

end
