/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelInterpolation
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.DyadicIntervalBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelDerivativeError
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelOverlapTerm
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelReplica
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SideChannelConcentrationLimit

/-!
# The overlap of a generalized linear model concentrates, uniformly in the model

For a regular output channel and a bounded prior, the variance of the overlap of two samples of the
posterior law tends to zero with the number of coordinates of the signal, after averaging over the
strength of the side channel in an interval `[s, T]` with `s > 0`. The rate depends only on the
channel, the prior, the interval and the bound of the number of observations per coordinate. It
does not depend on the variances of the design and of the noises.

## Main results

* `ProbabilityTheory.IsRegularOutputChannel.exists_forall_intervalIntegral_glmOverlapVariance_le`:
  the average over an interval `[s, 2 s]`.
* `ProbabilityTheory.IsRegularOutputChannel.exists_forall_lintegral_sqrt_glmOverlapVariance_le`:
  the average of the standard deviation over an interval `[s, T]`.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
  Proposition 4.
-/

public section

open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace ProbabilityTheory.IsRegularOutputChannel

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν] {f : Y → ℝ → ℝ}
  {C m M : Y → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {A B : ℝ}
  (hf : IsRegularOutputChannel ν f C m M)
include hf

omit [SigmaFinite ν] [IsProbabilityMeasure μ] in
theorem glmOverlapVariance_nonneg (κ ι : Type*) [Fintype κ] [Fintype ι] (φ c d σ : ℝ) :
    0 ≤ glmOverlapVariance κ ι μ ν f φ c d σ := by
  rw [glmOverlapVariance_def]
  refine integral_nonneg fun p => mul_nonneg (sq_nonneg _) (twoSampleDensity_nonneg
    (fun z ξ => ?_) p)
  rw [glmProductLikelihood_def]
  exact mul_nonneg (Finset.prod_nonneg fun k _ =>
    (hf.lower_pos _).le.trans (hf.mem_Icc _ _).1) (exp_pos _).le

/-- The variance of the overlap is a measurable function of the standard deviations. -/
theorem measurable_glmOverlapVariance (κ ι : Type*) [Fintype κ] [Fintype ι]
    (hB : ∀ᵐ x ∂μ, |x| ≤ B) : Measurable fun v : ℝ × ℝ × ℝ × ℝ =>
      glmOverlapVariance κ ι μ ν f v.1 v.2.1 v.2.2.1 v.2.2.2 := by
  have hq := (hf.continuous_glmMeanOverlap (κ := κ) (ι := ι) hB).measurable
  have hL : Measurable (Function.uncurry fun
      (w : (ℝ × ℝ × ℝ × ℝ) × ((κ → Y) × ((κ × ι) ⊕ κ ⊕ ι → ℝ))) (ξ : (ι → ℝ) × (κ → ℝ)) =>
        glmProductLikelihood f w.2.1 (glmStatistic ξ.1 ξ.2
          (glmParam w.1.1 w.1.2.1 w.1.2.2.1 w.1.2.2.2 w.2.2))) := by
    have h := measurable_glmProductLikelihood (κ := κ) hf.measurable_density
    fun_prop
  have hT := measurable_twoSampleDensity (μ := Measure.prod (Measure.pi fun _ : ι => μ)
    (Measure.pi fun _ : κ => gaussianReal 0 1)) hL
  have hS : Measurable fun w : (ℝ × ℝ × ℝ × ℝ) ×
      (((κ → Y) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) × (((ι → ℝ) × (κ → ℝ)) × ((ι → ℝ) × (κ → ℝ)))) =>
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, w.2.2.1.1 i * w.2.2.2.1 i := by fun_prop
  have h := ((hS.sub (hq.comp measurable_fst)).pow_const 2).mul (hT.comp (f := fun w : (ℝ × ℝ × ℝ ×
    ℝ) × (((κ → Y) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) × (((ι → ℝ) × (κ → ℝ)) × ((ι → ℝ) × (κ → ℝ)))) =>
      ((w.1, w.2.1), w.2.2)) (by fun_prop))
  have h' := (h.stronglyMeasurable.integral_prod_right'
    (ν := ((Measure.pi fun _ => ν).prod (Measure.pi fun _ => gaussianReal 0 1)).prod
      (Measure.prod
        (Measure.prod (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : κ => gaussianReal 0 1))
        (Measure.prod (Measure.pi fun _ : ι => μ)
          (Measure.pi fun _ : κ => gaussianReal 0 1))))).measurable
  simpa only [glmOverlapVariance_def, twoSampleDensity_def, Pi.mul_apply, Pi.sub_apply,
    Function.comp_apply] using h'

/-- The variance of the overlap is at most `(2 * B ^ 2) ^ 2` for a prior on `[-B, B]`. -/
theorem glmOverlapVariance_le (κ ι : Type*) [Fintype κ] [Fintype ι] (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    (φ c d σ : ℝ) : glmOverlapVariance κ ι μ ν f φ c d σ ≤ (2 * B ^ 2) ^ 2 := by
  have hm := measurable_glmProductLikelihood (κ := κ) hf.measurable_density
  have hh := glmProductLikelihood_mem_Icc (κ := κ) hf.lower_pos hf.mem_Icc
  have hp (y : κ → Y) : 0 < ∏ k, m (y k) := Finset.prod_pos fun k _ => hf.lower_pos (y k)
  have hM : Integrable (fun y : κ → Y => ∏ k, M (y k)) (Measure.pi fun _ => ν) :=
    .fintype_prod fun _ => hf.integrable_upper
  have hc (y : κ → Y) : Continuous (glmProductLikelihood f y) :=
    (hasLogBoundedDerivs_prod_mul_exp fun k => hf.hasLogBoundedDerivs (y k)).contDiff.continuous
  have h1 := integrable_twoSampleDensity_glmParam (κ := κ) (ι := ι) hB hm hc hp hh hM φ c d σ
  have h2 : ∫ p, twoSampleDensity (Measure.prod (Measure.pi fun _ : ι => μ)
        (Measure.pi fun _ : κ => gaussianReal 0 1)) (fun (z : (κ → Y) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) ξ =>
        glmProductLikelihood f z.1 (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.2))) p
      ∂((Measure.pi fun _ => ν).prod (Measure.pi fun _ => gaussianReal 0 1)).prod
        (Measure.prod
          (Measure.prod (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : κ => gaussianReal 0 1))
          (Measure.prod (Measure.pi fun _ : ι => μ)
            (Measure.pi fun _ : κ => gaussianReal 0 1))) = 1 := by
    have h3 := h1.integral_prod_left
    rw [integral_prod _ h1]
    simp only [integral_twoSampleDensity, ← glmPartition_def] at h3 ⊢
    rw [integral_prod _ h3]
    exact integral_integral_glmPartition_eq_one hf.measurable_density hf.lower_pos hf.mem_Icc
      hf.integrable_upper hf.integral_eq_one φ c d σ
  have hq : |glmMeanOverlap κ ι μ ν f φ c d σ| ≤ B ^ 2 := by
    have h := integral_integral_glmOverlapIntegrand_mem_Icc (κ := κ) (ι := ι) hB hm hc hp hh hM
      (integral_glmProductLikelihood_eq hf.integral_eq_one) φ c d σ
    rw [← glmMeanOverlap_def] at h
    rw [abs_of_nonneg h.1]
    refine h.2.trans ?_
    have h4 : ∀ᵐ x ∂μ, ‖x ^ 2‖ ≤ B ^ 2 := hB.mono fun x hx => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hx 2
    exact (le_abs_self _).trans (norm_integral_le_of_ae_norm_le h4)
  have h5 : |(Fintype.card ι : ℝ)⁻¹| * ∑ _i : ι, B * B ≤ B ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, abs_of_nonneg (by positivity)]
    rw [← mul_assoc, ← pow_two]
    exact mul_le_of_le_one_left (sq_nonneg B) (inv_mul_le_one)
  have h0 := twoSampleDensity_nonneg (μ := Measure.prod (Measure.pi fun _ : ι => μ)
    (Measure.pi fun _ : κ => gaussianReal 0 1)) (L := fun (z : (κ → Y) ×
      ((κ × ι) ⊕ κ ⊕ ι → ℝ)) ξ => glmProductLikelihood f z.1
        (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.2))) fun z ξ =>
          (mul_pos (hp _) (exp_pos _)).le.trans (hh _ _).1
  rw [glmOverlapVariance_def]
  refine (integral_mono_of_nonneg (.of_forall fun p => mul_nonneg (sq_nonneg _) (h0 p))
    (h1.const_mul ((2 * B ^ 2) ^ 2)) ?_).trans_eq (by rw [integral_const_mul, h2, mul_one])
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (ae_abs_overlap_sub_le hB (glmMeanOverlap κ ι μ ν f φ c d σ))] with p h
  refine mul_le_mul_of_nonneg_right ?_ (h0 p)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h.trans (by linarith)) 2

/-- **Overlap concentration on `[s, 2 s]`, uniformly over the models.** -/
theorem exists_forall_intervalIntegral_glmOverlapVariance_le (hB : ∀ᵐ x ∂μ, |x| ≤ B) (hA : 0 ≤ A)
    {s η : ℝ} (hs : 0 < s) (hη : 0 < η) : ∃ n₀ : ℕ, ∀ (κ ι : Type*) [Fintype κ] [Fintype ι],
      n₀ ≤ Fintype.card ι → (Fintype.card κ : ℝ) ≤ A * Fintype.card ι →
      ∀ φ c σ : ℝ, Fintype.card ι * φ ^ 2 ≤ 1 →
        ∫ t in s..2 * s, glmOverlapVariance κ ι μ ν f φ c √t σ ≤ η := by
  obtain ⟨V, hV0, hV⟩ := hf.exists_forall_variance_log_glmPartition_le hB hA
    (by positivity : 0 ≤ 3 * s)
  have hB0 : 0 ≤ B := hB.exists.elim fun x hx => (abs_nonneg x).trans hx
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (((tendsto_sideBound_div_sq (B := B)
    (C := 3 * B ^ 2 + 2 * B / √(s / 2)) (V := 4 * V) hs).eventually_le_const (half_pos hη)).and
      (eventually_gt_atTop 0))
  refine ⟨n₀, fun κ ι _ _ hn hκ φ c σ hφ => ?_⟩
  obtain ⟨h1, hN⟩ := hn₀ _ hn
  have hN' : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hN
  have hι : Nonempty ι := Fintype.card_pos_iff.1 hN
  set δ := s / 2 * (Fintype.card ι : ℝ) ^ (-(1 / 3 : ℝ)) with hδd
  have hδ : 0 < δ := mul_pos (by positivity) (rpow_pos_of_pos hN' _)
  have hδs : δ ≤ s / 2 := mul_le_of_le_one_right (by positivity)
    (rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by norm_num))
  have h := intervalIntegral_integral_sq_overlap_sub_mul_twoSampleDensity_le (κ := κ) (ι := ι) hB
    hf.measurable_density (fun y => (hf.hasLogBoundedDerivs y).contDiff.continuous) hf.lower_pos
    hf.mem_Icc hf.integrable_upper hf.integral_eq_one φ c σ hδ hδs fun t ht =>
      hV κ ι hκ φ c √t σ hφ (by rw [sq_sqrt ht.1]; linarith [ht.2])
  simp only [← glmMeanOverlap_def, ← glmOverlapVariance_def] at h
  refine h.trans ?_
  have hK : B ^ 2 ≤ 3 * B ^ 2 + 2 * B / √(s / 2) := by
    have : 0 ≤ 2 * B / √(s / 2) := by positivity
    linarith [sq_nonneg B]
  generalize 3 * B ^ 2 + 2 * B / √(s / 2) = K at h1 hK ⊢
  generalize (Fintype.card ι : ℝ) = n at h1 hN' ⊢
  have hK0 : 0 ≤ K := (sq_nonneg B).trans hK
  rw [inv_mul_le_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at h1
  have h2 : δ * (n * B ^ 2) ^ 2 ≤ δ * (n * K) ^ 2 := by gcongr
  have h3 : 0 ≤ δ * (n * K) ^ 2 := by positivity
  have h4 : 0 ≤ V * n * s / δ ^ 2 := by positivity
  have h5 : 0 ≤ B ^ 2 * s * n * s / δ ^ 2 := by positivity
  have h6 : 0 ≤ n * K := by positivity
  have h7 : 0 ≤ B ^ 2 * n := by positivity
  have e1 : 36 * (2 * (4 * (V * n)) + 5 * B ^ 2 * s * n) * s / δ ^ 2 =
      288 * (V * n * s / δ ^ 2) + 180 * (B ^ 2 * s * n * s / δ ^ 2) := by ring
  have e2 : 36 * (2 * (4 * V * n) + 5 * B ^ 2 * s * n) * s / δ ^ 2 =
      288 * (V * n * s / δ ^ 2) + 180 * (B ^ 2 * s * n * s / δ ^ 2) := by ring
  have e3 : 72 * (4 * (V * n)) * s / δ ^ 2 = 288 * (V * n * s / δ ^ 2) := by ring
  rw [e2] at h1
  rw [e1, e3]
  linarith

/-- **Overlap concentration on `[s, T]`, uniformly over the models.** The average over the strength
of the side channel of the standard deviation of the overlap tends to zero with the number of
coordinates of the signal. The bound holds for all variances `φ ^ 2 ≤ 1 / n` of the design and for
all variances of the noises. -/
theorem exists_forall_lintegral_sqrt_glmOverlapVariance_le (hB : ∀ᵐ x ∂μ, |x| ≤ B) (hA : 0 ≤ A)
    {s η : ℝ} (hs : 0 < s) (T : ℝ) (hη : 0 < η) : ∃ n₀ : ℕ,
      ∀ (κ ι : Type*) [Fintype κ] [Fintype ι], n₀ ≤ Fintype.card ι →
      (Fintype.card κ : ℝ) ≤ A * Fintype.card ι → ∀ φ c σ : ℝ, Fintype.card ι * φ ^ 2 ≤ 1 →
        ∫⁻ t in Icc s T, ENNReal.ofReal √(glmOverlapVariance κ ι μ ν f φ c √t σ) ≤
          ENNReal.ofReal η := by
  obtain ⟨k, ε, hε, H⟩ := exists_forall_lintegral_sqrt_Icc_le hs T hη
  choose n₀ hn₀ using fun j : ℕ => hf.exists_forall_intervalIntegral_glmOverlapVariance_le hB hA
    (by positivity : 0 < 2 ^ j * s) hε
  refine ⟨(Finset.range k).sup n₀, fun κ ι _ _ hn hκ φ c σ hφ => ?_⟩
  have h0 := hf.glmOverlapVariance_nonneg (μ := μ) κ ι φ c
  refine H (fun t => glmOverlapVariance κ ι μ ν f φ c √t σ) (fun a b => ?_) (fun t => h0 _ _)
    fun j hj => hn₀ j κ ι ((Finset.le_sup (Finset.mem_range.2 hj)).trans hn) hκ φ c σ hφ
  refine (intervalIntegrable_const (c := (2 * B ^ 2) ^ 2)).mono_fun
    ((hf.measurable_glmOverlapVariance κ ι hB).comp (f := fun t : ℝ => (φ, c, √t, σ))
      (by fun_prop)).aestronglyMeasurable (.of_forall fun t => ?_)
  beta_reduce
  rw [norm_of_nonneg (h0 _ _), norm_of_nonneg (by positivity)]
  exact hf.glmOverlapVariance_le κ ι hB _ _ _ _

/-- **The averaged error of the derivative tends to zero, uniformly over the models.** The average
is over the variance `p.1` of the known noise and the strength `p.2` of the side channel in a
rectangle, and the side channel has an additional signal-to-noise ratio `γ ∈ [0, Γ]`. The standard
deviation of the hidden noise may depend on `p.1`. -/
theorem exists_forall_setLIntegral_glm_error_le (hB : ∀ᵐ x ∂μ, |x| ≤ B) (hA : 0 ≤ A) {s K η : ℝ}
    (hs : 0 < s) (Γ T₁ T₂ : ℝ) (hK : 0 ≤ K) (hη : 0 < η) : ∃ n₀ : ℕ,
      ∀ (κ ι : Type*) [Fintype κ] [Fintype ι], n₀ ≤ Fintype.card ι →
      (Fintype.card κ : ℝ) ≤ A * Fintype.card ι → ∀ φ : ℝ, Fintype.card ι * φ ^ 2 ≤ 1 →
      ∀ γ ∈ Icc 0 Γ, ∀ σ : ℝ → ℝ, Measurable σ → ∫⁻ p in Icc s T₁ ×ˢ Icc s T₂, ENNReal.ofReal
        (K * (√(glmOverlapVariance κ ι μ ν f φ √p.1 √(γ + p.2) (σ p.1)) +
          √((Fintype.card ι : ℝ)⁻¹))) ≤ ENNReal.ofReal η := by
  obtain ⟨W, hW0, hW₁, hW₂⟩ : ∃ W, 0 < W ∧ T₁ - s ≤ W ∧ Γ + T₂ - s ≤ W :=
    ⟨max 1 (max (T₁ - s) (Γ + T₂ - s)), lt_max_of_lt_left one_pos,
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have hε : 0 < η / (2 * (K + 1) * W) := by positivity
  obtain ⟨n₁, hn₁⟩ := hf.exists_forall_lintegral_sqrt_glmOverlapVariance_le hB hA hs (Γ + T₂) hε
  have ht : Tendsto (fun n : ℕ => √((n : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa using tendsto_natCast_atTop_atTop.inv_tendsto_atTop.sqrt
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.1 (ht.eventually_le_const
    (by positivity : 0 < η / (2 * (K + 1) * W) / W))
  refine ⟨max n₁ n₂, fun κ ι _ _ hn hκ φ hφ γ hγ σ hσ => ?_⟩
  have h2 := hn₂ _ ((le_max_right _ _).trans hn)
  have hw := sqrt_nonneg ((Fintype.card ι : ℝ)⁻¹)
  generalize √((Fintype.card ι : ℝ)⁻¹) = w at h2 hw ⊢
  have hO := (hf.measurable_glmOverlapVariance κ ι hB).comp
    (f := fun p : ℝ × ℝ => (φ, √p.1, √(γ + p.2), σ p.1)) (by fun_prop)
  simp only [Function.comp_def] at hO
  have hshift (g : ℝ → ENNReal) :
      ∫⁻ b in Icc s T₂, g (γ + b) ≤ ∫⁻ b in Icc s (Γ + T₂), g b := by
    rw [← (measurePreserving_add_left volume γ).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addLeft γ) g (Icc s (Γ + T₂))]
    exact lintegral_mono_set (s := Icc s T₂) (t := (γ + ·) ⁻¹' Icc s (Γ + T₂))
      fun b hb => ⟨le_add_of_nonneg_of_le hγ.1 hb.1, add_le_add hγ.2 hb.2⟩
  have hin (a : ℝ) : ∫⁻ b in Icc s T₂, ENNReal.ofReal
      (K * (√(glmOverlapVariance κ ι μ ν f φ √a √(γ + b) (σ a)) + w)) ≤
        ENNReal.ofReal (K * (η / (2 * (K + 1) * W) + w * W)) := by
    refine (hshift fun b => ENNReal.ofReal
      (K * (√(glmOverlapVariance κ ι μ ν f φ √a √b (σ a)) + w))).trans ?_
    simp only [ENNReal.ofReal_mul hK, ENNReal.ofReal_add (sqrt_nonneg _) hw]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ measurable_const]
    rw [setLIntegral_const, volume_Icc, ENNReal.ofReal_add hε.le (by positivity),
      ENNReal.ofReal_mul hw]
    gcongr
    exact hn₁ κ ι ((le_max_left _ _).trans hn) hκ φ √a (σ a) hφ
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _
    ((hO.sqrt.add_const w).const_mul K).ennreal_ofReal.aemeasurable]
  refine (lintegral_mono hin).trans ?_
  rw [setLIntegral_const, volume_Icc]
  refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal hW₁) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : w * W ≤ η / (2 * (K + 1) * W) := (le_div_iff₀ hW0).1 h2
  calc _ ≤ K * (η / (2 * (K + 1) * W) + η / (2 * (K + 1) * W)) * W := by gcongr
    _ = K / (K + 1) * η := by field_simp; ring
    _ ≤ η := mul_le_of_le_one_left hη.le ((div_le_one (by positivity)).2 (by linarith))

end ProbabilityTheory.IsRegularOutputChannel
