/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.HalfspaceMassLowerBound
public import LeanMachineLearning.ForMathlib.Probability.Moments.NegativeMoment

/-!
# Negative moments of the mass of a random half-space

Let `u` be a centered Gaussian process with unit variances on a probability space `(T, ν)`, and let
`G` be a probability measure with a bounded density `W / ∫ W` with respect to `ν`. If two
independent points of `ν` rarely have a covariance larger than `1 / 2`, then the mass
`G {t | τ ≤ u t}` has a small negative moment, which is bounded by a function of `τ` only. The mass
is truncated from below at a level `b`, which depends on the probability of a large covariance.

In the applications `ν` is the uniform measure of the discrete cube, and `W` is a product of
functions of other independent Gaussian processes. The bound for one process then controls the
quotient of two successive partition functions, uniformly in `W`.

## Main results

* `ProbabilityTheory.IsGaussianProcess.integral_max_measureReal_rpow_neg_le`: the bound
  `𝔼 max(b, G {t | τ ≤ u t}) ^ (-1 / 6144) ≤ 2 exp (2 + τ² / 2)`, if the covariance is larger than
  `1 / 2` with `G ⊗ G`-probability at most `b ^ 12`.
* `ProbabilityTheory.IsGaussianProcess.integral_max_integral_mul_rpow_neg_le`: the bound for a
  weight `W` with values in `[0, 1]` and for a function `w` with `1_[τ, ∞) ≤ w ≤ 1` of the process.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Section 9.2, Lemma 9.2.2.
-/

@[expose] public section

open MeasureTheory Set

namespace MeasureTheory

/-- **Normalization of a bounded weight.** A weight `W` with values in `[0, 1]` and a positive
integral `Z` defines a probability measure `G` with density `W / Z`. A set of pairs has a
`G ⊗ G`-probability which is at most `Z⁻²` times its probability for the reference measure. -/
theorem exists_isProbabilityMeasure_integral_eq_div {T : Type*} [MeasurableSpace T]
    {ν : Measure T} [IsProbabilityMeasure ν] {W : T → ℝ} (hW : Measurable W)
    (hW0 : ∀ t, 0 ≤ W t) (hW1 : ∀ t, W t ≤ 1) (hZ : 0 < ∫ t, W t ∂ν) :
    ∃ G : Measure T, IsProbabilityMeasure G ∧
      (∀ g : T → ℝ, ∫ t, g t ∂G = (∫ t, W t * g t ∂ν) / ∫ t, W t ∂ν) ∧
      ∀ S : Set (T × T), (G.prod G).real S ≤ (ν.prod ν).real S / (∫ t, W t ∂ν) ^ 2 := by
  set Z := ∫ t, W t ∂ν with hZd
  have hWi : Integrable W ν := .of_bound hW.aestronglyMeasurable 1
    (.of_forall fun t => by rw [Real.norm_of_nonneg (hW0 t)]; exact hW1 t)
  have hd0 (t : T) : 0 ≤ W t / Z := div_nonneg (hW0 t) hZ.le
  have hint (g : T → ℝ) : ∫ t, g t ∂ν.withDensity (fun t => ENNReal.ofReal (W t / Z)) =
      (∫ t, W t * g t ∂ν) / Z := by
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => by simp),
      ← integral_div]
    exact integral_congr_ae (.of_forall fun t => by
      simp only [ENNReal.toReal_ofReal (hd0 t), smul_eq_mul]; ring)
  have hfin : IsFiniteMeasure (ν.withDensity fun t => ENNReal.ofReal (W t / Z)) :=
    isFiniteMeasure_withDensity_ofReal (hWi.div_const Z).hasFiniteIntegral
  have hone : IsProbabilityMeasure (ν.withDensity fun t => ENNReal.ofReal (W t / Z)) := by
    have h := hint fun _ => 1
    simp only [mul_one, integral_const, smul_eq_mul, ← hZd, div_self hZ.ne'] at h
    exact (isProbabilityMeasure_iff_real).2 h
  refine ⟨_, hone, hint, fun S => ?_⟩
  have hle : ν.withDensity (fun t => ENNReal.ofReal (W t / Z)) ≤ ENNReal.ofReal Z⁻¹ • ν := by
    rw [← withDensity_const]
    refine withDensity_mono (.of_forall fun t => ENNReal.ofReal_le_ofReal ?_)
    rw [← one_div]
    exact div_le_div_of_nonneg_right (hW1 t) hZ.le
  have h := Measure.prod_mono hle hle S
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hZ.le)] at h
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    h).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), measureReal_def]
  field_simp

end MeasureTheory

namespace ProbabilityTheory

variable {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω] {P : Measure Ω} {u : T → Ω → ℝ}
  {b τ : ℝ}

/-- The mass of the random set where a jointly measurable function is at least `τ` is
measurable. -/
theorem measurable_measureReal_setOf_le {G : Measure T} [SFinite G]
    (hum : Measurable fun z : T × Ω => u z.1 z.2) (τ : ℝ) :
    Measurable fun ω => G.real {t | τ ≤ u t ω} :=
  (measurable_measure_prodMk_right (measurableSet_le measurable_const hum)).ennreal_toReal

/-- `log 4 ≤ 2` and `log 8 ≤ 3`, with the signs of the two numbers. -/
private theorem log_four_and_log_eight :
    (0 ≤ Real.log 4 ∧ Real.log 4 ≤ 2) ∧ 0 ≤ Real.log 8 ∧ Real.log 8 ≤ 3 := by
  refine ⟨⟨Real.log_nonneg (by norm_num), ?_⟩, Real.log_nonneg (by norm_num), ?_⟩
  · rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  · rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]

/-- **The mass of a random half-space, truncated from below, is unlikely to be small.** This is
the bound `IsGaussianProcess.measureReal_measureReal_le_le_rpow` for unit variances and the
covariance level `1 / 2`, for all `x ≤ x₀` with `x₀ = exp (-(74 + 3072 log 8 + 3072 τ²))`. -/
theorem IsGaussianProcess.measureReal_max_measureReal_le_le_rpow {G : Measure T}
    [IsProbabilityMeasure G] (hu : IsGaussianProcess u P)
    (hum : Measurable fun z : T × Ω => u z.1 z.2) (hu0 : ∀ t, ∫ ω, u t ω ∂P = 0)
    (hu1 : ∀ t, ∫ ω, u t ω ^ 2 ∂P = 1) (hb : 0 < b)
    (hcov : (G.prod G).real {q | 1 / 2 < ∫ ω, u q.1 ω * u q.2 ω ∂P} ≤ b ^ 12) {x x₀ : ℝ}
    (hx₀ : x₀ = Real.exp (-(74 + 3072 * Real.log 8 + 3072 * τ ^ 2))) (hx : 0 < x)
    (hxx : x ≤ x₀) :
    P.real {ω | max b (G.real {t | τ ≤ u t ω}) ≤ x} ≤ (x / x₀) ^ (1 / 3072 : ℝ) := by
  have := hu.isProbabilityMeasure
  obtain ⟨hl4, hl8⟩ := log_four_and_log_eight
  rcases lt_or_ge x b with hxb | hxb
  · have h : {ω | max b (G.real {t | τ ≤ u t ω}) ≤ x} = ∅ :=
      eq_empty_of_forall_notMem fun ω hω => (hxb.trans_le (le_max_left _ _)).not_ge hω
    rw [h, measureReal_empty, hx₀]
    positivity
  have hc : 1 - b ^ 12 ≤ (G.prod G).real {q | ∫ ω, u q.1 ω * u q.2 ω ∂P ≤ 1 / 2} := by
    have hcm : Measurable fun q : T × T => ∫ ω, u q.1 ω * u q.2 ω ∂P := by
      refine (StronglyMeasurable.integral_prod_right (f := fun (q : T × T) ω => u q.1 ω * u q.2 ω)
        (Measurable.stronglyMeasurable ?_)).measurable
      exact (hum.comp (by fun_prop : Measurable fun z : (T × T) × Ω => (z.1.1, z.2))).mul
        (hum.comp (by fun_prop : Measurable fun z : (T × T) × Ω => (z.1.2, z.2)))
    have h := probReal_compl_eq_one_sub (μ := G.prod G) (measurableSet_lt measurable_const hcm :
      MeasurableSet {q : T × T | 1 / 2 < ∫ ω, u q.1 ω * u q.2 ω ∂P})
    simp only [compl_ofPred, not_lt] at h
    linarith
  have hlog : 72 + 3072 * Real.log 8 + 3072 * τ ^ 2 ≤ Real.log (4 * x)⁻¹ := by
    have h := Real.log_le_log hx hxx
    rw [hx₀, Real.log_exp] at h
    rw [Real.log_inv, Real.log_mul (by norm_num) hx.ne']
    linarith [hl4.2]
  have h := hu.measureReal_measureReal_le_le_rpow (G := G) hum hu0 (b := 1) (c := 1 / 2) (d := 1)
    (ε := 4 * x) (τ := τ) (η := b ^ 12) (by norm_num) (by norm_num) le_rfl
    (by simp only [hu1, le_refl, and_self, ofPred_true, probReal_univ]
        linarith [pow_pos hb 12]) hc (by linarith)
    (by linarith [hl8.1, sq_nonneg τ]) (by linarith [hl8.1, sq_nonneg τ]) (by
      have h1 : b ^ 12 ≤ x ^ 12 := pow_le_pow_left₀ hb.le hxb 12
      rw [mul_pow]
      linarith [pow_pos hx 12])
  refine (measureReal_mono fun ω hω => ?_).trans (h.trans ?_)
  · simp only [mem_ofPred_eq] at hω ⊢
    linarith [(le_max_right b (G.real {t | τ ≤ u t ω})).trans hω]
  have h8 : (8 : ℝ) = (Real.exp (3072 * Real.log 8)) ^ (1 / 3072 : ℝ) := by
    rw [← Real.exp_mul, show 3072 * Real.log 8 * (1 / 3072) = Real.log 8 by ring,
      Real.exp_log (by norm_num)]
  rw [show ((1 : ℝ) - 1 / 2) ^ 2 / (768 * 1 ^ 2) = 1 / 3072 by norm_num]
  nth_rewrite 1 [h8]
  rw [← Real.mul_rpow (Real.exp_pos _).le (by linarith)]
  refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
  rw [div_eq_mul_inv, hx₀, ← Real.exp_neg, neg_neg, ← mul_assoc, mul_comm _ x]
  refine mul_le_mul_of_nonneg_left ?_ hx.le
  calc Real.exp (3072 * Real.log 8) * 4
      = Real.exp (3072 * Real.log 8 + Real.log 4) := by
        rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    _ ≤ _ := Real.exp_le_exp.2 (by linarith [hl4.2, sq_nonneg τ])

/-- **A negative moment of the mass of a random half-space.** Let `u` be a centered Gaussian process
with unit variances, and let the covariance of two independent points of `G` be larger than `1 / 2`
with probability at most `b ^ 12`. Then the mass `G {t | τ ≤ u t}`, truncated from below at `b`, has
a negative moment which is bounded by a function of `τ`. -/
theorem IsGaussianProcess.integral_max_measureReal_rpow_neg_le {G : Measure T}
    [IsProbabilityMeasure G] (hu : IsGaussianProcess u P)
    (hum : Measurable fun z : T × Ω => u z.1 z.2) (hu0 : ∀ t, ∫ ω, u t ω ∂P = 0)
    (hu1 : ∀ t, ∫ ω, u t ω ^ 2 ∂P = 1) (hb : 0 < b)
    (hcov : (G.prod G).real {q | 1 / 2 < ∫ ω, u q.1 ω * u q.2 ω ∂P} ≤ b ^ 12) :
    ∫ ω, max b (G.real {t | τ ≤ u t ω}) ^ (-(1 / 6144) : ℝ) ∂P ≤
      2 * Real.exp (2 + τ ^ 2 / 2) := by
  have := hu.isProbabilityMeasure
  have h := (integrable_rpow_neg_of_measureReal_le_le (P := P)
    (measurable_const.max (measurable_measureReal_setOf_le (G := G) hum τ)).aemeasurable
    (.of_forall fun ω => hb.le.trans (le_max_left _ _))
    (Real.exp_pos _) (by norm_num : (0 : ℝ) < 1 / 6144)
    (by norm_num : (1 : ℝ) / 6144 < 1 / 3072)
    fun x hx hxx => hu.measureReal_max_measureReal_le_le_rpow hum hu0 hu1 hb hcov rfl hx hxx).2
  refine h.trans ?_
  rw [← Real.exp_mul, show (1 / 3072 : ℝ) / (1 / 3072 - 1 / 6144) = 2 by norm_num, mul_comm]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (by linarith [log_four_and_log_eight.2.2])) (by norm_num)

/-- **The negative moment for a function instead of a half-space:** the bound of
`IsGaussianProcess.integral_max_measureReal_rpow_neg_le` for the integral of `w (u t)`, where
`1_[τ, ∞) ≤ w ≤ 1`. -/
theorem IsGaussianProcess.integral_max_integral_comp_rpow_neg_le {G : Measure T}
    [IsProbabilityMeasure G] (hu : IsGaussianProcess u P)
    (hum : Measurable fun z : T × Ω => u z.1 z.2) (hu0 : ∀ t, ∫ ω, u t ω ∂P = 0)
    (hu1 : ∀ t, ∫ ω, u t ω ^ 2 ∂P = 1) (hb : 0 < b)
    (hcov : (G.prod G).real {q | 1 / 2 < ∫ ω, u q.1 ω * u q.2 ω ∂P} ≤ b ^ 12) {w : ℝ → ℝ}
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1) (hwτ : ∀ x, τ ≤ x → w x = 1) :
    ∫ ω, max b (∫ t, w (u t ω) ∂G) ^ (-(1 / 6144) : ℝ) ∂P ≤ 2 * Real.exp (2 + τ ^ 2 / 2) := by
  have := hu.isProbabilityMeasure
  have hle (ω : Ω) : G.real {t | τ ≤ u t ω} ≤ ∫ t, w (u t ω) ∂G := by
    have hset : MeasurableSet {t | τ ≤ u t ω} :=
      measurableSet_le measurable_const (hum.comp measurable_prodMk_right)
    rw [← integral_indicator_one hset]
    refine integral_mono ((integrable_const 1).indicator hset) (.of_bound
      (hw.comp (hum.comp measurable_prodMk_right)).aestronglyMeasurable 1
      (.of_forall fun t => by rw [Real.norm_of_nonneg (hw0 _)]; exact hw1 _)) fun t => ?_
    by_cases ht : τ ≤ u t ω
    · simp [indicator_of_mem (show t ∈ {t | τ ≤ u t ω} from ht), hwτ _ ht]
    · simp [indicator_of_notMem (show t ∉ {t | τ ≤ u t ω} from ht), hw0]
  refine (integral_mono_of_nonneg (.of_forall fun ω => by positivity) (.of_bound
    ((measurable_const.max (measurable_measureReal_setOf_le (G := G) hum τ)).pow_const
      _).aestronglyMeasurable (b ^ (-(1 / 6144) : ℝ)) (.of_forall fun ω => ?_))
    (.of_forall fun ω => ?_)).trans (hu.integral_max_measureReal_rpow_neg_le hum hu0 hu1 hb hcov)
  · rw [Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos hb (le_max_left _ _) (by norm_num)
  · exact Real.rpow_le_rpow_of_nonpos (by positivity) (max_le_max le_rfl (hle ω)) (by norm_num)

/-- **One Gaussian factor and a negative moment of a partition function.** Let `W` be a weight with
values in `[0, 1]`, and let `w` be a function with `1_[τ, ∞) ≤ w ≤ 1`. If the covariance of two
independent points of `ν` is larger than `1 / 2` with probability at most `b ^ 14`, then the factor
`w (u t)` multiplies the negative moment of the integral of `W`, truncated at `b`, by at most a
function of `τ`. If the integral of `W` is below `b`, then both truncated numbers are `b`. -/
theorem IsGaussianProcess.integral_max_integral_mul_rpow_neg_le {ν : Measure T}
    [IsProbabilityMeasure ν] (hu : IsGaussianProcess u P)
    (hum : Measurable fun z : T × Ω => u z.1 z.2) (hu0 : ∀ t, ∫ ω, u t ω ∂P = 0)
    (hu1 : ∀ t, ∫ ω, u t ω ^ 2 ∂P = 1) (hb : 0 < b)
    (hcov : (ν.prod ν).real {q | 1 / 2 < ∫ ω, u q.1 ω * u q.2 ω ∂P} ≤ b ^ 14) {W : T → ℝ}
    (hW : Measurable W) (hW0 : ∀ t, 0 ≤ W t) (hW1 : ∀ t, W t ≤ 1) {w : ℝ → ℝ} (hw : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1) (hwτ : ∀ x, τ ≤ x → w x = 1) :
    ∫ ω, max b (∫ t, W t * w (u t ω) ∂ν) ^ (-(1 / 6144) : ℝ) ∂P ≤
      2 * Real.exp (2 + τ ^ 2 / 2) * max b (∫ t, W t ∂ν) ^ (-(1 / 6144) : ℝ) := by
  have := hu.isProbabilityMeasure
  have hA : 1 ≤ 2 * Real.exp (2 + τ ^ 2 / 2) := by
    linarith [Real.one_le_exp (by positivity : 0 ≤ 2 + τ ^ 2 / 2)]
  have hWi : Integrable W ν := .of_bound hW.aestronglyMeasurable 1
    (.of_forall fun t => by rw [Real.norm_of_nonneg (hW0 t)]; exact hW1 t)
  rcases lt_or_ge (∫ t, W t ∂ν) b with hZb | hZb
  · have h (ω : Ω) : max b (∫ t, W t * w (u t ω) ∂ν) = b :=
      max_eq_left ((integral_mono_of_nonneg (.of_forall fun t => mul_nonneg (hW0 t) (hw0 _)) hWi
        (.of_forall fun t => mul_le_of_le_one_right (hW0 t) (hw1 _))).trans hZb.le)
    simp only [h, max_eq_left hZb.le, integral_const, probReal_univ, one_smul]
    exact le_mul_of_one_le_left (by positivity) hA
  have hZ : 0 < ∫ t, W t ∂ν := hb.trans_le hZb
  have hZ1 : ∫ t, W t ∂ν ≤ 1 := by simpa using integral_mono hWi (integrable_const 1) hW1
  obtain ⟨G, hG, hGi, hGp⟩ := exists_isProbabilityMeasure_integral_eq_div hW hW0 hW1 hZ
  have hGcov : (G.prod G).real {q | 1 / 2 < ∫ ω, u q.1 ω * u q.2 ω ∂P} ≤ b ^ 12 := by
    refine (hGp _).trans ((div_le_iff₀ (by positivity)).2 (hcov.trans ?_))
    rw [show b ^ 14 = b ^ 12 * b ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le hZb 2) (by positivity)
  have h := hu.integral_max_integral_comp_rpow_neg_le (τ := τ) hum hu0 hu1 hb hGcov hw hw0 hw1 hwτ
  have hm : Measurable fun ω => ∫ t, w (u t ω) ∂G :=
    ((hw.comp (hum.comp measurable_swap)).stronglyMeasurable.integral_prod_right'
      (ν := G)).measurable
  have hle (ω : Ω) : (∫ t, W t ∂ν) * max b (∫ t, w (u t ω) ∂G) ≤
      max b (∫ t, W t * w (u t ω) ∂ν) := by
    rw [mul_max_of_nonneg _ _ hZ.le, hGi, mul_div_cancel₀ _ hZ.ne']
    exact max_le_max (mul_le_of_le_one_left hb.le hZ1) le_rfl
  have hint : Integrable (fun ω => max b (∫ t, w (u t ω) ∂G) ^ (-(1 / 6144) : ℝ)) P :=
    .of_bound ((measurable_const.max hm).pow_const _).aestronglyMeasurable
      (b ^ (-(1 / 6144) : ℝ)) (.of_forall fun ω => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact Real.rpow_le_rpow_of_nonpos hb (le_max_left _ _) (by norm_num))
  rw [max_eq_right hZb, mul_comm]
  calc ∫ ω, max b (∫ t, W t * w (u t ω) ∂ν) ^ (-(1 / 6144) : ℝ) ∂P
      ≤ ∫ ω, (∫ t, W t ∂ν) ^ (-(1 / 6144) : ℝ) *
          max b (∫ t, w (u t ω) ∂G) ^ (-(1 / 6144) : ℝ) ∂P := by
        refine integral_mono_of_nonneg (.of_forall fun ω => by positivity)
          (hint.const_mul _) (.of_forall fun ω => ?_)
        simp only
        rw [← Real.mul_rpow hZ.le (by positivity)]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (hle ω) (by norm_num)
    _ = (∫ t, W t ∂ν) ^ (-(1 / 6144) : ℝ) *
          ∫ ω, max b (∫ t, w (u t ω) ∂G) ^ (-(1 / 6144) : ℝ) ∂P := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

end ProbabilityTheory
