/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IMMSE
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.JensenLog
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianPiExp

/-!
# Mismatched priors and reflection for the scalar Gaussian channel

For the scalar channel `Y = √s x + z`, the expected log-partition function with a mismatched prior
is at most the one with the true prior (Gibbs inequality, by Jensen's inequality for the
logarithm and the identity `∫ Z dN(0, 1) = 1`). Combined with the reflection symmetry
`Φ_den(μ⁻, s) = Φ_den(μ, s)`, this bounds the free entropy seen with a reflected hidden value.

## Main results

* `ProbabilityTheory.integral_scalarChannelZ_gaussian`: the Gaussian average of the likelihood
  ratio is one.
* `ProbabilityTheory.integral_log_scalarChannelZ_le_of_prior`: Gibbs inequality for priors.
* `ProbabilityTheory.scalarChannelFreeEntropy_map_neg`: reflection invariance of `Φ_den`.
* `ProbabilityTheory.integral_log_scalarChannelZ_neg_le`: reflected hidden value gives at most
  `Φ_den`.

## References

Krzakala and Zdeborová, *Statistical physics of inference*, Section 8.4.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set

namespace ProbabilityTheory


/-- The Gaussian average of the likelihood ratio of the scalar channel is one. -/
theorem integral_scalarChannelZ_gaussian (p : Measure ℝ) [IsProbabilityMeasure p] {R s : ℝ}
    (hp : ∀ᵐ x ∂p, |x| ≤ R) (hs : 0 ≤ s) :
    ∫ y, scalarChannelZ p s y ∂gaussianReal 0 1 = 1 := by
  have hR : 0 ≤ R := by
    obtain ⟨x, hx⟩ := hp.exists
    exact (abs_nonneg x).trans hx
  have hmeas : Measurable fun z : ℝ × ℝ => exp (scalarChannelEnergy s z.2 z.1) := by
    unfold scalarChannelEnergy; fun_prop
  have hint : Integrable (fun z : ℝ × ℝ => exp (scalarChannelEnergy s z.2 z.1))
      (p.prod (gaussianReal 0 1)) := by
    refine (((integrable_exp_mul_abs_gaussianReal (m := 0) (v := 1) (√s * R)).comp_snd p).const_mul
      (exp (s * R ^ 2 / 2))).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp] with z hz
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add, mul_comm (√s * R)]
    refine exp_le_exp.2 ?_
    have := abs_scalarChannelEnergy_le hs hz z.2
    linarith [le_abs_self (scalarChannelEnergy s z.2 z.1)]
  simp only [scalarChannelZ_def]
  rw [← integral_integral_swap (f := fun x y => exp (scalarChannelEnergy s y x)) hint]
  have h1 (x : ℝ) : ∫ y, exp (scalarChannelEnergy s y x) ∂gaussianReal 0 1 = 1 := by
    have e (y : ℝ) : exp (scalarChannelEnergy s y x) =
        exp (-(s * x ^ 2 / 2)) * exp ((√s * x) * y) := by
      rw [← exp_add]
      congr 1
      rw [scalarChannelEnergy_def]
      ring
    simp_rw [e]
    rw [integral_const_mul, integral_exp_mul_gaussianReal_zero_one, mul_pow, sq_sqrt hs,
      ← exp_add]
    simp
  simp [h1]

/-- **Gibbs inequality for the scalar channel (mismatched prior):** the expected log-partition
function of the scalar Gaussian channel with the prior `p` is at most the one with the true prior
`q`, when the hidden value is drawn from `q`. -/
theorem integral_log_scalarChannelZ_le_of_prior (p q : Measure ℝ) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] {R s : ℝ} (hp : ∀ᵐ x ∂p, |x| ≤ R) (hq : ∀ᵐ x ∂q, |x| ≤ R)
    (hs : 0 ≤ s) :
    ∫ z : ℝ × ℝ, log (scalarChannelZ p s (√s * z.1 + z.2)) ∂q.prod (gaussianReal 0 1) ≤
      ∫ z : ℝ × ℝ, log (scalarChannelZ q s (√s * z.1 + z.2)) ∂q.prod (gaussianReal 0 1) := by
  have hR : 0 ≤ R := by
    obtain ⟨x, hx⟩ := hp.exists
    exact (abs_nonneg x).trans hx
  have hlogint (r : Measure ℝ) [IsProbabilityMeasure r] (hr : ∀ᵐ x ∂r, |x| ≤ R) :
      Integrable (fun z : ℝ × ℝ => log (scalarChannelZ r s (√s * z.1 + z.2)))
        (q.prod (gaussianReal 0 1)) := by
    obtain ⟨C, c, hC, hc, hb⟩ := isExpBdd_log_Z hr hs
    simpa only [one_mul] using (integrable_prod_scalarChannel hq hs (φ := fun _ => 1)
      continuous_const (continuous_log_scalarChannelZ hr hs) hc (fun y => hb s ⟨hs, le_rfl⟩ y)).1
  set g : ℝ → ℝ := fun y => scalarChannelZ p s y / scalarChannelZ q s y with hg
  have hgc : Continuous g :=
    (continuous_scalarChannelZ hp s).div (continuous_scalarChannelZ hq s)
      fun y => (scalarChannelZ_pos hq hs y).ne'
  have hgb : ∀ y, |g y| ≤ exp (s * R ^ 2) * exp (2 * (√s * R) * |y|) := fun y => by
    have h1 := (scalarChannelZ_mem_Icc hp hs y).2
    have h2 := (scalarChannelZ_mem_Icc hq hs y).1
    rw [hg]
    simp only
    rw [abs_of_pos (div_pos (scalarChannelZ_pos hp hs y) (scalarChannelZ_pos hq hs y)),
      div_le_iff₀ (scalarChannelZ_pos hq hs y)]
    refine h1.trans ?_
    have e : exp (√s * R * |y| + s * R ^ 2 / 2) = exp (s * R ^ 2) * exp (2 * (√s * R) * |y|) *
        exp (-(√s * R * |y| + s * R ^ 2 / 2)) := by
      rw [← exp_add, ← exp_add]
      congr 1
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hc : 0 ≤ 2 * (√s * R) := by positivity
  have hf : Integrable (fun z : ℝ × ℝ => g (√s * z.1 + z.2)) (q.prod (gaussianReal 0 1)) := by
    simpa only [one_mul] using (integrable_prod_scalarChannel hq hs (φ := fun _ => 1)
      continuous_const hgc hc hgb).1
  have hpos (z : ℝ × ℝ) : 0 < g (√s * z.1 + z.2) :=
    div_pos (scalarChannelZ_pos hp hs _) (scalarChannelZ_pos hq hs _)
  have hlogf : Integrable (fun z : ℝ × ℝ => log (g (√s * z.1 + z.2)))
      (q.prod (gaussianReal 0 1)) := by
    refine ((hlogint p hp).sub (hlogint q hq)).congr (ae_of_all _ fun z => ?_)
    simp only [hg, Pi.sub_apply]
    rw [log_div (scalarChannelZ_pos hp hs _).ne' (scalarChannelZ_pos hq hs _).ne']
  have hmean : ∫ z : ℝ × ℝ, g (√s * z.1 + z.2) ∂q.prod (gaussianReal 0 1) = 1 := by
    have h := integral_prod_comp_add_eq_integral hq hs (φ := fun _ => 1) (g := g)
      continuous_const hgc hc hgb
    simp only [one_mul] at h
    rw [h]
    have e (y : ℝ) : g y * scalarChannelMoment q s y (fun _ => 1) = scalarChannelZ p s y := by
      have : scalarChannelMoment q s y (fun _ => 1) = scalarChannelZ q s y := by
        simp [scalarChannelMoment_def, scalarChannelZ_def]
      rw [this, hg]
      exact div_mul_cancel₀ _ (scalarChannelZ_pos hq hs y).ne'
    simp_rw [e]
    exact integral_scalarChannelZ_gaussian p hp hs
  have hJ := integral_log_le_log_of_integral_le (P := q.prod (gaussianReal 0 1)) (K := 1)
    (ae_of_all _ hpos) hf hlogf hmean.le
  rw [Real.log_one] at hJ
  have hsub : ∫ z : ℝ × ℝ, log (g (√s * z.1 + z.2)) ∂q.prod (gaussianReal 0 1) =
      ∫ z : ℝ × ℝ, log (scalarChannelZ p s (√s * z.1 + z.2)) ∂q.prod (gaussianReal 0 1) -
        ∫ z : ℝ × ℝ, log (scalarChannelZ q s (√s * z.1 + z.2)) ∂q.prod (gaussianReal 0 1) := by
    rw [← integral_sub (hlogint p hp) (hlogint q hq)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [hg]
    exact log_div (scalarChannelZ_pos hp hs _).ne' (scalarChannelZ_pos hq hs _).ne'
  linarith

/-- The likelihood ratio of the reflected prior is the reflected likelihood ratio. -/
theorem scalarChannelZ_map_neg (μ : Measure ℝ) (s y : ℝ) :
    scalarChannelZ (μ.map fun x => -x) s y = scalarChannelZ μ s (-y) := by
  rw [scalarChannelZ_def, integral_map measurable_neg.aemeasurable (by
    unfold scalarChannelEnergy; fun_prop), scalarChannelZ_def]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [scalarChannelEnergy_def]
  congr 1
  ring

/-- The reflected prior is supported in the same interval. -/
theorem ae_abs_le_map_neg {μ : Measure ℝ} {R : ℝ} (hμ : ∀ᵐ x ∂μ, |x| ≤ R) :
    ∀ᵐ x ∂μ.map (fun x : ℝ => -x), |x| ≤ R := by
  rw [ae_map_iff measurable_neg.aemeasurable (measurableSet_le (by fun_prop) (by fun_prop))]
  filter_upwards [hμ] with x hx
  simpa using hx

/-- **Reflection symmetry of the scalar free entropy:** `Φ_den(μ⁻, s) = Φ_den(μ, s)`. -/
theorem scalarChannelFreeEntropy_map_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] {R s : ℝ}
    (hμ : ∀ᵐ x ∂μ, |x| ≤ R) (hs : 0 ≤ s) :
    scalarChannelFreeEntropy (μ.map fun x => -x) s = scalarChannelFreeEntropy μ s := by
  have hmn : MeasurePreserving (fun x : ℝ => -x) μ (μ.map fun x => -x) :=
    ⟨measurable_neg, rfl⟩
  have hγ : MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg, by simp⟩
  have : IsProbabilityMeasure (μ.map fun x : ℝ => -x) :=
    inferInstance
  have hcont := continuous_log_scalarChannelZ (ae_abs_le_map_neg hμ) hs
  have hg : Measurable fun z : ℝ × ℝ =>
      log (scalarChannelZ (μ.map fun x : ℝ => -x) s (√s * z.1 + z.2)) :=
    hcont.measurable.comp (by fun_prop)
  rw [scalarChannelFreeEntropy_def, scalarChannelFreeEntropy_def,
    ← (hmn.prod hγ).integral_comp_of_aestronglyMeasurable hg.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [Prod.map, scalarChannelZ_map_neg]
  congr 3
  ring

/-- **Negative overlap.** Taking the hidden value reflected, the expected log-partition function
with the prior `μ` is at most the free entropy `Φ_den(μ, s)`. -/
theorem integral_log_scalarChannelZ_neg_le (μ : Measure ℝ) [IsProbabilityMeasure μ] {R s : ℝ}
    (hμ : ∀ᵐ x ∂μ, |x| ≤ R) (hs : 0 ≤ s) :
    ∫ z : ℝ × ℝ, log (scalarChannelZ μ s (√s * -z.1 + z.2)) ∂μ.prod (gaussianReal 0 1) ≤
      scalarChannelFreeEntropy μ s := by
  have hmn : MeasurePreserving (fun x : ℝ => -x) μ (μ.map fun x => -x) :=
    ⟨measurable_neg, rfl⟩
  have : IsProbabilityMeasure (μ.map fun x : ℝ => -x) :=
    inferInstance
  have hcont := continuous_log_scalarChannelZ hμ hs
  have hg : Measurable fun z : ℝ × ℝ => log (scalarChannelZ μ s (√s * z.1 + z.2)) :=
    hcont.measurable.comp (by fun_prop)
  have h := integral_log_scalarChannelZ_le_of_prior μ (μ.map fun x : ℝ => -x) hμ
    (ae_abs_le_map_neg hμ) hs
  have hL : ∫ z : ℝ × ℝ, log (scalarChannelZ μ s (√s * -z.1 + z.2)) ∂μ.prod (gaussianReal 0 1) =
      ∫ z : ℝ × ℝ, log (scalarChannelZ μ s (√s * z.1 + z.2))
        ∂(μ.map fun x : ℝ => -x).prod (gaussianReal 0 1) :=
    (hmn.prod (MeasurePreserving.id (gaussianReal 0 1))).integral_comp_of_aestronglyMeasurable
      hg.aestronglyMeasurable
  calc ∫ z : ℝ × ℝ, log (scalarChannelZ μ s (√s * -z.1 + z.2)) ∂μ.prod (gaussianReal 0 1)
      = ∫ z : ℝ × ℝ, log (scalarChannelZ μ s (√s * z.1 + z.2))
        ∂(μ.map fun x : ℝ => -x).prod (gaussianReal 0 1) := hL
    _ ≤ scalarChannelFreeEntropy (μ.map fun x : ℝ => -x) s := h
    _ = scalarChannelFreeEntropy μ s := scalarChannelFreeEntropy_map_neg μ hμ hs

end ProbabilityTheory
