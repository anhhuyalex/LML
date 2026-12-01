/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Moments.Variance
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.SqSub

/-!
# Extended variance under almost everywhere convergence

The extended variance is half the integral of the squared difference of two independent copies.
Fatou's lemma for that integral gives lower semicontinuity without assuming convergence of means.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace ProbabilityTheory

/-- Twice the variance of a square-integrable random variable equals the integral of the
squared difference of two independent copies. -/
theorem integral_prod_sq_sub_eq_two_mul_variance
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : Ω → ℝ} (hg : MemLp g 2 μ) :
    (∫ z : Ω × Ω, (g z.1 - g z.2) ^ 2 ∂μ.prod μ) = 2 * Var[g; μ] := by
  have hd : MemLp (fun z : Ω × Ω => g z.1 - g z.2) 2 (μ.prod μ) :=
    (hg.comp_fst μ).sub (hg.comp_snd μ)
  have hmean : (∫ z : Ω × Ω, g z.1 - g z.2 ∂μ.prod μ) = 0 := by
    have hi := hg.integrable one_le_two
    rw [integral_sub (hi.comp_fst μ) (hi.comp_snd μ), integral_fun_fst g, integral_fun_snd g,
      sub_self]
  have hv := variance_add_prod hg hg.neg
  simp only [Pi.neg_apply, ← sub_eq_add_neg, variance_neg, ← two_mul] at hv
  rw [variance_eq_sub hd, hmean, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at hv
  simpa only [Pi.pow_apply] using hv


/-- Twice the extended variance equals the integral of the squared difference of independent
copies. This includes the case of a random variable with infinite second moment. -/
theorem lintegral_prod_sq_sub_eq_two_mul_evariance
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : Ω → ℝ} (hg : AEMeasurable g μ) :
    (∫⁻ z : Ω × Ω, ENNReal.ofReal ((g z.1 - g z.2) ^ 2) ∂μ.prod μ) = 2 * evariance g μ := by
  have hm : AEMeasurable (fun z : Ω × Ω => (g z.1 - g z.2) ^ 2) (μ.prod μ) :=
    (hg.comp_fst.sub hg.comp_snd).pow_const 2
  by_cases h : MemLp g 2 μ
  · have hd : MemLp (fun z : Ω × Ω => g z.1 - g z.2) 2 (μ.prod μ) :=
      (h.comp_fst μ).sub (h.comp_snd μ)
    rw [← ofReal_integral_eq_lintegral_ofReal hd.integrable_sq (ae_of_all _ fun _ => sq_nonneg _),
      integral_prod_sq_sub_eq_two_mul_variance h,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), h.ofReal_variance_eq]
    norm_num
  · rw [evariance_eq_top hg.aestronglyMeasurable h, ENNReal.mul_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)]
    by_contra! hfin
    have hi := (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _)).mp hfin
    obtain ⟨y, hy⟩ := hi.prod_left_ae.exists
    have hj := integrable_norm_sub_pow_of_integrable_norm_sub_pow hg.aestronglyMeasurable
      (m := 2) (c := g y) (by simpa only [Real.norm_eq_abs, sq_abs] using hy) 0
    exact h ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr (by
      simpa only [sub_zero, Real.norm_eq_abs, sq_abs] using hj))

/-- Extended variance is lower semicontinuous under almost everywhere convergence. -/
theorem evariance_le_liminf_of_ae_tendsto
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {X : Ω → ℝ} {Y : ι → Ω → ℝ}
    (hm : ∀ i, AEMeasurable (Y i) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i => Y i x) l (𝓝 (X x))) :
    evariance X μ ≤ liminf (fun i => evariance (Y i) μ) l := by
  have hX := aemeasurable_of_tendsto_metrizable_ae l hm hlim
  let F (i : ι) (z : Ω × Ω) := ENNReal.ofReal ((Y i z.1 - Y i z.2) ^ 2)
  let f (z : Ω × Ω) := ENNReal.ofReal ((X z.1 - X z.2) ^ 2)
  have hF (i : ι) : AEMeasurable (F i) (μ.prod μ) :=
    ((hm i).comp_fst.sub (hm i).comp_snd).pow_const 2 |>.ennreal_ofReal
  have hf : ∀ᵐ z ∂μ.prod μ, Tendsto (fun i => F i z) l (𝓝 (f z)) := by
    have h₁ := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hlim
    have h₂ := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hlim
    filter_upwards [h₁, h₂] with z hz₁ hz₂
    exact ENNReal.tendsto_ofReal ((hz₁.sub hz₂).pow 2)
  have h := calc
    (∫⁻ z, f z ∂μ.prod μ) = ∫⁻ z, liminf (fun i => F i z) l ∂μ.prod μ :=
      lintegral_congr_ae (hf.mono fun _ hz => hz.liminf_eq.symm)
    _ ≤ liminf (fun i => ∫⁻ z, F i z ∂μ.prod μ) l := lintegral_liminf_le' hF
  dsimp only [F, f] at h
  simp_rw [lintegral_prod_sq_sub_eq_two_mul_evariance hX,
    fun i => lintegral_prod_sq_sub_eq_two_mul_evariance (hm i)] at h
  -- Multiplication by a positive finite scalar commutes with the lower limit.
  exact (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).mp
    (h.trans_eq (by rw [ENNReal.liminf_const_mul_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]))

end ProbabilityTheory
