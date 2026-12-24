/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Quantitative convexity of the log-partition function

The function `f ↦ log ∫ exp f` is convex. This file gives an upper and a lower bound of its second
order term: Hoeffding's bound for a bounded perturbation, and a strong form of midpoint convexity.

## Main declarations

* `ProbabilityTheory.log_integral_exp_add_le_of_mem_Icc`: Hoeffding's bound.
* `ProbabilityTheory.two_mul_log_integral_exp_half_add_le`: strong midpoint convexity.
-/

@[expose] public section

open MeasureTheory Real

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g φ : Ω → ℝ}

/-- **Hoeffding's bound for a log-partition function.** A perturbation `g` with values in `[a, b]`
changes `log ∫ exp f` at most by its mean under the Gibbs measure of `f` and by `(b - a)² / 8`. -/
theorem log_integral_exp_add_le_of_mem_Icc [NeZero μ] (hf : Integrable (fun ω => exp (f ω)) μ)
    (hg : AEStronglyMeasurable g μ) {a b : ℝ} (hab : ∀ᵐ ω ∂μ, g ω ∈ Set.Icc a b) :
    log (∫ ω, exp (f ω + g ω) ∂μ) ≤
      log (∫ ω, exp (f ω) ∂μ) + ∫ ω, g ω ∂μ.tilted f + (b - a) ^ 2 / 8 := by
  have := isProbabilityMeasure_tilted hf
  have hac := tilted_absolutelyContinuous μ f
  have hH := hasSubgaussianMGF_of_mem_Icc (μ := μ.tilted f) (hg.mono_ac hac).aemeasurable
    (hac.ae_le hab)
  have h1 := hH.mgf_le 1
  have hZ := integral_exp_pos hf
  have hint : Integrable (fun ω => exp (f ω + g ω)) μ := by
    simp only [exp_add]
    refine hf.mul_bdd (c := exp b) (Real.continuous_exp.comp_aestronglyMeasurable hg)
      (hab.mono fun ω hω => ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.2 hω.2
  have h2 : ∫ ω, exp (g ω) ∂μ.tilted f = (∫ ω, exp (f ω + g ω) ∂μ) / ∫ ω, exp (f ω) ∂μ := by
    rw [integral_exp_tilted]
    rfl
  have h3 : mgf (fun ω => g ω - ∫ ω, g ω ∂μ.tilted f) (μ.tilted f) 1 =
      exp (-∫ ω, g ω ∂μ.tilted f) * ((∫ ω, exp (f ω + g ω) ∂μ) / ∫ ω, exp (f ω) ∂μ) := by
    rw [← h2, ← integral_const_mul, mgf]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only [one_mul, ← exp_add]
    ring_nf
  have hpos := integral_exp_pos hint
  rw [h3] at h1
  have h4 := log_le_log (by positivity) h1
  rw [log_exp, log_mul (exp_ne_zero _) (by positivity), log_exp, log_div hpos.ne' hZ.ne'] at h4
  have h5 : ((‖b - a‖₊ / 2) ^ 2 : NNReal) * (1 : ℝ) ^ 2 / 2 = (b - a) ^ 2 / 8 := by
    push_cast
    rw [norm_eq_abs, div_pow, sq_abs]
    ring
  rw [h5] at h4
  linarith

/-- **Strong midpoint convexity of the log-partition function.** The gap in the midpoint convexity
of `f ↦ log ∫ exp f` is at least a quarter of the square of the difference of the two Gibbs means of
any function `φ` with `|φ| ≤ 1`. This is a weighted form of Le Cam's inequality between the
Hellinger affinity and the total variation, which is
`TauCeti.sq_hellingerAffinity_add_sq_tvDist_div_two_le_one` in Tau Ceti. -/
theorem two_mul_log_integral_exp_half_add_le [NeZero μ]
    (hf : Integrable (fun ω => exp (f ω)) μ) (hg : Integrable (fun ω => exp (g ω)) μ)
    (hφ : AEStronglyMeasurable φ μ) (hφ1 : ∀ᵐ ω ∂μ, |φ ω| ≤ 1) :
    2 * log (∫ ω, exp ((f ω + g ω) / 2) ∂μ) ≤
      log (∫ ω, exp (f ω) ∂μ) + log (∫ ω, exp (g ω) ∂μ) -
        (∫ ω, φ ω ∂μ.tilted f - ∫ ω, φ ω ∂μ.tilted g) ^ 2 / 4 := by
  set F := ∫ ω, exp (f ω) ∂μ with hF
  set G := ∫ ω, exp (g ω) ∂μ with hG
  have hF0 : 0 < F := integral_exp_pos hf
  have hG0 : 0 < G := integral_exp_pos hg
  -- the square roots of the two densities
  let p : Ω → ℝ := fun ω => exp (f ω / 2) / √F
  let r : Ω → ℝ := fun ω => exp (g ω / 2) / √G
  have hsq (t : ℝ) : exp (t / 2) ^ 2 = exp t := by rw [← exp_natCast_mul]; ring_nf
  have hm {f : Ω → ℝ} (hf : Integrable (fun ω => exp (f ω)) μ) :
      AEStronglyMeasurable (fun ω => exp (f ω / 2)) μ :=
    (((aemeasurable_of_aemeasurable_exp hf.aemeasurable).div_const 2).exp).aestronglyMeasurable
  have hp : MemLp p 2 μ := ((memLp_two_iff_integrable_sq (hm hf)).2
    (by simpa only [hsq] using hf)).mul_const (√F)⁻¹
  have hr : MemLp r 2 μ := ((memLp_two_iff_integrable_sq (hm hg)).2
    (by simpa only [hsq] using hg)).mul_const (√G)⁻¹
  have hp2 (ω : Ω) : p ω ^ 2 = exp (f ω) / F := by
    simp only [p, div_pow, hsq, sq_sqrt hF0.le]
  have hr2 (ω : Ω) : r ω ^ 2 = exp (g ω) / G := by
    simp only [r, div_pow, hsq, sq_sqrt hG0.le]
  have hp1 : ∫ ω, p ω ^ 2 ∂μ = 1 := by simp only [hp2, integral_div, ← hF, div_self hF0.ne']
  have hr1 : ∫ ω, r ω ^ 2 ∂μ = 1 := by simp only [hr2, integral_div, ← hG, div_self hG0.ne']
  set B := ∫ ω, p ω * r ω ∂μ with hB
  have hBeq : B = (∫ ω, exp ((f ω + g ω) / 2) ∂μ) / (√F * √G) := by
    rw [hB, ← integral_div]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only [p, r, add_div, exp_add]
    field_simp
  have hpr := hp.integrable_mul hr
  have hs1 : ∫ ω, (p ω - r ω) ^ 2 ∂μ = 2 - 2 * B := by
    have h := integral_add (hp.integrable_sq.add hr.integrable_sq) (hpr.const_mul (-2))
    have h' := integral_add hp.integrable_sq hr.integrable_sq
    simp only [Pi.add_apply, Pi.mul_apply, integral_const_mul] at h h'
    rw [h', hp1, hr1] at h
    refine (integral_congr_ae (.of_forall fun ω => ?_)).trans (h.trans (by rw [hB]; ring))
    ring
  have hs2 : ∫ ω, (p ω + r ω) ^ 2 ∂μ = 2 + 2 * B := by
    have h := integral_add (hp.integrable_sq.add hr.integrable_sq) (hpr.const_mul 2)
    have h' := integral_add hp.integrable_sq hr.integrable_sq
    simp only [Pi.add_apply, Pi.mul_apply, integral_const_mul] at h h'
    rw [h', hp1, hr1] at h
    refine (integral_congr_ae (.of_forall fun ω => ?_)).trans (h.trans (by rw [hB]; ring))
    ring
  have hdiff : MemLp (fun ω => φ ω * (p ω - r ω)) 2 μ :=
    (hp.sub hr).of_le (hφ.mul (hp.sub hr).aestronglyMeasurable) (hφ1.mono fun ω hω => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hω)
  have hmean : ∫ ω, φ ω ∂μ.tilted f - ∫ ω, φ ω ∂μ.tilted g =
      ∫ ω, φ ω * (p ω - r ω) * (p ω + r ω) ∂μ := by
    have hi {f : Ω → ℝ} (hf : Integrable (fun ω => exp (f ω)) μ) (c : ℝ) :
        Integrable (fun ω => exp (f ω) / c * φ ω) μ :=
      (hf.div_const c).mul_bdd (c := 1) hφ hφ1
    rw [integral_tilted, integral_tilted, ← hF, ← hG]
    simp only [smul_eq_mul]
    rw [← integral_sub (hi hf F) (hi hg G)]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    dsimp only
    rw [← hp2, ← hr2]
    ring
  have hCS := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hdiff (hp.add hr)
  have hle : ∫ ω, (φ ω * (p ω - r ω)) ^ 2 ∂μ ≤ 2 - 2 * B := by
    rw [← hs1]
    refine integral_mono_ae hdiff.integrable_sq (hp.sub hr).integrable_sq (hφ1.mono fun ω hω => ?_)
    simp only [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).2 hω)
  simp only [Pi.add_apply] at hCS
  rw [hs2, ← hmean] at hCS
  have hI : 0 < ∫ ω, exp ((f ω + g ω) / 2) ∂μ := by
    refine integral_exp_pos ((hpr.mul_const (√F * √G)).congr (.of_forall fun ω => ?_))
    simp only [Pi.mul_apply, p, r, add_div, exp_add]
    field_simp
  have hB0 : 0 < B := by rw [hBeq]; positivity
  have hB2 : B ^ 2 ≤ 1 - (∫ ω, φ ω ∂μ.tilted f - ∫ ω, φ ω ∂μ.tilted g) ^ 2 / 4 := by
    linarith [mul_le_mul_of_nonneg_right hle (by linarith : 0 ≤ 2 + 2 * B)]
  have hlog := log_le_sub_one_of_pos (pow_pos hB0 2)
  rw [log_pow, hBeq, log_div hI.ne' (by positivity), log_mul (by positivity) (by positivity),
    log_sqrt hF0.le, log_sqrt hG0.le, ← hBeq] at hlog
  push_cast at hlog
  linarith

end ProbabilityTheory
