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

/-- **The means under two densities with square roots `p`, `r`.** The difference of the means of a
function bounded by `1` is controlled by the affinity `∫ p r`. -/
private theorem sq_integral_mul_sq_sub_sq_le {p r : Ω → ℝ} (hp : MemLp p 2 μ) (hr : MemLp r 2 μ)
    (hp1 : ∫ ω, p ω ^ 2 ∂μ = 1) (hr1 : ∫ ω, r ω ^ 2 ∂μ = 1) (hφ : AEStronglyMeasurable φ μ)
    (hφ1 : ∀ᵐ ω ∂μ, |φ ω| ≤ 1) :
    (∫ ω, φ ω * (p ω ^ 2 - r ω ^ 2) ∂μ) ^ 2 ≤ 4 * (1 - (∫ ω, p ω * r ω ∂μ) ^ 2) := by
  set B := ∫ ω, p ω * r ω ∂μ with hB
  have hpr : Integrable (fun ω => p ω * r ω) μ := hp.integrable_mul hr
  have hs (c : ℝ) : ∫ ω, (p ω + c * r ω) ^ 2 ∂μ = 1 + 2 * c * B + c ^ 2 := by
    have h (ω : Ω) : (p ω + c * r ω) ^ 2 = p ω ^ 2 + 2 * c * (p ω * r ω) + c ^ 2 * r ω ^ 2 := by
      ring
    have hi : Integrable (fun ω => p ω ^ 2 + 2 * c * (p ω * r ω)) μ :=
      hp.integrable_sq.add (hpr.const_mul _)
    simp only [h]
    rw [integral_add hi (hr.integrable_sq.const_mul _),
      integral_add hp.integrable_sq (hpr.const_mul _)]
    simp only [integral_const_mul, hp1, hr1, mul_one, hB]
  have hs1 : ∫ ω, (p ω - r ω) ^ 2 ∂μ = 2 - 2 * B := by
    have h := hs (-1)
    simp only [neg_one_mul, ← sub_eq_add_neg] at h
    rw [h]
    ring
  have hs2 : ∫ ω, (p ω + r ω) ^ 2 ∂μ = 2 + 2 * B := by
    have h := hs 1
    simp only [one_mul] at h
    rw [h]
    ring
  have hdiff : MemLp (fun ω => φ ω * (p ω - r ω)) 2 μ :=
    (hp.sub hr).of_le (hφ.mul (hp.sub hr).aestronglyMeasurable) (hφ1.mono fun ω hω => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hω)
  have hle : ∫ ω, (φ ω * (p ω - r ω)) ^ 2 ∂μ ≤ 2 - 2 * B := by
    rw [← hs1]
    refine integral_mono_ae hdiff.integrable_sq (hp.sub hr).integrable_sq (hφ1.mono fun ω hω => ?_)
    simp only [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).2 hω)
  calc (∫ ω, φ ω * (p ω ^ 2 - r ω ^ 2) ∂μ) ^ 2
      = (∫ ω, φ ω * (p ω - r ω) * (p ω + r ω) ∂μ) ^ 2 :=
        congrArg (· ^ 2) (integral_congr_ae (.of_forall fun ω => by ring))
    _ ≤ (∫ ω, (φ ω * (p ω - r ω)) ^ 2 ∂μ) * ∫ ω, (p ω + r ω) ^ 2 ∂μ :=
        TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hdiff (hp.add hr)
    _ ≤ (2 - 2 * B) * (2 + 2 * B) := by
        rw [hs2]
        exact mul_le_mul_of_nonneg_right hle (hs2 ▸ integral_nonneg fun ω => sq_nonneg _)
    _ = 4 * (1 - B ^ 2) := by ring

/-- The square root of the Gibbs density of `f` is square integrable, with integral `1` of the
square. -/
private theorem memLp_two_exp_half_div_sqrt [NeZero μ] (hf : Integrable (fun ω => exp (f ω)) μ) :
    MemLp (fun ω => exp (f ω / 2) / √(∫ ω, exp (f ω) ∂μ)) 2 μ ∧
      (∀ ω, (exp (f ω / 2) / √(∫ ω, exp (f ω) ∂μ)) ^ 2 = exp (f ω) / ∫ ω, exp (f ω) ∂μ) ∧
      ∫ ω, (exp (f ω / 2) / √(∫ ω, exp (f ω) ∂μ)) ^ 2 ∂μ = 1 := by
  have hF0 : 0 < ∫ ω, exp (f ω) ∂μ := integral_exp_pos hf
  have hsq (t : ℝ) : exp (t / 2) ^ 2 = exp t := by rw [← exp_natCast_mul]; ring_nf
  have h2 (ω : Ω) : (exp (f ω / 2) / √(∫ ω, exp (f ω) ∂μ)) ^ 2 =
      exp (f ω) / ∫ ω, exp (f ω) ∂μ := by rw [div_pow, hsq, sq_sqrt hF0.le]
  have hm : AEStronglyMeasurable (fun ω => exp (f ω / 2)) μ :=
    (((aemeasurable_of_aemeasurable_exp hf.aemeasurable).div_const 2).exp).aestronglyMeasurable
  refine ⟨((memLp_two_iff_integrable_sq hm).2 (by simpa only [hsq] using hf)).mul_const _, h2, ?_⟩
  simp only [h2, integral_div, div_self hF0.ne']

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
  obtain ⟨hp, hp2, hp1⟩ := memLp_two_exp_half_div_sqrt hf
  obtain ⟨hr, hr2, hr1⟩ := memLp_two_exp_half_div_sqrt hg
  set F := ∫ ω, exp (f ω) ∂μ with hF
  set G := ∫ ω, exp (g ω) ∂μ with hG
  have hF0 : 0 < F := integral_exp_pos hf
  have hG0 : 0 < G := integral_exp_pos hg
  have hFG : 0 < √F * √G := by positivity
  -- the integral on the left is the affinity of the two densities, up to their normalizations
  set B := ∫ ω, exp (f ω / 2) / √F * (exp (g ω / 2) / √G) ∂μ with hB
  have hprod (ω : Ω) : exp ((f ω + g ω) / 2) =
      exp (f ω / 2) / √F * (exp (g ω / 2) / √G) * (√F * √G) := by
    rw [add_div, exp_add]
    field_simp
  have hBeq : ∫ ω, exp ((f ω + g ω) / 2) ∂μ = B * (√F * √G) := by
    simp only [hprod, integral_mul_const, hB]
  have hI : 0 < ∫ ω, exp ((f ω + g ω) / 2) ∂μ := integral_exp_pos
    (((hp.integrable_mul hr).mul_const _).congr (.of_forall fun ω => (hprod ω).symm))
  have hB0 : 0 < B := pos_of_mul_pos_left (hBeq ▸ hI) hFG.le
  have hmean : ∫ ω, φ ω ∂μ.tilted f - ∫ ω, φ ω ∂μ.tilted g =
      ∫ ω, φ ω * ((exp (f ω / 2) / √F) ^ 2 - (exp (g ω / 2) / √G) ^ 2) ∂μ := by
    have hi {f : Ω → ℝ} (hf : Integrable (fun ω => exp (f ω)) μ) (c : ℝ) :
        Integrable (fun ω => exp (f ω) / c * φ ω) μ :=
      (hf.div_const c).mul_bdd (c := 1) hφ hφ1
    simp only [integral_tilted, ← hF, ← hG, smul_eq_mul, hp2, hr2]
    rw [← integral_sub (hi hf F) (hi hg G)]
    exact integral_congr_ae (.of_forall fun ω => by ring)
  have hB2 := sq_integral_mul_sq_sub_sq_le hp hr hp1 hr1 hφ hφ1
  rw [← hmean] at hB2
  have hlog := log_le_sub_one_of_pos (pow_pos hB0 2)
  rw [log_pow, Nat.cast_ofNat] at hlog
  have hl : log (√F * √G) = (log F + log G) / 2 := by
    rw [log_mul (by positivity) (by positivity), log_sqrt hF0.le, log_sqrt hG0.le, add_div]
  rw [hBeq, log_mul hB0.ne' hFG.ne', hl]
  linarith

end ProbabilityTheory
