/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.InformationTheory.KullbackLeibler.GibbsVariational
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianLogMeanExpGrowth
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianStein
public import TauCeti.Probability.Concentration.Poincare.Gaussian.LogSobolev.Basic

/-!
# The entropy of a tilted Gaussian measure

Let `γ` be the standard Gaussian law on `ℝ` and `ν = γ.tilted F` for a function `F` with a bounded
derivative. The relative entropy of `ν` is `∫ F dν - log ∫ exp F dγ`. This file bounds it from both
sides by the derivative of `F`:
`(∫ F' dν)² / 2 ≤ ∫ F dν - log ∫ exp F dγ ≤ (∫ F'² dν) / 2`.
The upper bound is the logarithmic Sobolev inequality. The lower bound is the Gibbs variational
principle with a linear function, because `∫ y dν = ∫ F' dν`.

## Main results

* `MeasureTheory.integral_tilted_sub_integral_tilted_add_log_le`: the Gibbs variational principle
  for two exponential tilts.
* `ProbabilityTheory.integral_id_tilted_gaussianReal`: the mean of a tilted Gaussian measure.
* `ProbabilityTheory.sq_integral_deriv_tilted_le`,
  `ProbabilityTheory.integral_tilted_sub_log_integral_exp_le`: the two bounds.
-/

@[expose] public section

open MeasureTheory Filter Topology InformationTheory

/-- **The Gibbs variational principle for two tilts:** the measure `μ.tilted F` is a test measure
for the log partition function of `G`. -/
theorem MeasureTheory.integral_tilted_sub_integral_tilted_add_log_le {α : Type*}
    [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ] [NeZero μ] {F G : α → ℝ}
    (hF : Integrable (fun x => Real.exp (F x)) μ) (hG : Integrable (fun x => Real.exp (G x)) μ)
    (hFF : Integrable F (μ.tilted F)) (hGF : Integrable G (μ.tilted F)) :
    ∫ x, G x ∂μ.tilted F - ∫ x, F x ∂μ.tilted F + Real.log (∫ x, Real.exp (F x) ∂μ) ≤
      Real.log (∫ x, Real.exp (G x) ∂μ) := by
  have := isProbabilityMeasure_tilted hF
  have h := integral_sub_integral_llr_le_log_integral_exp (tilted_absolutelyContinuous μ F) hGF
    (integrable_llr_tilted_self hF hFF) hG
  linarith [integral_tilted_sub_integral_llr_tilted hF hFF]

namespace ProbabilityTheory

variable {F : ℝ → ℝ} {D : ℝ}

/-- The exponential of a function with a bounded derivative is integrable. -/
theorem integrable_exp_gaussianReal_of_abs_deriv_le (hF : Differentiable ℝ F)
    (hD : ∀ x, |deriv F x| ≤ D) : Integrable (fun y => Real.exp (F y)) (gaussianReal 0 1) := by
  simpa using integrable_exp_mul_comp_gaussianReal_of_isBigO hF.continuous.measurable
    (hF.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs 1 0 1

/-- A function of linear growth is integrable for a Gaussian measure that is tilted by a function
with a bounded derivative. -/
theorem integrable_tilted_gaussianReal_of_isBigO (hF : Differentiable ℝ F)
    (hD : ∀ x, |deriv F x| ≤ D) {G : ℝ → ℝ} (hG : Measurable G)
    (hO : G =O[⊤] fun x => 1 + |x|) : Integrable G ((gaussianReal 0 1).tilted F) := by
  have hFO := (hF.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
  have hFm := hF.continuous.measurable
  obtain ⟨C, hC, h⟩ := hO.exists_abs_le_one_add_abs
  have hi := integrable_exp_mul_comp_gaussianReal_of_isBigO (U := fun x => F x + (1 + |x|))
    (by fun_prop) (hFO.add (Asymptotics.isBigO_refl _ _)) 1 0 1
  rw [integrable_tilted_iff (integrable_exp_gaussianReal_of_abs_deriv_le hF hD)]
  refine (hi.const_mul C).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun y => ?_)
  rw [smul_eq_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
  simp only [one_mul, zero_add, Real.exp_add (F y)]
  have h1 : 1 + |y| ≤ Real.exp (1 + |y|) := by linarith [Real.add_one_le_exp (1 + |y|)]
  calc Real.exp (F y) * |G y| ≤ Real.exp (F y) * (C * Real.exp (1 + |y|)) :=
        mul_le_mul_of_nonneg_left ((h y).trans (mul_le_mul_of_nonneg_left h1 hC))
          (Real.exp_pos _).le
    _ = C * (Real.exp (F y) * Real.exp (1 + |y|)) := by ring

/-- **The mean of a tilted Gaussian measure** is the mean of the derivative of the exponent. -/
theorem integral_id_tilted_gaussianReal (hF : Differentiable ℝ F) (hD : ∀ x, |deriv F x| ≤ D) :
    ∫ y, y ∂(gaussianReal 0 1).tilted F = ∫ y, deriv F y ∂(gaussianReal 0 1).tilted F := by
  have h1 := integrable_tilted_gaussianReal_of_isBigO hF hD measurable_id
    LipschitzWith.id.isBigO_one_add_abs
  have h2 := integrable_tilted_gaussianReal_of_isBigO hF hD (measurable_deriv F)
    (isBigO_one_add_abs_of_forall_abs_le hD)
  rw [integrable_tilted_iff (integrable_exp_gaussianReal_of_abs_deriv_le hF hD)] at h1 h2
  have h := integral_id_smul_gaussianReal_eq 1 (F := fun y => Real.exp (F y))
    (F' := fun y => Real.exp (F y) * deriv F y) (fun y => (hF y).hasDerivAt.exp)
    (by simpa only [smul_eq_mul, id, mul_comm] using h1) (by simpa only [smul_eq_mul] using h2)
  simp only [integral_tilted, smul_eq_mul, NNReal.coe_one, one_mul, div_mul_eq_mul_div,
    integral_div] at h ⊢
  rw [← h]
  simp only [mul_comm]

/-- **The lower bound of the entropy:** the entropy of `γ.tilted F` is at least half of the square
of the mean of `F'`. -/
theorem sq_integral_deriv_tilted_le (hF : Differentiable ℝ F) (hD : ∀ x, |deriv F x| ≤ D) :
    (∫ y, deriv F y ∂(gaussianReal 0 1).tilted F) ^ 2 / 2 ≤
      ∫ y, F y ∂(gaussianReal 0 1).tilted F -
        Real.log (∫ y, Real.exp (F y) ∂gaussianReal 0 1) := by
  set b := ∫ y, deriv F y ∂(gaussianReal 0 1).tilted F with hb
  have h := integral_tilted_sub_integral_tilted_add_log_le (G := fun y => b * y)
    (integrable_exp_gaussianReal_of_abs_deriv_le hF hD) (integrable_exp_mul_gaussianReal b)
    (integrable_tilted_gaussianReal_of_isBigO hF hD hF.continuous.measurable
      (hF.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs)
    ((integrable_tilted_gaussianReal_of_isBigO hF hD measurable_id
      LipschitzWith.id.isBigO_one_add_abs).const_mul b)
  have h2 : Real.log (∫ y, Real.exp (b * y) ∂gaussianReal 0 1) = b ^ 2 / 2 := by
    have := mgf_gaussianReal (μ := 0) (v := 1) (X := id) (p := gaussianReal 0 1) (by simp) b
    simp only [mgf, id] at this
    rw [this, Real.log_exp]
    simp
  rw [integral_const_mul, integral_id_tilted_gaussianReal hF hD, ← hb, h2] at h
  linarith [sq b]

/-- The truncation `t ↦ t / (1 + ε t²)` of the exponent in the proof of the logarithmic Sobolev
bound, and its derivative. -/
private theorem hasDerivAt_div_one_add_mul_sq {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) :
    HasDerivAt (fun t => t / (1 + ε * t ^ 2)) ((1 - ε * t ^ 2) / (1 + ε * t ^ 2) ^ 2) t := by
  have h0 : 1 + ε * t ^ 2 ≠ 0 := by positivity
  refine ((hasDerivAt_id t).fun_div (((hasDerivAt_pow 2 t).const_mul ε).const_add 1)
    h0).congr_deriv ?_
  simp only [id]
  congr 1
  push_cast
  ring

private theorem abs_div_one_add_mul_sq_le {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) :
    |t / (1 + ε * t ^ 2)| ≤ |t| ∧ |(1 - ε * t ^ 2) / (1 + ε * t ^ 2) ^ 2| ≤ 1 := by
  have h0 : 0 ≤ ε * t ^ 2 := by positivity
  have h1 : 0 < 1 + ε * t ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · rw [abs_div, abs_of_pos h1]
    exact div_le_self (abs_nonneg _) (by linarith)
  · rw [abs_div, abs_of_pos (pow_pos h1 2), div_le_one (pow_pos h1 2), abs_le]
    constructor <;> nlinarith

/-- The logarithmic Sobolev inequality for the exponential of the truncated exponent. -/
private theorem entropy_exp_truncation_le (hF : ContDiff ℝ 1 F) (hD : ∀ x, |deriv F x| ≤ D)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (gaussianReal 0 1).entropy (fun y => Real.exp (F y / (1 + ε * F y ^ 2))) ≤
      (∫ y, Real.exp (F y / (1 + ε * F y ^ 2)) *
        ((1 - ε * F y ^ 2) / (1 + ε * F y ^ 2) ^ 2 * deriv F y) ^ 2 ∂gaussianReal 0 1) / 2 := by
  have hd := hF.differentiable one_ne_zero
  have hpos (y : ℝ) : 0 < 1 + ε * F y ^ 2 := by positivity
  have hb (y : ℝ) : F y / (1 + ε * F y ^ 2) ≤ 1 / ε := by
    rw [div_le_div_iff₀ (hpos y) hε]
    nlinarith [sq_nonneg (ε * F y - 1), mul_nonneg hε.le (sub_nonneg.2 hε1), sq_nonneg (F y)]
  have hderiv (y : ℝ) : HasDerivAt (fun y => Real.exp (F y / (1 + ε * F y ^ 2) / 2))
      (Real.exp (F y / (1 + ε * F y ^ 2) / 2) *
        ((1 - ε * F y ^ 2) / (1 + ε * F y ^ 2) ^ 2 * deriv F y / 2)) y :=
    (((hasDerivAt_div_one_add_mul_sq hε.le (F y)).comp y (hd y).hasDerivAt).div_const 2).exp
  have hE (y : ℝ) : Real.exp (F y / (1 + ε * F y ^ 2) / 2) ≤ Real.exp (1 / ε) := by
    have := one_div_pos.2 hε
    exact Real.exp_le_exp.2 (by linarith [hb y])
  have h := TauCeti.Probability.entropy_sq_le_two_mul_integral_deriv_sq_gaussianReal
    (f := fun y => Real.exp (F y / (1 + ε * F y ^ 2) / 2))
    (((hF.div (contDiff_const.add (contDiff_const.mul (hF.pow 2))) fun y =>
      (hpos y).ne').div_const 2).exp)
    ⟨Real.exp (1 / ε), fun y => by rw [Real.abs_exp]; exact hE y⟩
    ⟨Real.exp (1 / ε) * D, fun y => by
      have h1 := mul_le_mul (abs_div_one_add_mul_sq_le hε.le (F y)).2 (hD y) (abs_nonneg _)
        zero_le_one
      rw [(hderiv y).deriv, abs_mul, Real.abs_exp, abs_div, abs_mul, abs_two]
      refine mul_le_mul (hE y) ?_ (by positivity) (Real.exp_pos _).le
      linarith [abs_nonneg (deriv F y), hD y]⟩
  have e (t : ℝ) : Real.exp (t / 2) ^ 2 = Real.exp t := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  simp only [fun y => (hderiv y).deriv, mul_pow, div_pow, e] at h ⊢
  refine h.trans_eq ?_
  rw [← integral_const_mul, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  ring

/-- **The logarithmic Sobolev inequality for the exponential** of a `C¹` function with a bounded
derivative. -/
theorem entropy_exp_gaussianReal_le (hF : ContDiff ℝ 1 F) (hD : ∀ x, |deriv F x| ≤ D) :
    (gaussianReal 0 1).entropy (fun y => Real.exp (F y)) ≤
      (∫ y, Real.exp (F y) * deriv F y ^ 2 ∂gaussianReal 0 1) / 2 := by
  have hd := hF.differentiable one_ne_zero
  have hm := hd.continuous.measurable
  have hO := (hd.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
  have hi (t : ℝ) : Integrable (fun y => Real.exp (t * |F y|)) (gaussianReal 0 1) := by
    simpa using integrable_exp_mul_comp_gaussianReal_of_isBigO
      (by fun_prop : Measurable fun y => |F y|) hO.norm_left t 0 1
  have hε : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hε0 (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hden (y : ℝ) : Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1) * F y ^ 2) atTop (𝓝 1) := by
    simpa using (hε.mul_const (F y ^ 2)).const_add 1
  have hlim (y : ℝ) : Tendsto (fun n : ℕ => Real.exp (F y / (1 + 1 / ((n : ℝ) + 1) * F y ^ 2)))
      atTop (𝓝 (Real.exp (F y))) := by
    have h := (tendsto_const_nhds (x := F y)).div (hden y) one_ne_zero
    rw [div_one] at h
    exact (Real.continuous_exp.tendsto _).comp h
  have hlim' (y : ℝ) : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 1) * F y ^ 2) /
      (1 + 1 / ((n : ℝ) + 1) * F y ^ 2) ^ 2) atTop (𝓝 1) := by
    exact (((hε.mul_const (F y ^ 2)).const_sub 1).div ((hden y).pow 2) (by norm_num)).trans_eq
      (by simp)
  have hle (n : ℕ) (y : ℝ) : Real.exp (F y / (1 + 1 / ((n : ℝ) + 1) * F y ^ 2)) ≤
      Real.exp |F y| :=
    Real.exp_le_exp.2 ((le_abs_self _).trans (abs_div_one_add_mul_sq_le (hε0 n).le _).1)
  refine le_of_tendsto_of_tendsto' (Measure.tendsto_entropy_of_dominated
    (fun y => Real.exp |F y|)
    (.of_forall fun n => (by fun_prop : Measurable _).aestronglyMeasurable)
    (.of_forall fun n => ae_of_all _ fun y => (Real.exp_pos _).le)
    (.of_forall fun n => ae_of_all _ (hle n)) (by simpa using hi 1) ?_ (ae_of_all _ hlim))
    (Tendsto.div_const (tendsto_integral_of_dominated_convergence
      (fun y => Real.exp |F y| * D ^ 2) (fun n => ?_) ((by simpa using hi 1 : Integrable
        (fun y => Real.exp |F y|) (gaussianReal 0 1)).mul_const _)
      (fun n => ae_of_all _ fun y => ?_)
      (ae_of_all _ fun y => ?_)) 2)
    fun n => entropy_exp_truncation_le hF hD (hε0 n)
      ((div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)]))
  · simp only [Real.log_exp]
    refine (hi 2).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp, abs_abs, two_mul,
      Real.exp_add]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp |F y|]) (Real.exp_pos _).le
  · have := measurable_deriv F
    exact (by fun_prop : Measurable _).aestronglyMeasurable
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp, abs_pow, abs_mul]
    refine mul_le_mul (hle n y) (pow_le_pow_left₀ (by positivity) ?_ 2) (by positivity)
      (Real.exp_pos _).le
    simpa using mul_le_mul (abs_div_one_add_mul_sq_le (hε0 n).le (F y)).2 (hD y) (abs_nonneg _)
      zero_le_one
  · simpa using (hlim y).mul (((hlim' y).mul_const (deriv F y)).pow 2)

/-- **The upper bound of the entropy:** the entropy of `γ.tilted F` is at most half of the mean of
`F'²`. This is the logarithmic Sobolev inequality. -/
theorem integral_tilted_sub_log_integral_exp_le (hF : ContDiff ℝ 1 F)
    (hD : ∀ x, |deriv F x| ≤ D) :
    ∫ y, F y ∂(gaussianReal 0 1).tilted F -
        Real.log (∫ y, Real.exp (F y) ∂gaussianReal 0 1) ≤
      (∫ y, deriv F y ^ 2 ∂(gaussianReal 0 1).tilted F) / 2 := by
  have h0 := integral_exp_pos (integrable_exp_gaussianReal_of_abs_deriv_le
    (hF.differentiable one_ne_zero) hD)
  have h := entropy_exp_gaussianReal_le hF hD
  simp only [Measure.entropy_def, Real.log_exp] at h
  simp only [integral_tilted, smul_eq_mul, div_mul_eq_mul_div, integral_div]
  rw [div_sub' h0.ne', div_div, div_le_div_iff₀ h0 (by positivity)]
  nlinarith

end ProbabilityTheory
