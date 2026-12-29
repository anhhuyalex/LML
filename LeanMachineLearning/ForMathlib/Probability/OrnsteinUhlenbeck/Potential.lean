/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.OrnsteinUhlenbeck.Smoothing
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.DominatedFDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Integrable
public import TauCeti.Probability.OrnsteinUhlenbeck.Basic
public import TauCeti.Probability.OrnsteinUhlenbeck.Generator

/-!
# The potential of the Ornstein–Uhlenbeck semigroup

For a Lipschitz function `f`, the semigroup `P_t f` converges exponentially fast to the mean of `f`
under the standard Gaussian law `γ`, so the potential `𝒢 f = ∫_{t > 0} (P_t f - ∫ f dγ) dt` is
defined. It solves the Poisson equation `L (𝒢 f) = ∫ f dγ - f`, and it is of class `C²`: its
gradient is at most the Lipschitz constant `K` of `f`, and its Hessian is at most `K √(2/π)` in
operator norm, in any dimension. No smoothness of `f` is needed.

## Main definitions

* `ProbabilityTheory.ouPotential`: the potential.

## Main results

* `ProbabilityTheory.abs_setIntegral_Ioi_ouSemigroup_sub_le`: the defining integral converges
  uniformly on compact sets.
* `ProbabilityTheory.norm_fderiv_ouPotential_le`, `ProbabilityTheory.contDiff_ouPotential` and
  `ProbabilityTheory.norm_fderiv_fderiv_ouPotential_le`: regularity of the potential.
* `ProbabilityTheory.ouGenerator_ouPotential`: the Poisson equation.

## References

* R. van Handel, *Probability in High Dimension*, Definition 9.10 and Lemma 9.11.
-/

public section

open MeasureTheory ProbabilityTheory Real Filter Set TauCeti.Probability
open scoped Topology RealInnerProductSpace NNReal ContDiff

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι]

/-- The **potential** `𝒢 f(x) = ∫_{t > 0} (P_t f(x) - ∫ f dγ) dt` of the Ornstein–Uhlenbeck
semigroup, where `γ` is the standard Gaussian law. -/
noncomputable def ouPotential (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∫ t in Ioi 0, (ouSemigroup t f x - ∫ y, f y ∂stdGaussian (EuclideanSpace ℝ ι))

theorem ouPotential_def (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    ouPotential f x =
      ∫ t in Ioi 0, (ouSemigroup t f x - ∫ y, f y ∂stdGaussian (EuclideanSpace ℝ ι)) := by
  rw [ouPotential]

variable {f : EuclideanSpace ℝ ι → ℝ} {K : ℝ≥0}

/-- **Convergence of the semigroup to equilibrium on Lipschitz functions.** For a `K`-Lipschitz `f`
and `t ≥ 0`, `|P_t f(x) - ∫ f dγ| ≤ K e^(-t) (‖x‖ + 𝔼 ‖Z‖)`. -/
theorem abs_ouSemigroup_sub_integral_le (hf : LipschitzWith K f) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ ι) :
    |ouSemigroup t f x - ∫ y, f y ∂stdGaussian (EuclideanSpace ℝ ι)| ≤
      K * (‖x‖ + ∫ y, ‖y‖ ∂stdGaussian (EuclideanSpace ℝ ι)) * exp (-t) := by
  set γ := stdGaussian (EuclideanSpace ℝ ι)
  set σ := √(1 - exp (-2 * t))
  have hnorm : Integrable (fun z ↦ ‖z‖) γ :=
    IsGaussian.integrable_of_lipschitzWith lipschitzWith_one_norm
  have he : exp (-2 * t) = exp (-t) ^ 2 := by rw [← exp_natCast_mul]; ring_nf
  have hσ1 : σ ≤ 1 := sqrt_le_one.2 (sub_le_self _ (exp_nonneg _))
  have hσ : 1 - σ ≤ exp (-t) := by
    have h1 : exp (-t) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 ht)
    have : 1 - exp (-t) ≤ σ := le_sqrt_of_sq_le (by rw [he]; nlinarith [exp_nonneg (-t)])
    linarith
  have hf1 : Integrable (fun z ↦ f (exp (-t) • x + σ • z)) γ :=
    IsGaussian.integrable_of_lipschitzWith (hf.comp
      ((LipschitzWith.const (exp (-t) • x)).add (lipschitzWith_smul σ)))
  rw [ouSemigroup_def, integral_ouKernel_eq_integral_stdGaussian,
    ← integral_sub hf1 (IsGaussian.integrable_of_lipschitzWith hf), ← Real.norm_eq_abs]
  calc _ ≤ ∫ z, K * (exp (-t) * (‖x‖ + ‖z‖)) ∂γ := by
        refine norm_integral_le_of_norm_le
          ((((integrable_const _).add hnorm).const_mul _).const_mul _) (.of_forall fun z ↦ ?_)
        refine (hf.norm_sub_le _ _).trans ?_
        gcongr
        have hz : exp (-t) • x + σ • z - z = exp (-t) • x - (1 - σ) • z := by module
        rw [hz, mul_add]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, norm_smul, norm_of_nonneg (exp_nonneg _),
          norm_of_nonneg (sub_nonneg.2 hσ1)]
        gcongr
    _ = _ := by
        rw [integral_const_mul, integral_const_mul, integral_add (integrable_const _) hnorm]
        simp
        ring

/-- The semigroup is continuous in time on Lipschitz functions. -/
private theorem continuous_ouSemigroup_sub (hf : LipschitzWith K f) (x : EuclideanSpace ℝ ι) :
    Continuous fun t ↦ ouSemigroup t f x - ∫ y, f y ∂stdGaussian (EuclideanSpace ℝ ι) :=
  (continuous_ouSemigroup_apply hf.continuous (hf.norm_le_max_mul_one_add_norm_pow one_ne_zero)
    x).sub continuous_const

/-- The integral defining the potential converges absolutely. -/
theorem integrableOn_ouSemigroup_sub_integral (hf : LipschitzWith K f) (x : EuclideanSpace ℝ ι) :
    IntegrableOn (fun t ↦ ouSemigroup t f x - ∫ y, f y ∂stdGaussian (EuclideanSpace ℝ ι))
      (Ioi 0) := by
  refine ((integrableOn_exp_neg_Ioi 0).const_mul
    (K * (‖x‖ + ∫ y, ‖y‖ ∂stdGaussian (EuclideanSpace ℝ ι)))).mono'
    (continuous_ouSemigroup_sub hf x).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact abs_ouSemigroup_sub_integral_le hf (mem_Ioi.1 ht).le x

/-- **The integral defining the potential converges uniformly on compacts:** the tail beyond
`T ≥ 0` is at most `K (‖x‖ + 𝔼 ‖Z‖) e^(-T)`. -/
theorem abs_setIntegral_Ioi_ouSemigroup_sub_le (hf : LipschitzWith K f) {T : ℝ} (hT : 0 ≤ T)
    (x : EuclideanSpace ℝ ι) :
    |∫ t in Ioi T, (ouSemigroup t f x - ∫ y, f y ∂stdGaussian (EuclideanSpace ℝ ι))| ≤
      K * (‖x‖ + ∫ y, ‖y‖ ∂stdGaussian (EuclideanSpace ℝ ι)) * exp (-T) := by
  rw [← integral_exp_neg_Ioi T, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrableOn_exp_neg_Ioi T).const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact abs_ouSemigroup_sub_integral_le hf (hT.trans (mem_Ioi.1 ht).le) x

/-- The weight `e^(-2t) / √(1 - e^(-2t))` of the Hessian bound is the derivative of
`√(1 - e^(-2t))`, so it has integral `1` over `t > 0`. -/
theorem integrableOn_and_integral_exp_div_sqrt :
    IntegrableOn (fun t : ℝ ↦ exp (-2 * t) / √(1 - exp (-2 * t))) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), exp (-2 * t) / √(1 - exp (-2 * t)) = 1 := by
  have hd (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      HasDerivAt (fun t : ℝ ↦ √(1 - exp (-2 * t))) (exp (-2 * t) / √(1 - exp (-2 * t))) t := by
    have h0 : 1 - exp (-2 * t) ≠ 0 := (sub_pos.2 (exp_lt_one_iff.2 (by simpa using ht))).ne'
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - exp (-2 * t)) (2 * exp (-2 * t)) t := by
      refine (((hasDerivAt_id t).const_mul (-2)).exp.const_sub 1).congr_deriv ?_
      simp [mul_comm]
    exact (h1.sqrt h0).congr_deriv (mul_div_mul_left _ _ two_ne_zero)
  have hc : ContinuousWithinAt (fun t : ℝ ↦ √(1 - exp (-2 * t))) (Ici 0) 0 := by fun_prop
  have hlim : Tendsto (fun t : ℝ ↦ √(1 - exp (-2 * t))) atTop (𝓝 1) := by
    have h : Tendsto (fun t : ℝ ↦ exp (-2 * t)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    simpa using (h.const_sub 1).sqrt
  have hpos (t : ℝ) (_ : t ∈ Ioi (0 : ℝ)) : 0 ≤ exp (-2 * t) / √(1 - exp (-2 * t)) := by positivity
  exact ⟨integrableOn_Ioi_deriv_of_nonneg hc hd hpos hlim,
    by simpa using integral_Ioi_of_hasDerivAt_of_nonneg hc hd hpos hlim⟩

/-- The family `P_t f - ∫ f dγ`, `t > 0`, satisfies the hypotheses of differentiation under the
integral, with bound `K e^(-t)`. -/
private theorem ae_differentiable_and_norm_fderiv_ouSemigroup_sub_le (hf : LipschitzWith K f)
    (c : ℝ) :
    (∀ᵐ t ∂volume.restrict (Ioi 0), Differentiable ℝ fun x ↦ ouSemigroup t f x - c) ∧
      ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ x,
        ‖fderiv ℝ (fun x ↦ ouSemigroup t f x - c) x‖ ≤ K * exp (-t) := by
  refine ⟨?_, .of_forall fun t x ↦ ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (differentiable_ouSemigroup_of_growth hf.continuous.stronglyMeasurable
      (hf.norm_le_max_mul_one_add_norm_pow one_ne_zero) ht).sub_const c
  · rw [fderiv_sub_const]
    exact norm_fderiv_ouSemigroup_le hf t x

/-- The potential of a Lipschitz function is differentiable, with derivative
`∫_{t > 0} D(P_t f) dt`. -/
theorem hasFDerivAt_ouPotential (hf : LipschitzWith K f) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (ouPotential f) (∫ t in Ioi 0, fderiv ℝ (ouSemigroup t f) x) x := by
  have h := ae_differentiable_and_norm_fderiv_ouSemigroup_sub_le hf
    (∫ y, f y ∂stdGaussian (EuclideanSpace ℝ ι))
  simpa only [fderiv_sub_const, ← ouPotential_def] using hasFDerivAt_integral_of_norm_fderiv_le ℝ
    (integrableOn_ouSemigroup_sub_integral hf) h.1 ((integrableOn_exp_neg_Ioi 0).const_mul _) h.2 x

/-- **The potential does not increase the Lipschitz constant.** -/
theorem norm_fderiv_ouPotential_le (hf : LipschitzWith K f) (x : EuclideanSpace ℝ ι) :
    ‖fderiv ℝ (ouPotential f) x‖ ≤ K := by
  have h := ae_differentiable_and_norm_fderiv_ouSemigroup_sub_le hf
    (∫ y, f y ∂stdGaussian (EuclideanSpace ℝ ι))
  simpa only [← ouPotential_def, integral_const_mul, integral_exp_neg_Ioi_zero, mul_one] using
    norm_fderiv_integral_le_integral ℝ (integrableOn_ouSemigroup_sub_integral hf) h.1
      ((integrableOn_exp_neg_Ioi 0).const_mul (K : ℝ)) h.2 x

/-- The derivatives of `P_t f` are integrable in `t > 0`. -/
theorem integrableOn_fderiv_ouSemigroup (hf : LipschitzWith K f)
    (x : EuclideanSpace ℝ ι) : IntegrableOn (fun t ↦ fderiv ℝ (ouSemigroup t f) x) (Ioi 0) := by
  have h := ae_differentiable_and_norm_fderiv_ouSemigroup_sub_le hf
    (∫ y, f y ∂stdGaussian (EuclideanSpace ℝ ι))
  simpa only [fderiv_sub_const, IntegrableOn] using integrable_fderiv_of_norm_fderiv_le ℝ
    (integrableOn_ouSemigroup_sub_integral hf) h.1 ((integrableOn_exp_neg_Ioi 0).const_mul _) h.2 x

/-- The family `D(P_t f)`, `t > 0`, satisfies the hypotheses of differentiation under the integral,
with bound `K √(2/π) e^(-2t) / √(1 - e^(-2t))`. -/
private theorem ae_contDiff_and_norm_fderiv_fderiv_ouSemigroup_le (hf : LipschitzWith K f) :
    (∀ᵐ t ∂volume.restrict (Ioi 0), ContDiff ℝ 1 (fderiv ℝ (ouSemigroup t f))) ∧
      ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ x, ‖fderiv ℝ (fderiv ℝ (ouSemigroup t f)) x‖ ≤
        K * √(2 / π) * (exp (-2 * t) / √(1 - exp (-2 * t))) := by
  constructor <;> filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  · exact (contDiff_ouSemigroup hf.continuous.stronglyMeasurable
      (hf.norm_le_max_mul_one_add_norm_pow one_ne_zero) ht).fderiv_right (by simp)
  · exact norm_fderiv_fderiv_ouSemigroup_le hf ht

/-- The potential of a Lipschitz function is of class `C²`. -/
theorem contDiff_ouPotential (hf : LipschitzWith K f) : ContDiff ℝ 2 (ouPotential f) := by
  have h := ae_contDiff_and_norm_fderiv_fderiv_ouSemigroup_le hf
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_fderiv]
  refine ⟨fun x ↦ (hasFDerivAt_ouPotential hf x).differentiableAt, by simp, ?_⟩
  rw [funext fun x ↦ (hasFDerivAt_ouPotential hf x).fderiv]
  exact contDiff_one_integral_of_norm_fderiv_le ℝ (integrableOn_fderiv_ouSemigroup hf) h.1
    (integrableOn_and_integral_exp_div_sqrt.1.const_mul _) h.2

/-- **The potential gains one derivative:** the Hessian of the potential of a `K`-Lipschitz
function has operator norm at most `K √(2/π)`, in any dimension. -/
theorem norm_fderiv_fderiv_ouPotential_le (hf : LipschitzWith K f) (x : EuclideanSpace ℝ ι) :
    ‖fderiv ℝ (fderiv ℝ (ouPotential f)) x‖ ≤ K * √(2 / π) := by
  have h := ae_contDiff_and_norm_fderiv_fderiv_ouSemigroup_le hf
  rw [funext fun x ↦ (hasFDerivAt_ouPotential hf x).fderiv]
  refine (norm_fderiv_integral_le_integral ℝ (integrableOn_fderiv_ouSemigroup hf)
    (h.1.mono fun _ h ↦ h.differentiable (by simp))
    (integrableOn_and_integral_exp_div_sqrt.1.const_mul _) h.2 x).trans_eq ?_
  rw [integral_const_mul, integrableOn_and_integral_exp_div_sqrt.2, mul_one]

/-- The generator passes under the integral of the potential. -/
private theorem integrableOn_and_ouGenerator_ouPotential (hf : LipschitzWith K f)
    (x : EuclideanSpace ℝ ι) :
    IntegrableOn (fun t ↦ ouGenerator (ouSemigroup t f) x) (Ioi 0) ∧
      ouGenerator (ouPotential f) x = ∫ t in Ioi 0, ouGenerator (ouSemigroup t f) x := by
  classical
  have h := ae_contDiff_and_norm_fderiv_fderiv_ouSemigroup_le hf
  have h1 := integrableOn_fderiv_ouSemigroup hf x
  have h2 (v : EuclideanSpace ℝ ι) := integrable_fderiv_apply_and_fderiv_integral_apply ℝ
    (integrableOn_fderiv_ouSemigroup hf) (h.1.mono fun _ h ↦ h.differentiable (by simp))
    (integrableOn_and_integral_exp_div_sqrt.1.const_mul _) h.2 x v
  have hD (v : EuclideanSpace ℝ ι) : fderiv ℝ (fderiv ℝ (ouPotential f)) x v v =
      ∫ t in Ioi 0, fderiv ℝ (fderiv ℝ (ouSemigroup t f)) x v v := by
    rw [funext fun x ↦ (hasFDerivAt_ouPotential hf x).fderiv, (h2 v).2,
      ContinuousLinearMap.integral_apply (h2 v).1]
  have hi (v : EuclideanSpace ℝ ι) (c : ℝ) : IntegrableOn (fun t ↦
      fderiv ℝ (fderiv ℝ (ouSemigroup t f)) x v v - c * fderiv ℝ (ouSemigroup t f) x v) (Ioi 0) :=
    ((h2 v).1.apply_continuousLinearMap v).sub ((h1.apply_continuousLinearMap v).const_mul c)
  simp only [ouGenerator_eq_sum, hD, (hasFDerivAt_ouPotential hf x).fderiv,
    ContinuousLinearMap.integral_apply h1]
  refine ⟨integrable_finsetSum _ fun i _ ↦ hi _ (x i), ?_⟩
  rw [integral_finsetSum _ fun i _ ↦ hi _ (x i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← integral_const_mul]
  exact (integral_sub ((h2 _).1.apply_continuousLinearMap _)
    ((h1.apply_continuousLinearMap _).const_mul _)).symm

/-- **The Poisson equation.** For a Lipschitz function `f`, the potential solves
`L (𝒢 f) = ∫ f dγ - f`, where `L g = Δ g - ⟪x, ∇ g⟫`. -/
theorem ouGenerator_ouPotential (hf : LipschitzWith K f) (x : EuclideanSpace ℝ ι) :
    ouGenerator (ouPotential f) x = ∫ y, f y ∂stdGaussian (EuclideanSpace ℝ ι) - f x := by
  obtain ⟨hint, heq⟩ := integrableOn_and_ouGenerator_ouPotential hf x
  rw [heq]
  have hlim : Tendsto (fun t ↦ ouSemigroup t f x) atTop
      (𝓝 (∫ y, f y ∂stdGaussian (EuclideanSpace ℝ ι))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop 0).mono fun t ht ↦ abs_ouSemigroup_sub_integral_le hf ht x) ?_
    simpa using (tendsto_exp_neg_atTop_nhds_zero.const_mul _)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (continuous_ouSemigroup_apply hf.continuous
    (hf.norm_le_max_mul_one_add_norm_pow one_ne_zero) x).continuousWithinAt
    (fun t ht ↦ hasDerivAt_ouSemigroup_of_growth hf.continuous.stronglyMeasurable
      (hf.norm_le_max_mul_one_add_norm_pow one_ne_zero) ht x) hint hlim
  simpa using h

end ProbabilityTheory
