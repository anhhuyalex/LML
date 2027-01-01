/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.OrnsteinUhlenbeck.Basic
import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LipschitzIntegrable
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianPoincare
import LeanMachineLearning.ForMathlib.Probability.OrnsteinUhlenbeck.Smoothing
import TauCeti.Probability.Distributions.Gaussian.Integrable
import TauCeti.Probability.OrnsteinUhlenbeck.DirichletForm
import TauCeti.Probability.OrnsteinUhlenbeck.Variance
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# The variance of a function of a Gaussian vector as an integral along the semigroup

Let `γ` be the standard Gaussian law and `P_t` the Ornstein–Uhlenbeck semigroup. For a Lipschitz
function `f`, which need not be differentiable everywhere,
`Var_γ f = 2 ∫_{t > 0} ∫ ‖D(P_t f)‖² dγ dt`, and `D(P_t f)(x) v = e^(-t) P_t (Df(·) v)(x)`.

## Main results

* `ProbabilityTheory.hasFDerivAt_ouSemigroup_of_lipschitzWith`: the derivative of `P_t f`, `t > 0`.
* `ProbabilityTheory.hasDerivAt_variance_ouSemigroup`: the variance of `P_t f` decreases at the
  rate `2 ∫ ‖D(P_t f)‖² dγ`.
* `ProbabilityTheory.variance_eq_integral_Ioi_ouSemigroup`: the representation of the variance.
* `ProbabilityTheory.variance_sub_variance_ouSemigroup_le`: the variance decreases by at most
  `(1 - e^(-2t)) ∫ ‖Df‖² dγ` until the time `t`.

## References

* R. van Handel, *Probability in High Dimension*, Lemma 2.28, Corollary 2.30 and proof of
  Theorem 8.17.
-/

public section

open MeasureTheory Real Filter Set TauCeti.Probability
open scoped Topology ContDiff Gradient RealInnerProductSpace NNReal

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] {f : EuclideanSpace ℝ ι → ℝ} {K : ℝ≥0} {t : ℝ}

/-- **The derivative of the semigroup on Lipschitz functions.** For a Lipschitz `f` and `t > 0`,
the derivative of `P_t f` is `e^(-t) ∫ Df d(ouKernel t x)`. By Rademacher's theorem, `Df` exists
almost everywhere for `ouKernel t x`. -/
theorem hasFDerivAt_ouSemigroup_of_lipschitzWith (hf : LipschitzWith K f) (ht : 0 < t)
    (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (ouSemigroup t f) (exp (-t) • ∫ y, fderiv ℝ f y ∂ouKernel t x) x := by
  have hσ : √(1 - exp (-2 * t)) ≠ 0 := (Real.sqrt_pos.2 (by simpa using ht)).ne'
  have hg (w : EuclideanSpace ℝ ι) : Integrable
      (fun z ↦ f (exp (-t) • w + √(1 - exp (-2 * t)) • z))
      (stdGaussian (EuclideanSpace ℝ ι)) := by
    refine IsGaussian.integrable_of_lipschitzWith (K := K * ‖√(1 - exp (-2 * t))‖₊)
      (hf.comp (LipschitzWith.of_dist_le_mul fun u v ↦ ?_))
    rw [dist_add_left, dist_smul₀, coe_nnNorm]
  have hm : Measurable fun z ↦ fderiv ℝ f (exp (-t) • x + √(1 - exp (-2 * t)) • z) :=
    (measurable_fderiv ℝ f).comp (by fun_prop)
  have hd := (hasFDerivAt_integral_of_dominated_loc_of_lip (𝕜 := ℝ) (s := univ)
    (F := fun w z ↦ f (exp (-t) • w + √(1 - exp (-2 * t)) • z))
    (F' := fun z ↦ exp (-t) • fderiv ℝ f (exp (-t) • x + √(1 - exp (-2 * t)) • z))
    (bound := fun _ ↦ K * exp (-t)) (μ := stdGaussian (EuclideanSpace ℝ ι)) (x₀ := x) univ_mem
    (.of_forall fun w ↦ (hg w).1) (hg x)
    (hm.const_smul (exp (-t))).aestronglyMeasurable
    (.of_forall fun z ↦ ?_) (integrable_const _) ?_).2
  · rw [integral_smul, ← integral_ouKernel_eq_integral_stdGaussian t (fderiv ℝ f) x] at hd
    refine hd.congr_of_eventuallyEq (.of_forall fun w ↦ ?_)
    rw [ouSemigroup_def, integral_ouKernel_eq_integral_stdGaussian]
  · refine LipschitzOnWith.of_dist_le_mul fun u _ w _ ↦ (hf.dist_le_mul _ _).trans_eq ?_
    rw [dist_add_right, dist_smul₀, Real.norm_of_nonneg (exp_nonneg _), ← mul_assoc]
    rw [Real.coe_nnabs, abs_of_nonneg (by positivity)]
  · filter_upwards [ae_differentiableAt_comp_add_smul_stdGaussian hf (exp (-t) • x) hσ] with z hz
    refine (hz.hasFDerivAt.comp x
      (((hasFDerivAt_id x).const_smul (exp (-t))).add_const _)).congr_fderiv ?_
    ext w
    simp

/-- For a Lipschitz `f`, `D(P_t f)(x) v = e^(-t) P_t (Df(·) v)(x)` at positive times. -/
theorem fderiv_ouSemigroup_apply_of_lipschitzWith (hf : LipschitzWith K f) (ht : 0 < t)
    (x v : EuclideanSpace ℝ ι) :
    fderiv ℝ (ouSemigroup t f) x v = exp (-t) * ouSemigroup t (fun y ↦ fderiv ℝ f y v) x := by
  have hi : Integrable (fderiv ℝ f) (ouKernel t x) :=
    .of_bound (measurable_fderiv ℝ f).aestronglyMeasurable K
      (.of_forall fun y ↦ norm_fderiv_le_of_lipschitz ℝ hf)
  rw [(hasFDerivAt_ouSemigroup_of_lipschitzWith hf ht x).fderiv, ouSemigroup_def]
  exact congrArg (exp (-t) * ·) (ContinuousLinearMap.integral_apply hi v)

/-- Up to a factor which does not depend on `t ≥ 0`, `P_t f` grows at most linearly. -/
private theorem exists_norm_ouSemigroup_le (hf : LipschitzWith K f) :
    ∃ A, ∀ t, 0 ≤ t → ∀ x, ‖ouSemigroup t f x‖ ≤ A * (2 + ‖x‖) := by
  refine ⟨max (K : ℝ) ‖f 0‖ * ∫ z, (1 + ‖z‖) ^ 1 ∂stdGaussian (EuclideanSpace ℝ ι),
    fun t ht x ↦ ?_⟩
  rw [ouSemigroup_def]
  simpa only [pow_one] using norm_integral_ouKernel_le_of_growth
    (hf.norm_le_max_mul_one_add_norm_pow one_ne_zero) ht x

/-- The generator applied to `P_s f` grows at most linearly, uniformly in `s ≥ t > 0`. -/
private theorem exists_norm_ouGenerator_ouSemigroup_le (hf : LipschitzWith K f) (ht : 0 < t) :
    ∃ B, ∀ s, t ≤ s → ∀ x, ‖ouGenerator (ouSemigroup s f) x‖ ≤ B * (2 + ‖x‖) := by
  refine ⟨Fintype.card ι * (K * √(2 / π) * (1 / √(1 - exp (-2 * t)))) + K, fun s hs x ↦ ?_⟩
  have hσ : 0 < √(1 - exp (-2 * t)) := Real.sqrt_pos.2 (by simpa using ht)
  have h₁ (y : EuclideanSpace ℝ ι) : ‖fderiv ℝ (ouSemigroup s f) y‖ ≤ K * (1 + ‖y‖) ^ 0 := by
    refine (norm_fderiv_ouSemigroup_le hf s y).trans ?_
    rw [pow_zero]
    gcongr
    exact exp_le_one_iff.2 (neg_nonpos.2 (ht.le.trans hs))
  have h₂ (y : EuclideanSpace ℝ ι) : ‖iteratedFDeriv ℝ 2 (ouSemigroup s f) y‖ ≤
      K * √(2 / π) * (1 / √(1 - exp (-2 * t))) * (1 + ‖y‖) ^ 0 := by
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, pow_zero, mul_one]
    refine (norm_fderiv_fderiv_ouSemigroup_le hf (ht.trans_le hs) y).trans ?_
    refine mul_le_mul_of_nonneg_left (div_le_div₀ zero_le_one
      (exp_le_one_iff.2 (by linarith)) hσ (Real.sqrt_le_sqrt ?_)) (by positivity)
    exact sub_le_sub_left (exp_le_exp.2 (by linarith)) 1
  refine (norm_ouGenerator_le h₁ h₂ x).trans ?_
  simp only [zero_add, zero_le, sup_of_le_right, pow_one]
  gcongr
  norm_num

/-- A function of linear growth is square integrable for the Gaussian law. -/
private theorem integrable_two_add_norm_sq (A : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ A * (2 + ‖x‖) ^ 2) (stdGaussian _) := by
  refine .const_mul ?_ A
  refine IsGaussian.integrable_of_norm_le_mul_one_add_norm_pow (m := 2) (C := 4)
    (g := fun x : EuclideanSpace ℝ ι ↦ (2 + ‖x‖) ^ 2) (by fun_prop) (fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  nlinarith [norm_nonneg x]

/-- `P_t f` is square integrable for a Lipschitz function `f`. -/
private theorem memLp_ouSemigroup_of_lipschitzWith (hf : LipschitzWith K f) (ht : 0 ≤ t) :
    MemLp (ouSemigroup t f) 2 (stdGaussian (EuclideanSpace ℝ ι)) :=
  memLp_ouSemigroup ht one_le_two
    (hf.comp_memLp_of_isFiniteMeasure IsGaussian.memLp_two_id)

/-- **The variance decreases along the semigroup** at the rate `2 ∫ ‖D(P_t f)‖² dγ`, for a
Lipschitz function `f` and `t > 0` (van Handel, Lemma 2.28). -/
theorem hasDerivAt_variance_ouSemigroup (hf : LipschitzWith K f) (ht : 0 < t) :
    HasDerivAt (fun s ↦ Var[ouSemigroup s f; stdGaussian (EuclideanSpace ℝ ι)])
      (-(2 * ∫ x, ‖fderiv ℝ (ouSemigroup t f) x‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι))) t := by
  obtain ⟨A, hA⟩ := exists_norm_ouSemigroup_le hf
  obtain ⟨B, hB⟩ := exists_norm_ouGenerator_ouSemigroup_le hf (half_pos ht)
  have hfm := hf.continuous.stronglyMeasurable
  have hfC := hf.norm_le_max_mul_one_add_norm_pow one_ne_zero
  have hs : Ioi (t / 2) ∈ 𝓝 t := Ioi_mem_nhds (half_lt_self ht)
  have hsm {s : ℝ} (hs : 0 < s) : ContDiff ℝ ∞ (ouSemigroup s f) := contDiff_ouSemigroup hfm hfC hs
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x ↦ ouSemigroup s f x ^ 2)
    (F' := fun s x ↦ 2 * (ouSemigroup s f x * ouGenerator (ouSemigroup s f) x))
    (bound := fun x ↦ 2 * (A * B) * (2 + ‖x‖) ^ 2) (μ := stdGaussian (EuclideanSpace ℝ ι)) hs
    ?_ (memLp_ouSemigroup_of_lipschitzWith hf ht.le).integrable_sq ?_ ?_
    (integrable_two_add_norm_sq _) ?_).2
  · have hv : (fun s ↦ Var[ouSemigroup s f; stdGaussian (EuclideanSpace ℝ ι)]) =ᶠ[𝓝 t]
        fun s ↦ ∫ x, ouSemigroup s f x ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) -
          (∫ x, f x ∂stdGaussian (EuclideanSpace ℝ ι)) ^ 2 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [variance_eq_sub (memLp_ouSemigroup_of_lipschitzWith hf hs.le),
        integral_ouSemigroup hs.le (IsGaussian.integrable_of_lipschitzWith hf)]
      rfl
    refine ((hd.sub_const _).congr_of_eventuallyEq hv).congr_deriv ?_
    obtain ⟨D, hD⟩ := exists_norm_iteratedFDeriv_two_ouSemigroup_le hfm hfC ht
    rw [integral_const_mul, integral_mul_ouGenerator (m₁ := 0) (C₁ := K * exp (-t))
      ((hsm ht).differentiable (by simp)) (by simpa using norm_fderiv_ouSemigroup_le hf t)
      (((hsm ht).fderiv_right (m := 1) (by simp)).differentiable one_ne_zero) hD, mul_neg]
    simp [gradient]
  · filter_upwards [Ioi_mem_nhds ht] with s hs
    exact ((hsm hs).continuous.pow 2).aestronglyMeasurable
  · exact (((hsm ht).continuous.mul (hsm ht |>.of_le (by simp)).continuous_ouGenerator).const_mul
      2).aestronglyMeasurable
  · refine .of_forall fun x s hs ↦ ?_
    have h1 := hA s ((half_pos ht).trans hs).le x
    have h2 := hB s (le_of_lt hs) x
    rw [norm_mul, norm_mul, Real.norm_ofNat]
    calc _ ≤ 2 * (A * (2 + ‖x‖) * (B * (2 + ‖x‖))) := by
          have := (norm_nonneg _).trans h1
          gcongr
      _ = _ := by ring
  · refine .of_forall fun x s hs ↦ ?_
    refine ((hasDerivAt_ouSemigroup_of_growth hfm hfC ((half_pos ht).trans hs) x).fun_pow
      2).congr_deriv ?_
    push_cast
    ring

/-- The variance of `P_t f` is continuous at `t = 0`, for a Lipschitz function `f`. -/
theorem continuousWithinAt_variance_ouSemigroup (hf : LipschitzWith K f) :
    ContinuousWithinAt (fun s ↦ Var[ouSemigroup s f; stdGaussian (EuclideanSpace ℝ ι)])
      (Ici 0) 0 := by
  obtain ⟨A, hA⟩ := exists_norm_ouSemigroup_le hf
  have hv {s : ℝ} (hs : 0 ≤ s) : Var[ouSemigroup s f; stdGaussian (EuclideanSpace ℝ ι)] =
      ∫ x, ouSemigroup s f x ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) -
        (∫ x, f x ∂stdGaussian (EuclideanSpace ℝ ι)) ^ 2 := by
    rw [variance_eq_sub (memLp_ouSemigroup_of_lipschitzWith hf hs),
      integral_ouSemigroup hs (IsGaussian.integrable_of_lipschitzWith hf)]
    rfl
  refine ContinuousWithinAt.congr (.sub ?_ continuousWithinAt_const) (fun s hs ↦ hv hs) (hv le_rfl)
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ A ^ 2 * (2 + ‖x‖) ^ 2) ?_ ?_
    (integrable_two_add_norm_sq _) (.of_forall fun x ↦ ?_)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (memLp_ouSemigroup_of_lipschitzWith hf hs).aestronglyMeasurable.pow 2
  · filter_upwards [self_mem_nhdsWithin] with s hs
    refine .of_forall fun x ↦ ?_
    rw [norm_pow, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hA s hs x) 2
  · exact ((continuous_ouSemigroup_apply hf.continuous
      (hf.norm_le_max_mul_one_add_norm_pow one_ne_zero) x).pow 2).continuousWithinAt

/-- The variance of `P_t f` tends to `0` as `t → ∞`. -/
private theorem tendsto_variance_ouSemigroup (hf : LipschitzWith K f) :
    Tendsto (fun s ↦ Var[ouSemigroup s f; stdGaussian (EuclideanSpace ℝ ι)]) atTop (𝓝 0) := by
  have h : Tendsto (fun s : ℝ ↦ exp (-2 * s) * Var[f; stdGaussian (EuclideanSpace ℝ ι)]) atTop
      (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))).mul_const _
  refine squeeze_zero' (.of_forall fun s ↦ variance_nonneg _ _) ?_ h
  filter_upwards [eventually_ge_atTop 0] with s hs
  exact variance_ouSemigroup_le hs
    (hf.comp_memLp_of_isFiniteMeasure IsGaussian.memLp_two_id)

/-- **The variance as an integral along the semigroup** (van Handel, Corollary 2.30 for the
Ornstein–Uhlenbeck semigroup): for a Lipschitz function `f` and the standard Gaussian law `γ`,
`Var_γ f = ∫_{t > 0} 2 ∫ ‖D(P_t f)‖² dγ dt`. -/
theorem variance_eq_integral_Ioi_ouSemigroup (hf : LipschitzWith K f) :
    Var[f; stdGaussian (EuclideanSpace ℝ ι)] = ∫ t in Ioi 0,
      2 * ∫ x, ‖fderiv ℝ (ouSemigroup t f) x‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) := by
  have h := integral_Ioi_of_hasDerivAt_of_nonpos (continuousWithinAt_variance_ouSemigroup hf)
    (fun t ht ↦ hasDerivAt_variance_ouSemigroup hf ht)
    (fun t _ ↦ neg_nonpos.2 (by positivity)) (tendsto_variance_ouSemigroup hf)
  simp only [integral_neg, ouSemigroup_zero, zero_sub, neg_inj] at h
  exact h.symm

/-- The integrand of `variance_eq_integral_Ioi_ouSemigroup` is integrable. -/
theorem integrableOn_Ioi_integral_sq_norm_fderiv_ouSemigroup (hf : LipschitzWith K f) :
    IntegrableOn (fun t ↦ 2 * ∫ x, ‖fderiv ℝ (ouSemigroup t f) x‖ ^ 2
      ∂stdGaussian (EuclideanSpace ℝ ι)) (Ioi 0) := by
  have h := integrableOn_Ioi_deriv_of_nonpos (continuousWithinAt_variance_ouSemigroup hf)
    (fun t ht ↦ hasDerivAt_variance_ouSemigroup hf ht)
    (fun t _ ↦ neg_nonpos.2 (by positivity)) (tendsto_variance_ouSemigroup hf)
  simpa only [neg_neg] using h.fun_neg

/-- **The energy decreases exponentially along the semigroup:** for a Lipschitz function `f` and
`t > 0`, `∫ ‖D(P_t f)‖² dγ ≤ e^(-2t) ∫ ‖Df‖² dγ`. -/
theorem integral_sq_norm_fderiv_ouSemigroup_le (hf : LipschitzWith K f) (ht : 0 < t) :
    ∫ x, ‖fderiv ℝ (ouSemigroup t f) x‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) ≤
      exp (-2 * t) * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) := by
  have hb (x) : ‖‖fderiv ℝ f x‖ ^ 2‖ ≤ (K : ℝ) ^ 2 := by
    rw [norm_pow, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hf) 2
  have hm := (measurable_fderiv ℝ f).norm.pow_const 2
  have hi : Integrable (fun x ↦ ‖fderiv ℝ f x‖ ^ 2) (stdGaussian (EuclideanSpace ℝ ι)) :=
    .of_bound hm.aestronglyMeasurable _ (.of_forall hb)
  rw [← integral_ouSemigroup ht.le hi, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun x ↦ by positivity)
    (((memLp_ouSemigroup ht.le le_rfl (memLp_one_iff_integrable.2 hi)).integrable
      le_rfl).const_mul _) (.of_forall fun x ↦ ?_)
  change ‖fderiv ℝ (ouSemigroup t f) x‖ ^ 2 ≤ _
  rw [(hasFDerivAt_ouSemigroup_of_lipschitzWith hf ht x).fderiv, norm_smul, mul_pow]
  rw [norm_of_nonneg (exp_nonneg _), ← exp_natCast_mul]
  have hL : MemLp (fderiv ℝ f) 2 (ouKernel t x) := .of_bound
    (measurable_fderiv ℝ f).aestronglyMeasurable K
      (.of_forall fun y ↦ norm_fderiv_le_of_lipschitz ℝ hf)
  have he : ((2 : ℕ) : ℝ) * -t = -2 * t := by
    push_cast
    ring
  beta_reduce
  rw [he, ouSemigroup_def]
  exact mul_le_mul_of_nonneg_left (sq_norm_integral_le_integral_sq_norm hL) (exp_nonneg _)

/-- **The loss of variance until the time `t`** is at most `(1 - e^(-2t)) ∫ ‖Df‖² dγ`, for a
Lipschitz function `f`. The limit `t → ∞` is the Gaussian Poincaré inequality. -/
theorem variance_sub_variance_ouSemigroup_le (hf : LipschitzWith K f) (ht : 0 ≤ t) :
    Var[f; stdGaussian (EuclideanSpace ℝ ι)] -
        Var[ouSemigroup t f; stdGaussian (EuclideanSpace ℝ ι)] ≤
      (1 - exp (-2 * t)) * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) := by
  set D := ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι)
  let V (s : ℝ) := Var[ouSemigroup s f; stdGaussian (EuclideanSpace ℝ ι)] - exp (-2 * s) * D
  have hd (s : ℝ) : HasDerivAt (fun s ↦ exp (-2 * s) * D) (exp (-2 * s) * -2 * D) s := by
    simpa using (((hasDerivAt_id s).const_mul (-2)).exp).mul_const D
  have hV (s : ℝ) (hs : 0 < s) := (hasDerivAt_variance_ouSemigroup hf hs).fun_sub (hd s)
  have hmono : MonotoneOn V (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (fun s hs ↦ ?_)
      (fun s hs ↦ (hV s (by simpa using hs)).hasDerivWithinAt) fun s hs ↦ ?_
    · rcases (mem_Ici.1 hs).eq_or_lt with rfl | hs
      · exact (continuousWithinAt_variance_ouSemigroup hf).sub
          (hd 0).continuousAt.continuousWithinAt
      · exact (hV s hs).continuousAt.continuousWithinAt
    · have h := integral_sq_norm_fderiv_ouSemigroup_le hf (t := s) (by simpa using hs)
      linarith only [h]
  have h := hmono self_mem_Ici ht ht
  simp only [V, ouSemigroup_zero, mul_zero, exp_zero] at h
  linarith only [h]

end ProbabilityTheory
