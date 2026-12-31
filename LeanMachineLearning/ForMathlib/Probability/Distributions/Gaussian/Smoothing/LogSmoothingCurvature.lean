/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothing
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.GaussianAffineDerivative
public import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.Basic
public import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.JensenLog
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianMomentBound
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.GaussianSmoothingLogDeriv
import TauCeti.Probability.Distributions.Gaussian.Affine
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
import LeanMachineLearning.ForMathlib.Analysis.Convex.LogConcaveMarginal
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# The second derivative of the logarithm of a Gaussian smoothing

Let `f` be a measurable function that is bounded above, let `ξ` be a standard Gaussian variable, and
let `s ≠ 0`. The function `v x = log 𝔼 exp f(x + s ξ)` has two derivatives. The derivatives fall on
the Gaussian density, so `f` may be discontinuous. The second derivative is `(Var ξ - 1) / s²`,
where the variance is taken for the density proportional to `exp f(x + s ξ)`. Hence `v'' ≥ -1 / s²`
for every `f`. If `|f| ≤ B`, then `v'' + (v')² ≤ (exp (2 B) - 1) / s²`.

## Main results

* `ProbabilityTheory.hasDerivAt_log_integral_exp_comp_add_gaussianReal_of_le`: the two derivatives.
* `ProbabilityTheory.neg_one_div_sq_le_deriv_deriv_log_integral_comp_add_gaussianReal`: the lower
  bound, for every bounded measurable function `g ≥ 0` in place of `exp f` that is not zero almost
  everywhere.
* `ProbabilityTheory.neg_one_div_sq_le_deriv_deriv_log_integral_exp_comp_add_gaussianReal`: the
  lower bound for `exp f`.
* `ProbabilityTheory.deriv_deriv_add_sq_deriv_log_integral_exp_comp_add_gaussianReal_le`: the upper
  bound for a bounded function.
* `ProbabilityTheory.concaveOn_log_integral_exp_gaussianReal`,
  `ProbabilityTheory.concaveOn_logMeanExp_comp_add_gaussianReal`: the smoothing preserves concavity,
  by the Prékopa–Leindler inequality.
* `ProbabilityTheory.concaveOn_and_bounds_log_integral_exp_comp_add_gaussianReal`: concavity,
  Lipschitz constant and linear lower bound for a concave function `u ≤ 0`.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {f : ℝ → ℝ} {U B s : ℝ}

/-- The powers of the Gaussian variable are integrable against the weight of a function that is
bounded above. -/
theorem integrable_pow_mul_exp_comp_add_gaussianReal (hf : Measurable f) (hU : ∀ x, f x ≤ U)
    (k : ℕ) (x s : ℝ) :
    Integrable (fun ξ => ξ ^ k * Real.exp (f (x + s * ξ))) (gaussianReal 0 1) :=
  (TauCeti.integrable_pow_gaussianReal 0 1 k).mul_bdd
    (Measurable.aestronglyMeasurable (by fun_prop)) (c := Real.exp U) (.of_forall fun ξ => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.2 (hU _))

/-- **The first two derivatives of the logarithm of a Gaussian smoothing.** Let `f` be measurable
and bounded above, `s ≠ 0`, and `v x = log 𝔼 exp f(x + s ξ)`. Then `v' = A / (s Z)` and
`v'' = K / (s² Z) - (A / (s Z))²` with `Z = 𝔼 exp f(x + s ξ)`, `A = 𝔼 [ξ exp f(x + s ξ)]` and
`K = 𝔼 [(ξ² - 1) exp f(x + s ξ)]`. -/
theorem hasDerivAt_log_integral_exp_comp_add_gaussianReal_of_le (hf : Measurable f)
    (hU : ∀ x, f x ≤ U) (hs : s ≠ 0) (x : ℝ) :
    HasDerivAt (fun x => Real.log (∫ ξ, Real.exp (f (x + s * ξ)) ∂gaussianReal 0 1))
        ((∫ ξ, ξ * Real.exp (f (x + s * ξ)) ∂gaussianReal 0 1) /
          (s * ∫ ξ, Real.exp (f (x + s * ξ)) ∂gaussianReal 0 1)) x ∧
      HasDerivAt (deriv fun x => Real.log (∫ ξ, Real.exp (f (x + s * ξ)) ∂gaussianReal 0 1))
        ((∫ ξ, (ξ ^ 2 - 1) * Real.exp (f (x + s * ξ)) ∂gaussianReal 0 1) /
            (s ^ 2 * ∫ ξ, Real.exp (f (x + s * ξ)) ∂gaussianReal 0 1) -
          ((∫ ξ, ξ * Real.exp (f (x + s * ξ)) ∂gaussianReal 0 1) /
            (s * ∫ ξ, Real.exp (f (x + s * ξ)) ∂gaussianReal 0 1)) ^ 2) x := by
  have hg : AEStronglyMeasurable (fun x => Real.exp (f x)) volume := hf.exp.aestronglyMeasurable
  have hB : ∀ᵐ x ∂(volume : Measure ℝ), ‖Real.exp (f x)‖ ≤ Real.exp U := .of_forall fun x => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.2 (hU x)
  have hZ (y : ℝ) := (integral_exp_comp_add_gaussianReal_pos hf hU y s).ne'
  have eA (y : ℝ) : ∫ ξ, (ξ / s) • Real.exp (f (y + s * ξ)) ∂gaussianReal 0 1 =
      (∫ ξ, ξ * Real.exp (f (y + s * ξ)) ∂gaussianReal 0 1) / s := by
    rw [← integral_div]
    exact integral_congr_ae (.of_forall fun ξ => by simp only [smul_eq_mul]; ring)
  have eK : ∫ ξ, ((ξ ^ 2 - 1) / s ^ 2) • Real.exp (f (x + s * ξ)) ∂gaussianReal 0 1 =
      (∫ ξ, (ξ ^ 2 - 1) * Real.exp (f (x + s * ξ)) ∂gaussianReal 0 1) / s ^ 2 := by
    rw [← integral_div]
    exact integral_congr_ae (.of_forall fun ξ => by simp only [smul_eq_mul]; ring)
  have h1 (y : ℝ) := (hasDerivAt_integral_comp_add_mul_gaussianReal_of_ae_bounded hg hB hs y).log
    (hZ y)
  refine ⟨(h1 x).congr_deriv (by rw [eA, div_div]), ?_⟩
  rw [show deriv (fun x => Real.log (∫ ξ, Real.exp (f (x + s * ξ)) ∂gaussianReal 0 1)) = _ from
    funext fun y => (h1 y).deriv]
  refine ((hasDerivAt_integral_id_div_smul_comp_add_mul_gaussianReal hg hB hs x).fun_div
    (hasDerivAt_integral_comp_add_mul_gaussianReal_of_ae_bounded hg hB hs x) (hZ x)).congr_deriv ?_
  rw [eA, eK]
  have := hZ x
  generalize ∫ ξ, Real.exp (f (x + s * ξ)) ∂gaussianReal 0 1 = Z at *
  generalize ∫ ξ, (ξ ^ 2 - 1) * Real.exp (f (x + s * ξ)) ∂gaussianReal 0 1 = K
  field_simp

/-- **The second derivative of the logarithm of a Gaussian smoothing is at least `-1 / s²`.** The
function `g ≥ 0` is measurable and bounded, and it is not zero almost everywhere. -/
theorem neg_one_div_sq_le_deriv_deriv_log_integral_comp_add_gaussianReal {g : ℝ → ℝ}
    {C : ℝ} (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hC : ∀ x, g x ≤ C) (hs : s ≠ 0)
    (hpos : 0 < ∫ ξ, g (s * ξ) ∂gaussianReal 0 1) (x : ℝ) : -(1 / s ^ 2) ≤
      deriv (deriv fun x => Real.log (∫ ξ, g (x + s * ξ) ∂gaussianReal 0 1)) x := by
  let v : NNReal := .mk (s ^ 2) (sq_nonneg s)
  have e (x : ℝ) : ∫ ξ, g (x + s * ξ) ∂gaussianReal 0 1 = ∫ z, g z ∂gaussianReal x v := by
    have h : (gaussianReal 0 1).map (fun ξ => x + s * ξ) = gaussianReal x v := by
      rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
      simp [v]
    rw [← h, integral_map (by fun_prop) hg.aestronglyMeasurable]
  have hv : v ≠ 0 := fun h => hs (pow_eq_zero_iff two_ne_zero |>.1 (congrArg NNReal.toReal h))
  have hpos' : 0 < ∫ z, g z ∂gaussianReal 0 v := by simpa [← e] using hpos
  simp only [e]
  rw [funext fun y => (hasDerivAt_log_integral_gaussianReal hv hg hg0 hC hpos' y).deriv,
    (hasDerivAt_posteriorMean_sub_div hg hg0 hC x).deriv]
  exact neg_le_sub_iff_le_add.2 (le_add_of_nonneg_left
    (div_nonneg (variance_nonneg _ _) (sq_nonneg _)))

/-- **The lower bound of the second derivative of the logarithm of a Gaussian smoothing:** if `f`
is measurable and bounded above, `s ≠ 0`, and `v x = log 𝔼 exp f(x + s ξ)`, then
`v'' ≥ -1 / s²`. -/
theorem neg_one_div_sq_le_deriv_deriv_log_integral_exp_comp_add_gaussianReal (hf : Measurable f)
    (hU : ∀ x, f x ≤ U) (hs : s ≠ 0) (x : ℝ) : -(1 / s ^ 2) ≤
      deriv (deriv fun x => Real.log (∫ ξ, Real.exp (f (x + s * ξ)) ∂gaussianReal 0 1)) x :=
  neg_one_div_sq_le_deriv_deriv_log_integral_comp_add_gaussianReal (g := fun x => Real.exp (f x))
    hf.exp (fun _ => (Real.exp_pos _).le) (fun x => Real.exp_le_exp.2 (hU x)) hs
    (by simpa using integral_exp_comp_add_gaussianReal_pos hf hU 0 s) x

/-- **The upper bound for a bounded function:** if `|f| ≤ B` and `v x = log 𝔼 exp f(x + s ξ)`, then
`v'' + (v')² ≤ (exp (2 B) - 1) / s²`. -/
theorem deriv_deriv_add_sq_deriv_log_integral_exp_comp_add_gaussianReal_le (hf : Measurable f)
    (hB : ∀ x, |f x| ≤ B) (hs : s ≠ 0) (x : ℝ) :
    deriv (deriv fun x => Real.log (∫ ξ, Real.exp (f (x + s * ξ)) ∂gaussianReal 0 1)) x +
        deriv (fun x => Real.log (∫ ξ, Real.exp (f (x + s * ξ)) ∂gaussianReal 0 1)) x ^ 2 ≤
      (Real.exp (2 * B) - 1) / s ^ 2 := by
  have hU := fun y => (le_abs_self _).trans (hB y)
  obtain ⟨e1, e2⟩ := hasDerivAt_log_integral_exp_comp_add_gaussianReal_of_le hf hU hs x
  rw [e1.deriv, e2.deriv, sub_add_cancel]
  have hb (ξ : ℝ) := abs_le.1 (hB (x + s * ξ))
  have hi := integrable_exp_comp_add_gaussianReal hf hU x s
  have hi2 := integrable_pow_mul_exp_comp_add_gaussianReal hf hU 2 x s
  have h2 := TauCeti.integrable_pow_gaussianReal 0 1 2
  have h1 : Real.exp (-B) ≤ ∫ ξ, Real.exp (f (x + s * ξ)) ∂gaussianReal 0 1 := by
    simpa using integral_mono (integrable_const (Real.exp (-B))) hi
      fun ξ => Real.exp_le_exp.2 (hb ξ).1
  have h3 : ∫ ξ, ξ ^ 2 * Real.exp (f (x + s * ξ)) ∂gaussianReal 0 1 ≤ Real.exp B := by
    refine (integral_mono hi2 (h2.mul_const (Real.exp B)) fun ξ => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (hb ξ).2) (sq_nonneg ξ)).trans_eq ?_
    rw [integral_mul_const, integral_sq_gaussianReal_zero_one, one_mul]
  have h4 := (Real.exp_pos (-B)).trans_le h1
  have hs2 : 0 < s ^ 2 := by positivity
  simp only [sub_mul, one_mul]
  rw [integral_sub hi2 hi, mul_comm (s ^ 2), ← div_div]
  refine div_le_div_of_nonneg_right ?_ hs2.le
  rw [div_le_iff₀ h4, sub_mul, one_mul]
  refine sub_le_sub_right (h3.trans ?_) _
  calc Real.exp B = Real.exp (2 * B) * Real.exp (-B) := by rw [← Real.exp_add]; ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

/-- **The logarithm of the Gaussian mean of a log-concave weight is concave in a parameter:** if `F`
is concave on `ℝ × E`, then `y ↦ log 𝔼 exp F(ξ, y)` is concave. -/
theorem concaveOn_log_integral_exp_gaussianReal {E : Type*} [AddCommGroup E] [Module ℝ E]
    {F : ℝ × E → ℝ} (hF : ConcaveOn ℝ Set.univ F)
    (hi : ∀ y, Integrable (fun ξ => Real.exp (F (ξ, y))) (gaussianReal 0 1)) :
    ConcaveOn ℝ Set.univ fun y => Real.log (∫ ξ, Real.exp (F (ξ, y)) ∂gaussianReal 0 1) := by
  have hc : 0 < (√(2 * Real.pi))⁻¹ := by positivity
  have e (y : E) (ξ : ℝ) : gaussianPDFReal 0 1 ξ • Real.exp (F (ξ, y)) =
      Real.exp (F (ξ, y) + (-(ξ ^ 2 / 2) + Real.log (√(2 * Real.pi))⁻¹)) := by
    simp only [gaussianPDFReal_def, Real.exp_add, Real.exp_log hc, smul_eq_mul, NNReal.coe_one,
      mul_one, sub_zero, neg_div]
    ring
  have hq : ConcaveOn ℝ Set.univ fun z : ℝ × E =>
      -(z.1 ^ 2 / 2) + Real.log (√(2 * Real.pi))⁻¹ := by
    have h : ConvexOn ℝ Set.univ fun x : ℝ => x ^ 2 := even_two.convexOn_pow
    have h' := ((h.smul (c := (1 / 2 : ℝ)) (by norm_num)).comp_linearMap
      (LinearMap.fst ℝ ℝ E)).neg.add_const (Real.log (√(2 * Real.pi))⁻¹)
    refine h'.congr fun z _ => ?_
    simp [div_eq_inv_mul]
  simp only [integral_gaussianReal_eq_integral_smul one_ne_zero, e]
  refine concaveOn_log_integral_exp volume (hF.add hq) fun y => ?_
  have h := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    one_ne_zero).1 (hi y)
  exact h.congr (.of_forall fun ξ => e y ξ)

/-- **The log-mean-exponential over a Gaussian shift preserves concavity,** for a nonnegative
weight. -/
theorem concaveOn_logMeanExp_comp_add_gaussianReal {t : ℝ} (ht : 0 ≤ t)
    (hf : ConcaveOn ℝ Set.univ f) (s : ℝ)
    (h0 : ∀ x, Integrable (fun ξ => f (x + s * ξ)) (gaussianReal 0 1))
    (hi : ∀ x, Integrable (fun ξ => Real.exp (t * f (x + s * ξ))) (gaussianReal 0 1)) :
    ConcaveOn ℝ Set.univ fun x => logMeanExp (fun ξ => f (x + s * ξ)) (gaussianReal 0 1) t := by
  rcases ht.eq_or_lt with rfl | ht'
  · have h := convexOn_logMeanExp (μ := gaussianReal 0 1) (t := 0) le_rfl convex_univ
      (Φ := fun x ξ => -f (x + s * ξ)) (fun ξ => hf.neg.translate_left (s * ξ))
      (fun _ x _ => (h0 x).neg) (fun x _ => by simp)
    simp only [logMeanExp_zero, integral_neg] at h ⊢
    exact neg_convexOn_iff.1 h
  · simp only [logMeanExp_of_ne_zero ht'.ne']
    have hF : ConcaveOn ℝ Set.univ fun z : ℝ × ℝ => t * f (z.2 + s * z.1) :=
      (hf.comp_linearMap (LinearMap.snd ℝ ℝ ℝ + s • LinearMap.fst ℝ ℝ ℝ)).smul ht
    exact (concaveOn_log_integral_exp_gaussianReal hF hi).smul (inv_nonneg.2 ht)

/-- **Concavity and bounds of the Gaussian smoothing** (`u_v` in Talagrand, Eq. (3.99)). Let `u ≤ 0`
be concave and twice differentiable with `|u'| ≤ D` and `|u''| ≤ D₂`. For every scale `c`, the
function `v y = log 𝔼 exp (u (y + c ξ))` is concave, nonpositive and differentiable, `|v'| ≤ D`, and
`v` decreases at most linearly. -/
theorem concaveOn_and_bounds_log_integral_exp_comp_add_gaussianReal {u : ℝ → ℝ}
    (huc : ConcaveOn ℝ Set.univ u) (hu0 : ∀ x, u x ≤ 0) (hu1 : Differentiable ℝ u)
    (hu2 : Differentiable ℝ (deriv u)) {D D₂ : ℝ} (hD : ∀ x, |deriv u x| ≤ D)
    (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂) (c : ℝ) :
    ConcaveOn ℝ Set.univ (fun y => Real.log (∫ ξ, Real.exp (u (y + c * ξ)) ∂gaussianReal 0 1)) ∧
      (∀ y, Real.log (∫ ξ, Real.exp (u (y + c * ξ)) ∂gaussianReal 0 1) ≤ 0) ∧
      Differentiable ℝ (fun y => Real.log (∫ ξ, Real.exp (u (y + c * ξ)) ∂gaussianReal 0 1)) ∧
      (∀ y, |deriv (fun y => Real.log (∫ ξ, Real.exp (u (y + c * ξ)) ∂gaussianReal 0 1)) y| ≤ D) ∧
      ∀ y, -(|u 0| + D * (1 + |c|)) * (1 + |y|) ≤
        Real.log (∫ ξ, Real.exp (u (y + c * ξ)) ∂gaussianReal 0 1) := by
  have hum : Measurable u := hu1.continuous.measurable
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have hexp := integrable_exp_comp_add_gaussianReal hum hu0
  have hub (y ξ : ℝ) : |u (y + c * ξ)| ≤ |u 0| + D * |y| + D * |c| * |ξ| := by
    have h1 : |u (y + c * ξ)| ≤ |u 0| + D * |y + c * ξ| :=
      norm_le_norm_zero_add_of_norm_deriv_le hu1 hD _
    have h2 := mul_le_mul_of_nonneg_left ((abs_add_le y (c * ξ)).trans_eq (by rw [abs_mul])) hD0
    linarith
  have hbi (y : ℝ) : Integrable (fun ξ => |u 0| + D * |y| + D * |c| * |ξ|) (gaussianReal 0 1) :=
    (integrable_const _).add ((TauCeti.Probability.integrable_abs_gaussianReal _ _).const_mul _)
  have hui (y : ℝ) : Integrable (fun ξ => u (y + c * ξ)) (gaussianReal 0 1) :=
    (hbi y).mono' (hum.comp (by fun_prop)).aestronglyMeasurable (.of_forall (hub y))
  obtain ⟨hv, -, hv0, hvD, -⟩ :=
    differentiable_and_abs_deriv_deriv_le_log_integral_exp_comp_add_gaussianReal
      hu1 hu2 hu0 hD hD₂ c
  refine ⟨?_, hv0, hv, hvD, fun y => ?_⟩
  · simpa [logMeanExp_of_ne_zero] using concaveOn_logMeanExp_comp_add_gaussianReal zero_le_one huc c
      hui fun x => by simpa using hexp x c
  · have hjensen := integral_log_le_log_integral (fun ξ => Real.exp_pos (u (y + c * ξ)))
      (hexp y c) (by simpa using hui y)
    simp only [Real.log_exp] at hjensen
    refine le_trans ?_ hjensen
    have h := (neg_le_neg (abs_integral_le_integral_abs.trans
      (integral_mono (hui y).abs (hbi y) (hub y)))).trans (neg_abs_le _)
    rw [integral_add (integrable_const _)
        ((TauCeti.Probability.integrable_abs_gaussianReal _ _).const_mul _),
      integral_const_mul] at h
    simp only [integral_const, probReal_univ, one_smul] at h
    have h1 := mul_le_mul_of_nonneg_left integral_abs_gaussianReal_le_one
      (mul_nonneg hD0 (abs_nonneg c))
    have h2 : 0 ≤ D + |u 0| * |y| + D * |c| * |y| := by positivity
    linarith

end ProbabilityTheory
