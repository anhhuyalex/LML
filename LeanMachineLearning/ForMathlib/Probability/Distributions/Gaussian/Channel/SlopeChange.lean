/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.LogBoundedDeriv
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AEStronglyMeasurableDeriv
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Changing the slope of a channel with a Gaussian input

Let `x` be a centred Gaussian variable of variance `v`. A change of the slope from `a` to `b` in the
average of `f (a * x + r) • F x` changes this average by at most a constant times `v * |b - a|`.
The constant has the factor `max |a| |b|` in front of the second derivative of `f`, and the other
term contains the derivative of `F`. So the change is of second order if `a`, `b` and the derivative
of `F` are small.

The second theorem applies this to an observation `y` with the density `p · (a * x + r)`. Since the
density has the mean one for every input, only the deviation of the averaged function from a
constant matters.

## Main results

* `ProbabilityTheory.norm_integral_sub_smul_gaussianReal_le`: the change of the average.
* `ProbabilityTheory.norm_integral_channel_sub_le`: the change for an observation through a channel.
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' f'' : ℝ → ℝ} {F F' : ℝ → E}

/-- The product `x • (f' (s * x + r) • F x)` is at most `|x| * (D₁ * M₀)`. -/
private theorem norm_smul_smul_le {D₁ M₀ : ℝ} (h1 : ∀ x, |f' x| ≤ D₁) (h3 : ∀ x, ‖F x‖ ≤ M₀)
    (r s x : ℝ) : ‖x • (f' (s * x + r) • F x)‖ ≤ |x| * (D₁ * M₀) := by
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (h1 _) (h3 x) (norm_nonneg _)
    ((abs_nonneg _).trans (h1 0))) (abs_nonneg x)

/-- The derivative of the average in the slope, before the integration by parts. -/
private theorem hasDerivAt_integral_sub_smul (v : ℝ≥0) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hfc' : Continuous f') (hFc : Continuous F) {D₁ M₀ : ℝ} (h1 : ∀ x, |f' x| ≤ D₁)
    (h3 : ∀ x, ‖F x‖ ≤ M₀) (a r s : ℝ) :
    HasDerivAt (fun s => ∫ x, (f (s * x + r) - f (a * x + r)) • F x ∂gaussianReal 0 v)
      (∫ x, x • (f' (s * x + r) • F x) ∂gaussianReal 0 v) s := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have hx : Integrable (fun x : ℝ => |x|) (gaussianReal 0 v) :=
    TauCeti.Probability.integrable_abs_gaussianReal _ _
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun x => |x| * (D₁ * M₀))
    (F := fun s x => (f (s * x + r) - f (a * x + r)) • F x)
    (F' := fun s x => x • (f' (s * x + r) • F x)) (x₀ := s) Filter.univ_mem
    (.of_forall fun t => ?_) ?_ ?_ (.of_forall fun x t _ => norm_smul_smul_le h1 h3 r t x)
    (hx.mul_const _) (.of_forall fun x t _ => ?_)).2
  · exact (by fun_prop : Continuous fun x => (f (t * x + r) - f (a * x + r)) • F x
      ).aestronglyMeasurable
  · refine (hx.mul_const (D₁ * |s - a| * M₀)).mono' (by fun_prop : Continuous fun x =>
      (f (s * x + r) - f (a * x + r)) • F x).aestronglyMeasurable (.of_forall fun x => ?_)
    have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (hf y).hasDerivWithinAt) (fun y _ => h1 y) (mem_univ (a * x + r))
      (mem_univ (s * x + r))
    rw [add_sub_add_right_eq_sub, ← sub_mul, norm_mul] at h
    rw [norm_smul]
    calc ‖f (s * x + r) - f (a * x + r)‖ * ‖F x‖ ≤ D₁ * (‖s - a‖ * ‖x‖) * M₀ :=
          mul_le_mul h (h3 x) (norm_nonneg _) ((norm_nonneg _).trans h)
      _ = |x| * (D₁ * |s - a| * M₀) := by
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
          ring
  · exact (by fun_prop : Continuous fun x => x • (f' (s * x + r) • F x)).aestronglyMeasurable
  · have h := (hf (t * x + r)).comp t (((hasDerivAt_id t).mul_const x).add_const r)
    rw [one_mul, mul_comm] at h
    simpa only [mul_smul, Function.comp_def, id_eq] using
      (h.sub_const (f (a * x + r))).smul_const (F x)

/-- **Changing the slope of a Gaussian input.** The functions `f` and `F` are differentiable, `f` is
twice differentiable, and `D₁`, `D₂`, `M₀`, `M₁` bound the derivatives of `f`, the function `F` and
its derivative. Then the averages of `f (a * x + r) • F x` and `f (b * x + r) • F x` for a centred
Gaussian `x` of variance `v` differ by at most `v * (A * D₂ * M₀ + D₁ * M₁) * |b - a|`, where
`|a|, |b| ≤ A`. The proof integrates by parts in `x` for every slope between `a` and `b`. -/
theorem norm_integral_sub_smul_gaussianReal_le (v : ℝ≥0) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hF : ∀ x, HasDerivAt F (F' x) x) {D₁ D₂ M₀ M₁ : ℝ}
    (h1 : ∀ x, |f' x| ≤ D₁) (h2 : ∀ x, |f'' x| ≤ D₂) (h3 : ∀ x, ‖F x‖ ≤ M₀)
    (h4 : ∀ x, ‖F' x‖ ≤ M₁) {A a b : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ A) (r : ℝ) :
    ‖∫ x, (f (b * x + r) - f (a * x + r)) • F x ∂gaussianReal 0 v‖ ≤
      v * (A * D₂ * M₀ + D₁ * M₁) * |b - a| := by
  have hfc' : Continuous f' := continuous_iff_continuousAt.2 fun x => (hf' x).continuousAt
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x => (hF x).continuousAt
  have hx : Integrable (fun x : ℝ => |x|) (gaussianReal 0 v) :=
    TauCeti.Probability.integrable_abs_gaussianReal _ _
  have hD (s : ℝ) (hs : s ∈ Icc (-A) A) :
      ‖∫ x, x • (f' (s * x + r) • F x) ∂gaussianReal 0 v‖ ≤ v * (A * D₂ * M₀ + D₁ * M₁) := by
    have hG (x : ℝ) : HasDerivAt (fun x => f' (s * x + r) • F x)
        (f' (s * x + r) • F' x + (s * f'' (s * x + r)) • F x) x := by
      have h := (hf' (s * x + r)).comp x (((hasDerivAt_id x).const_mul s).add_const r)
      rw [mul_one, mul_comm] at h
      exact h.fun_smul (hF x)
    have hGb (x : ℝ) : ‖f' (s * x + r) • F' x + (s * f'' (s * x + r)) • F x‖ ≤
        A * D₂ * M₀ + D₁ * M₁ := by
      have hs' := abs_le.2 hs
      have hA := (abs_nonneg _).trans hs'
      refine (norm_add_le _ _).trans ((add_comm _ _).trans_le (add_le_add ?_ ?_))
      · rw [norm_smul, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (mul_le_mul hs' (h2 _) (abs_nonneg _) hA) (h3 x) (norm_nonneg _)
          (mul_nonneg hA ((abs_nonneg _).trans (h2 0)))
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (h1 _) (h4 x) (norm_nonneg _) ((abs_nonneg _).trans (h1 0))
    have hi : Integrable (fun x => x • (f' (s * x + r) • F x)) (gaussianReal 0 v) :=
      (hx.mul_const (D₁ * M₀)).mono' (by fun_prop : Continuous fun x =>
        x • (f' (s * x + r) • F x)).aestronglyMeasurable
          (.of_forall (norm_smul_smul_le h1 h3 r s))
    rw [integral_id_smul_gaussianReal_eq v hG hi (.of_bound
      (stronglyMeasurable_of_forall_hasDerivAt hG).aestronglyMeasurable _ (.of_forall hGb)),
      norm_smul, NNReal.norm_eq]
    gcongr
    exact norm_integral_le_of_ae_norm_le (.of_forall hGb)
  have key := (convex_Icc (-A) A).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hasDerivAt_integral_sub_smul v hf hfc' hFc h1 h3 a r s).hasDerivWithinAt) hD
    (abs_le.1 ha) (abs_le.1 hb)
  simpa using key

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν] {p : Y → ℝ → ℝ}
  {C M ℓ K : Y → ℝ} {G G' : Y → ℝ → E}

/-- **Changing the slope of the input of a channel.** For the input `s`, the observation `y` has the
density `p y s` with respect to `ν`. The derivatives of `p y` are at most `C y * p y`, and
`p y ≤ M y`. The function `G y` of the Gaussian input stays within `ℓ y` of a constant `c`, and its
derivative is at most `K y`. Then the average of `G` changes by at most
`v * ∫ (A * C * M * ℓ + C * M * K) * |b - a|` if the slope of the input changes from `a` to `b`. -/
theorem norm_integral_channel_sub_le [CompleteSpace E] (v : ℝ≥0)
    (hpm : Measurable (Function.uncurry p))
    (H : ∀ y, HasLogBoundedDerivs (p y) (C y)) (hM : ∀ y s, p y s ≤ M y)
    (h1 : ∀ s, ∫ y, p y s ∂ν = 1)
    (hGm : AEStronglyMeasurable (Function.uncurry fun x y => G y x) ((gaussianReal 0 v).prod ν))
    (hG : ∀ y x, HasDerivAt (G y) (G' y x) x) (c : E) (hℓ : ∀ y x, ‖G y x - c‖ ≤ ℓ y)
    (hK : ∀ y x, ‖G' y x‖ ≤ K y) (hi0 : Integrable (fun y => M y * ℓ y) ν) {A a b : ℝ}
    (hi : Integrable (fun y => A * (C y * M y) * ℓ y + C y * M y * K y) ν)
    (ha : |a| ≤ A) (hb : |b| ≤ A) (r : ℝ) :
    ‖(∫ x, ∫ y, p y (b * x + r) • G y x ∂ν ∂gaussianReal 0 v) -
        ∫ x, ∫ y, p y (a * x + r) • G y x ∂ν ∂gaussianReal 0 v‖ ≤
      v * (∫ y, A * (C y * M y) * ℓ y + C y * M y * K y ∂ν) * |b - a| := by
  have hp0 (y : Y) (s : ℝ) := ((H y).pos s).le
  have hpi (s : ℝ) : Integrable (fun y => p y s) ν :=
    .of_integral_ne_zero ((h1 s).trans_ne one_ne_zero)
  have hJ (s : ℝ) : Integrable (fun z : ℝ × Y => p z.2 (s * z.1 + r) • (G z.2 z.1 - c))
      ((gaussianReal 0 v).prod ν) := by
    have hm : Measurable fun z : ℝ × Y => (z.2, s * z.1 + r) := by fun_prop
    refine (hi0.comp_snd _).mono' ((hpm.comp hm).aestronglyMeasurable.smul
      (hGm.sub aestronglyMeasurable_const)) (.of_forall fun z => ?_)
    rw [norm_smul, Real.norm_of_nonneg (hp0 _ _)]
    exact mul_le_mul (hM _ _) (hℓ _ _) (norm_nonneg _) ((hp0 _ 0).trans (hM _ 0))
  have hs (s : ℝ) : ∫ x, ∫ y, p y (s * x + r) • G y x ∂ν ∂gaussianReal 0 v =
      (∫ x, ∫ y, p y (s * x + r) • (G y x - c) ∂ν ∂gaussianReal 0 v) +
        ∫ _, c ∂gaussianReal 0 v := by
    rw [← integral_add (hJ s).integral_prod_left (integrable_const c)]
    refine integral_congr_ae ((hJ s).prod_right_ae.mono fun x hx => ?_)
    have hc : ∫ y, p y (s * x + r) • c ∂ν = c := by rw [integral_smul_const, h1, one_smul]
    refine Eq.trans ?_ (congrArg (_ + ·) hc)
    rw [← integral_add hx ((hpi _).smul_const c)]
    simp only [smul_sub, sub_add_cancel]
  have hd (y : Y) := norm_integral_sub_smul_gaussianReal_le v
    (fun x => ((H y).differentiable x).hasDerivAt)
    (fun x => (((H y).contDiff.deriv' (n := 1)).differentiable one_ne_zero x).hasDerivAt)
    (fun x => (hG y x).sub_const c)
    (fun x => ((H y).abs_deriv_le x).trans (mul_le_mul_of_nonneg_left (hM y x) (H y).nonneg))
    (fun x => ((H y).abs_deriv_deriv_le x).trans
      (mul_le_mul_of_nonneg_left (hM y x) (H y).nonneg))
    (hℓ y) (hK y) ha hb r
  rw [hs, hs, add_sub_add_right_eq_sub, ← integral_sub (hJ b).integral_prod_left
    (hJ a).integral_prod_left]
  have hsw : ∫ x, ((∫ y, p y (b * x + r) • (G y x - c) ∂ν) -
      ∫ y, p y (a * x + r) • (G y x - c) ∂ν) ∂gaussianReal 0 v =
      ∫ y, ∫ x, (p y (b * x + r) - p y (a * x + r)) • (G y x - c) ∂gaussianReal 0 v ∂ν := by
    have h2 : Integrable (Function.uncurry fun (x : ℝ) (y : Y) =>
        (p y (b * x + r) - p y (a * x + r)) • (G y x - c)) ((gaussianReal 0 v).prod ν) := by
      simpa only [Function.uncurry_def, sub_smul] using! (hJ b).sub (hJ a)
    rw [← integral_integral_swap h2]
    refine integral_congr_ae ?_
    filter_upwards [(hJ b).prod_right_ae, (hJ a).prod_right_ae] with x h3 h4
    rw [← integral_sub h3 h4]
    simp only [sub_smul]
  rw [hsw, ← integral_const_mul, ← integral_mul_const]
  exact norm_integral_le_of_norm_le ((hi.const_mul _).mul_const _) (.of_forall hd)

end ProbabilityTheory
