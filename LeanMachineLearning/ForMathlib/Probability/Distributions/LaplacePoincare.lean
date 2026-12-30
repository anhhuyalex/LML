/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Laplace.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.DensityIntegrationByParts
import LeanMachineLearning.ForMathlib.Probability.Moments.HazardRatePoincare
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Poincaré inequalities for the one-sided and the two-sided exponential law

The exponential law with rate `r` satisfies `Var f ≤ (4 / r²) 𝔼 f' ^ 2`, and the Laplace law with
scale `b` satisfies `Var f ≤ 4 b² 𝔼 f' ^ 2`. In both cases the tail is a constant multiple of the
density, so the inequalities follow from the bound for laws with a hazard rate bounded below.

## Main results

* `ProbabilityTheory.evariance_le_lintegral_deriv_sq_expMeasure`: the exponential law.
* `ProbabilityTheory.evariance_le_lintegral_deriv_sq_laplaceMeasure`: the Laplace law.
* `ProbabilityTheory.integral_mul_generator_expMeasure`,
  `ProbabilityTheory.integral_mul_generator_laplaceMeasure`: the right-hand sides are the Dirichlet
  forms of the diffusions with a constant drift towards the origin.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 2.9(b), (d).
-/

public section

open MeasureTheory Set Filter TauCeti.Probability
open scoped ENNReal Topology

namespace ProbabilityTheory

/-- The tail of the exponential law is its density divided by the rate. -/
private lemma expMeasure_Ici {r : ℝ} (hr : 0 < r) {s : ℝ} (hs : 0 ≤ s) :
    expMeasure r (Ici s) = ENNReal.ofReal r⁻¹ * gammaPDF 1 r s := by
  have := isProbabilityMeasure_expMeasure hr
  have hac : expMeasure r ≪ volume := withDensity_absolutelyContinuous _ _
  have : NullSingletonClass (expMeasure r) := ⟨fun x => hac (measure_singleton x)⟩
  have h1 : (expMeasure r).real (Iic s) = 1 - Real.exp (-(r * s)) := by
    rw [← cdf_eq_real, cdf_expMeasure_eq hr, ite_eq_left hs]
  have h2 : (expMeasure r).real (Ici s) = Real.exp (-(r * s)) := by
    rw [← measureReal_congr Ioi_ae_eq_Ici, ← compl_Iic,
      probReal_compl_eq_one_sub measurableSet_Iic, h1]
    exact sub_sub_cancel _ _
  rw [← ofReal_measureReal, h2, gammaPDF_of_nonneg hs, ← ENNReal.ofReal_mul (inv_pos.2 hr).le]
  congr 1
  simp [hr.ne']

/-- **The Poincaré inequality for the exponential law** with rate `r`:
`Var f ≤ (4 / r²) 𝔼 f' ^ 2` for every function `f` that is continuous on `[0, ∞)` and
differentiable on `(0, ∞)`. -/
theorem evariance_le_lintegral_deriv_sq_expMeasure {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (hd : ∀ x, 0 < x → DifferentiableAt ℝ f x) :
    evariance f (expMeasure r) ≤
      4 * ENNReal.ofReal r⁻¹ ^ 2 * ∫⁻ x, ‖deriv f x‖ₑ ^ 2 ∂expMeasure r := by
  have := isProbabilityMeasure_expMeasure hr
  exact evariance_le_lintegral_deriv_sq_of_tail_le (I := Ici 0) (m := 0) ordConnected_Ici
    ((ae_pos_gammaMeasure 1 r).mono fun x hx => hx.le) self_mem_Ici (measurable_gammaPDF 1 r) le_rfl
    ENNReal.ofReal_ne_top (fun s hs _ => (expMeasure_Ici hr hs).le)
    (fun s hs h => absurd h (not_lt.2 hs)) hf fun s hs h => hd s (lt_of_le_of_ne hs h.symm)

/-- **The Poincaré inequality for the Laplace law** with location `a` and scale `b`:
`Var f ≤ 4 b² 𝔼 f' ^ 2` for every continuous function `f` that is differentiable away from `a`. -/
theorem evariance_le_lintegral_deriv_sq_laplaceMeasure {a b : ℝ} (hb : 0 < b) {f : ℝ → ℝ}
    (hf : Continuous f) (hd : ∀ x ≠ a, DifferentiableAt ℝ f x) :
    evariance f (laplaceMeasure a b) ≤
      4 * ENNReal.ofReal b ^ 2 * ∫⁻ x, ‖deriv f x‖ₑ ^ 2 ∂laplaceMeasure a b := by
  have := isProbabilityMeasure_laplaceMeasure hb a
  have htail {s : ℝ} {t : Set ℝ} (ht : MeasurableSet t)
      (h : ∫ y in t, laplacePDFReal a b y = Real.exp (-|s - a| / b) / 2) :
      laplaceMeasure a b t ≤ ENNReal.ofReal b * laplacePDF a b s := by
    rw [laplaceMeasure_eq_withDensity, withDensity_apply _ ht, laplacePDF_of_pos hb,
      ← ENNReal.ofReal_mul hb.le]
    simp only [laplacePDF_eq_ofReal]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_laplacePDFReal a).integrableOn
      (.of_forall fun y => laplacePDFReal_nonneg a b y), h]
    refine le_of_eq (congrArg _ ?_)
    field_simp
  refine evariance_le_lintegral_deriv_sq_of_tail_le (I := univ) (m := a) ordConnected_univ
    (.of_forall mem_univ) (mem_univ a) (measurable_laplacePDF a b)
    (laplaceMeasure_eq_withDensity a b).ge ENNReal.ofReal_ne_top (fun s _ hs => ?_)
    (fun s _ hs => ?_) hf.continuousOn fun s _ h => hd s h
  · refine htail measurableSet_Ici ?_
    rw [integral_Ici_eq_integral_Ioi, integral_laplacePDFReal_Ioi hb hs.le,
      abs_of_pos (sub_pos.2 hs)]
  · refine htail measurableSet_Iic ?_
    rw [integral_laplacePDFReal_Iic hb hs.le, abs_of_neg (sub_neg.2 hs), neg_neg]

/-- Integration by parts against a multiple of the density `exp (-(r * (x - a)))` on `(a, ∞)`. -/
private lemma integral_Ioi_mul_sub_exp {a r c C : ℝ} (hr : 0 < r) {f h : ℝ → ℝ}
    (hfa : ContinuousWithinAt f (Ioi a) a) (hha : ContinuousWithinAt h (Ioi a) a)
    (hf : ∀ x ∈ Ioi a, DifferentiableAt ℝ f x) (hh : ∀ x ∈ Ioi a, DifferentiableAt ℝ h x)
    (hfC : ∀ x ∈ Ioi a, |f x| ≤ C) (hhC : ∀ x ∈ Ioi a, |h x| ≤ C)
    (hfC' : ∀ x ∈ Ioi a, |deriv f x| ≤ C) (hhC' : ∀ x ∈ Ioi a, |deriv h x| ≤ C) :
    ∫ x in Ioi a, c * Real.exp (-(r * (x - a))) * (f x * (deriv h x - r * h x)) =
      -(c * (f a * h a)) - ∫ x in Ioi a, c * Real.exp (-(r * (x - a))) * (deriv f x * h x) := by
  set p : ℝ → ℝ := fun x => c * Real.exp (-(r * (x - a))) with hpdef
  have hp (x : ℝ) : HasDerivAt p (-r * p x) x := by
    have h1 : HasDerivAt (fun x => -(r * (x - a))) (-(r * 1)) x :=
      (((hasDerivAt_id x).sub_const a).const_mul r).neg
    refine (h1.exp.const_mul c).congr_deriv ?_
    simp only [hpdef]
    ring
  have hpi : IntegrableOn p (Ioi a) := by
    have h1 : IntegrableOn (fun x => c * Real.exp (r * a) * Real.exp (-r * x)) (Ioi a) :=
      (exp_neg_integrableOn_Ioi a hr).const_mul _
    refine h1.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [hpdef]
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  have hp0 : Tendsto p atTop (𝓝 0) := by
    have h1 : Tendsto (fun x => r * (x - a)) atTop atTop :=
      (tendsto_atTop_add_const_right atTop (-a) tendsto_id).const_mul_atTop hr
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul c
  have hL : Tendsto (fun x => f x * (h x * p x)) (𝓝[>] a) (𝓝 (f a * (h a * p a))) :=
    hfa.tendsto.mul (hha.tendsto.mul (hp a).continuousAt.continuousWithinAt.tendsto)
  have key := integral_Ioi_mul_deriv_mul_add_of_abs_le (fun x _ => hp x) hpi (hpi.const_mul (-r))
    hp0 hf hh hfC hhC hfC' hhC' hL
  convert key using 2
  · ext x; ring
  · simp only [hpdef, sub_self, mul_zero, neg_zero, Real.exp_zero]; ring
  · congr 1; ext x; ring

/-- **Integration by parts for the exponential law.** The generator `L g = g'' - r g'` of the
Brownian motion with drift `-r`, reflected at the origin, satisfies
`𝔼 (f L g) = - 𝔼 (f' g')` if `g' 0 = 0`. The statement is for `h = g'` and contains the boundary
term for a general value of `h 0`. -/
theorem integral_mul_generator_expMeasure {r C : ℝ} (hr : 0 < r) {f h : ℝ → ℝ}
    (hf0 : ContinuousWithinAt f (Ioi 0) 0) (hh0 : ContinuousWithinAt h (Ioi 0) 0)
    (hf : ∀ x ∈ Ioi 0, DifferentiableAt ℝ f x) (hh : ∀ x ∈ Ioi 0, DifferentiableAt ℝ h x)
    (hfC : ∀ x ∈ Ioi 0, |f x| ≤ C) (hhC : ∀ x ∈ Ioi 0, |h x| ≤ C)
    (hfC' : ∀ x ∈ Ioi 0, |deriv f x| ≤ C) (hhC' : ∀ x ∈ Ioi 0, |deriv h x| ≤ C) :
    ∫ x, f x * (deriv h x - r * h x) ∂expMeasure r =
      -(r * (f 0 * h 0)) - ∫ x, deriv f x * h x ∂expMeasure r := by
  simpa only [integral_expMeasure_eq_integral_Ioi hr, smul_eq_mul, sub_zero] using
    integral_Ioi_mul_sub_exp (c := r) hr hf0 hh0 hf hh hfC hhC hfC' hhC'

/-- An integral for the Laplace law is a sum of two integrals over half-lines. -/
private lemma integral_laplaceMeasure_eq_add {a b : ℝ} (hb : 0 < b) {F : ℝ → ℝ}
    (hF : Integrable F (laplaceMeasure a b)) :
    ∫ x, F x ∂laplaceMeasure a b =
      (∫ x in Ioi (-a), (2 * b)⁻¹ * Real.exp (-(b⁻¹ * (x - -a))) * F (-x)) +
        ∫ x in Ioi a, (2 * b)⁻¹ * Real.exp (-(b⁻¹ * (x - a))) * F x := by
  have hF' := (integrable_laplaceMeasure_iff a b).1 hF
  have hneg := integral_comp_neg_Ioi (-a) fun x => laplacePDFReal a b x • F x
  rw [neg_neg] at hneg
  rw [integral_laplaceMeasure_eq, ← intervalIntegral.integral_Iic_add_Ioi (b := a)
    hF'.integrableOn hF'.integrableOn, ← hneg]
  congr 1 <;> refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  · rw [laplacePDFReal_of_pos hb, abs_of_neg (by linarith [mem_Ioi.1 hx]), smul_eq_mul]
    ring_nf
  · rw [laplacePDFReal_of_pos hb, abs_of_pos (sub_pos.2 hx), smul_eq_mul]
    ring_nf

private lemma measurable_sign_sub (a : ℝ) :
    Measurable fun x : ℝ => ((SignType.sign (x - a) : SignType) : ℝ) := by
  have hs : (fun x => ((SignType.sign (x - a) : SignType) : ℝ)) =
      fun x => (Ioi a).indicator 1 x - (Iio a).indicator 1 x := by
    ext x
    rcases lt_trichotomy x a with h | h | h <;> simp [h, h.le, sub_neg.2, sub_pos.2]
  rw [hs]
  exact (measurable_one.indicator measurableSet_Ioi).sub
    (measurable_one.indicator measurableSet_Iio)

private lemma integrable_mul_of_abs_le {μ : Measure ℝ} [IsFiniteMeasure μ] {u v : ℝ → ℝ} {C D : ℝ}
    (hu : Measurable u) (hv : Measurable v) (huC : ∀ x, |u x| ≤ C) (hvD : ∀ x, |v x| ≤ D) :
    Integrable (fun x => u x * v x) μ := by
  have hC := (abs_nonneg _).trans (huC 0)
  refine .of_bound (C := C * D) (hu.mul hv).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  gcongr
  exacts [huC x, hvD x]

/-- **Integration by parts for the Laplace law.** The generator
`L g = g'' - b⁻¹ sign (x - a) g'` of the diffusion with a constant drift towards `a` satisfies
`𝔼 (f L g) = - 𝔼 (f' g')`. The statement is for `h = g'`; the boundary terms of the two half-lines
cancel. -/
theorem integral_mul_generator_laplaceMeasure {a b C : ℝ} (hb : 0 < b) {f h : ℝ → ℝ}
    (hfc : Continuous f) (hhc : Continuous h) (hf : ∀ x ≠ a, DifferentiableAt ℝ f x)
    (hh : ∀ x ≠ a, DifferentiableAt ℝ h x) (hfC : ∀ x, |f x| ≤ C) (hhC : ∀ x, |h x| ≤ C)
    (hfC' : ∀ x, |deriv f x| ≤ C) (hhC' : ∀ x, |deriv h x| ≤ C) :
    ∫ x, f x * (deriv h x - b⁻¹ * (SignType.sign (x - a) * h x)) ∂laplaceMeasure a b =
      -∫ x, deriv f x * h x ∂laplaceMeasure a b := by
  have := isProbabilityMeasure_laplaceMeasure hb a
  have hC := (abs_nonneg _).trans (hfC 0)
  have hsign (x : ℝ) : |((SignType.sign (x - a) : SignType) : ℝ)| ≤ 1 := by
    rcases lt_trichotomy (x - a) 0 with h | h | h <;> simp [h]
  have hi1 : Integrable (fun x => f x * (deriv h x - b⁻¹ * (SignType.sign (x - a) * h x)))
      (laplaceMeasure a b) := by
    refine integrable_mul_of_abs_le hfc.measurable ((measurable_deriv h).sub
      (((measurable_sign_sub a).mul hhc.measurable).const_mul _)) hfC fun x =>
      (abs_sub _ _).trans (add_le_add (hhC' x) (?_ : _ ≤ b⁻¹ * (1 * C)))
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hb)]
    gcongr
    exacts [hsign x, hhC x]
  have hi2 : Integrable (fun x => deriv f x * h x) (laplaceMeasure a b) :=
    integrable_mul_of_abs_le (measurable_deriv f) hhc.measurable hfC' hhC
  have hR := integral_Ioi_mul_sub_exp (a := a) (c := (2 * b)⁻¹) (inv_pos.2 hb)
    hfc.continuousWithinAt hhc.continuousWithinAt (fun x hx => hf x (ne_of_gt hx))
    (fun x hx => hh x (ne_of_gt hx)) (fun x _ => hfC x) (fun x _ => hhC x) (fun x _ => hfC' x)
    fun x _ => hhC' x
  have hLd {u : ℝ → ℝ} (hu : ∀ x ≠ a, DifferentiableAt ℝ u x) (x : ℝ) (hx : x ∈ Ioi (-a)) :
      DifferentiableAt ℝ (fun x => u (-x)) x :=
    (hu (-x) (by linarith [mem_Ioi.1 hx] : -x < a).ne).comp x differentiableAt_id.neg
  have hL := integral_Ioi_mul_sub_exp (a := -a) (f := fun x => f (-x)) (h := fun x => h (-x))
    (c := (2 * b)⁻¹) (inv_pos.2 hb)
    (hfc.comp continuous_neg).continuousWithinAt (hhc.comp continuous_neg).continuousWithinAt
    (hLd hf) (hLd hh) (fun x _ => hfC (-x)) (fun x _ => hhC (-x))
    (fun x _ => by simpa [deriv_comp_neg] using hfC' (-x))
    fun x _ => by simpa [deriv_comp_neg] using hhC' (-x)
  have hR1 : ∫ x in Ioi a, (2 * b)⁻¹ * Real.exp (-(b⁻¹ * (x - a))) *
      (f x * (deriv h x - b⁻¹ * (SignType.sign (x - a) * h x))) =
      ∫ x in Ioi a, (2 * b)⁻¹ * Real.exp (-(b⁻¹ * (x - a))) *
        (f x * (deriv h x - b⁻¹ * h x)) :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx => by simp [sign_pos (sub_pos.2 hx)]
  have hL1 : ∫ x in Ioi (-a), (2 * b)⁻¹ * Real.exp (-(b⁻¹ * (x - -a))) *
      (f (-x) * (deriv h (-x) - b⁻¹ * (SignType.sign (-x - a) * h (-x)))) =
      -∫ x in Ioi (-a), (2 * b)⁻¹ * Real.exp (-(b⁻¹ * (x - -a))) *
        (f (-x) * (deriv (fun x => h (-x)) x - b⁻¹ * h (-x))) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp only [deriv_comp_neg, sign_neg (show -x - a < 0 by linarith [mem_Ioi.1 hx]),
      SignType.coe_neg_one]
    ring
  rw [integral_laplaceMeasure_eq_add hb hi1, integral_laplaceMeasure_eq_add hb hi2,
    hR1.trans hR, hL1.trans (congrArg _ hL)]
  simp only [deriv_comp_neg, neg_neg, neg_mul, mul_neg, integral_neg]
  ring

end ProbabilityTheory
