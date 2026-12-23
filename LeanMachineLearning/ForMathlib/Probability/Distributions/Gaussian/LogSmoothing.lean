/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.ParametricIntegral
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
public import LeanMachineLearning.ForMathlib.Analysis.Convex.LogConcaveMarginal
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegralRatio
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IBPPotential
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianAverageRatio
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.MillsRatio

/-!
# The Gaussian log-Laplace smoothing of a potential

For a potential `u ≤ 0` with bounded first two derivatives, `x ↦ log 𝔼 exp u (x + c ξ)`, where `ξ`
is a standard Gaussian, is twice differentiable; its derivative is nonnegative when `u` is
nondecreasing, and its second derivative is nonpositive when `u` is concave (Talagrand,
*Spin Glasses*, Vol. I, Lemma 3.3.10 and Lemma 3.2.3).

## Main declarations

* `ProbabilityTheory.hasDerivAt_integral_mul_exp_comp_add` (any finite measure, `u` bounded
  above) and its Gaussian case
  `ProbabilityTheory.hasDerivAt_integral_mul_exp_comp_add_gaussianReal`: differentiation of
  `x ↦ ∫ f (x + c ξ) exp (u (x + c ξ))`.
* `ProbabilityTheory.integral_id_mul_exp_comp_add_gaussianReal`,
  `ProbabilityTheory.integral_sq_sub_one_mul_exp_comp_add_gaussianReal`: first- and second-order
  Gaussian integration by parts against `exp ∘ u` at `y + c ξ`.
* `ProbabilityTheory.exists_sq_integral_id_mul_exp_comp_div_le`: Lemma 3.3.8 for the
  smoothing, without derivatives of `u`.
* `ProbabilityTheory.hasDerivAt_log_integral_exp_comp_add_gaussianReal`: the first two
  derivatives of the smoothing.
* `ProbabilityTheory.integral_deriv_two_add_sq_mul_exp_div_le_sq`,
  `ProbabilityTheory.integral_deriv_two_add_sq_div_le_integral_sq_div`: the pointwise and
  averaged inequalities behind `r̄ ≤ r` (Lemma 3.2.3).
* `ProbabilityTheory.integrable_exp_comp_add_gaussianReal`,
  `ProbabilityTheory.integrable_mul_exp_comp_add_gaussianReal_of_abs_deriv_le`: integrability
  for `u ≤ 0`, or for `u` with bounded derivative.
* `ProbabilityTheory.measurable_integral_mul_exp_comp_add_gaussianReal`,
  `ProbabilityTheory.abs_integral_mul_exp_comp_add_div_le`: measurability and bounds for the
  ratios `A / Z`, `K / Z`; `ProbabilityTheory.norm_inv_smul_integral_exp_smul_comp_add_le` is the
  bound for observables valued in a normed space.
* `ProbabilityTheory.exists_sq_mul_integral_deriv_mul_exp_div_le`: Lemma 3.3.8 for the smoothing,
  `(c A / Z)² ≤ (max ((τ - y) / c) 0)² + L`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {u : ℝ → ℝ}

/-- For `u` bounded above and bounded `f`, `ξ ↦ f (y + c ξ) e^{u (y + c ξ)}` is integrable. -/
theorem integrable_mul_exp_comp_add_gaussianReal (hu : Measurable u) {U : ℝ} (hU : ∀ x, u x ≤ U)
    {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) (y c : ℝ) :
    Integrable (fun ξ => f (y + c * ξ) * Real.exp (u (y + c * ξ))) (gaussianReal 0 1) := by
  have haff : Measurable fun ξ : ℝ => y + c * ξ := by fun_prop
  refine Integrable.of_bound ((hf.comp haff).mul (hu.comp haff).exp).aestronglyMeasurable
    (B * Real.exp U) (ae_of_all _ fun ξ => ?_)
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
  exact mul_le_mul (hB _) (Real.exp_le_exp.2 (hU _)) (Real.exp_pos _).le
    ((abs_nonneg _).trans (hB (y + c * ξ)))

/-- For `u` bounded above, the weight `ξ ↦ e^{u (y + c ξ)}` is integrable. -/
theorem integrable_exp_comp_add_gaussianReal (hu : Measurable u) {U : ℝ} (hU : ∀ x, u x ≤ U)
    (y c : ℝ) : Integrable (fun ξ => Real.exp (u (y + c * ξ))) (gaussianReal 0 1) := by
  simpa only [one_mul] using integrable_mul_exp_comp_add_gaussianReal hu hU
    (f := fun _ => 1) measurable_const (B := 1) (fun _ => by simp) y c

/-- For `u` bounded above, the normalisation `𝔼 e^{u (y + c ξ)}` is positive. -/
theorem integral_exp_comp_add_gaussianReal_pos (hu : Measurable u) {U : ℝ} (hU : ∀ x, u x ≤ U)
    (y c : ℝ) : 0 < ∫ ξ, Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1) :=
  integral_exp_pos (integrable_exp_comp_add_gaussianReal hu hU y c)

/-- For `u` with bounded derivative, `g ξ e^{u (y + c ξ)}` is integrable when `g` grows at most
like a power of `|ξ|`. No upper bound on `u` is needed. -/
theorem integrable_mul_exp_comp_add_gaussianReal_of_abs_deriv_le (hu : Differentiable ℝ u)
    {D : ℝ} (hD : ∀ x, |deriv u x| ≤ D) {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} {k : ℕ}
    (hgb : ∀ ξ, |g ξ| ≤ C * |ξ| ^ k) (y c : ℝ) :
    Integrable (fun ξ => g ξ * Real.exp (u (y + c * ξ))) (gaussianReal 0 1) := by
  have hC : 0 ≤ C * 1 := by
    simpa using (abs_nonneg _).trans (hgb 1)
  rw [mul_one] at hC
  have haff : Measurable fun ξ : ℝ => y + c * ξ := by fun_prop
  have hum : Measurable u := hu.continuous.measurable
  refine ((integrable_exp_mul_abs_gaussianReal (m := 0) (v := 1) (k + D * |c|)).const_mul
    (C * Real.exp (u y))).mono' (hg.mul (hum.comp haff).exp).aestronglyMeasurable
    (ae_of_all _ fun ξ => ?_)
  have hlip : u (y + c * ξ) ≤ u y + D * |c| * |ξ| := by
    have h := convex_univ.norm_image_sub_le_of_norm_deriv_le (fun x _ => hu x)
      (fun x _ => by simpa only [Real.norm_eq_abs] using hD x) (mem_univ y)
      (mem_univ (y + c * ξ))
    rw [add_sub_cancel_left, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, ← mul_assoc] at h
    linarith [le_abs_self (u (y + c * ξ) - u y)]
  have hpow : |ξ| ^ k ≤ Real.exp (k * |ξ|) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [Real.add_one_le_exp |ξ|]) k
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul ((hgb ξ).trans (mul_le_mul_of_nonneg_left hpow hC))
    (Real.exp_le_exp.2 hlip) (Real.exp_pos _).le (by positivity)).trans_eq ?_
  rw [add_mul, Real.exp_add, Real.exp_add]
  ring

/-- The weighted average `(𝔼 e^{u})⁻¹ • 𝔼 [e^{u} • f]` at `y + c ξ` is bounded in norm by any
bound of `‖f‖`, for any measure; `f` is valued in any real normed space. No integrability is
needed: if the weight is not integrable, the average is `0`. -/
theorem norm_inv_smul_integral_exp_smul_comp_add_le {μ : Measure ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B)
    {y c : ℝ} :
    ‖(∫ ξ, Real.exp (u (y + c * ξ)) ∂μ)⁻¹ • ∫ ξ, Real.exp (u (y + c * ξ)) • f (y + c * ξ) ∂μ‖ ≤
      B :=
  norm_inv_integral_smul_integral_smul_le (ae_of_all _ fun _ => (Real.exp_pos _).le)
    ((norm_nonneg _).trans (hB 0)) (ae_of_all _ fun _ => hB _)

/-- The ratio `𝔼 [f e^{u}] / 𝔼 e^{u}` at `y + c ξ` is bounded by any bound of `|f|`, for any
measure and without integrability. -/
theorem abs_integral_mul_exp_comp_add_div_le {μ : Measure ℝ} {f : ℝ → ℝ} {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) {y c : ℝ} :
    |(∫ ξ, f (y + c * ξ) * Real.exp (u (y + c * ξ)) ∂μ) /
      ∫ ξ, Real.exp (u (y + c * ξ)) ∂μ| ≤ B := by
  have h := norm_inv_smul_integral_exp_smul_comp_add_le (μ := μ) (u := u) (y := y) (c := c)
    (f := f) fun x => (Real.norm_eq_abs _).trans_le (hB x)
  simp only [smul_eq_mul, Real.norm_eq_abs] at h
  simpa only [div_eq_inv_mul, mul_comm (f _)] using h

/-- Measurability in `ω` of `∫ f (a ω + c ξ) e^{u (a ω + c ξ)}`. -/
theorem measurable_integral_mul_exp_comp_add_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    (hu : Measurable u) {f : ℝ → ℝ} (hf : Measurable f) {a : Ω → ℝ} (ha : Measurable a)
    (c : ℝ) : Measurable fun ω =>
      ∫ ξ, f (a ω + c * ξ) * Real.exp (u (a ω + c * ξ)) ∂(gaussianReal 0 1) := by
  have hshift : Measurable fun p : Ω × ℝ => a p.1 + c * p.2 :=
    (ha.comp measurable_fst).add (measurable_snd.const_mul c)
  exact (((hf.comp hshift).mul (hu.comp hshift).exp).stronglyMeasurable.integral_prod_right'
    (ν := gaussianReal 0 1)).measurable

/-- Measurability in `ω` of the ratio `𝔼 [f e^{u}] / 𝔼 e^{u}` at `a ω + c ξ`. With
`abs_integral_mul_exp_comp_add_div_le` this gives a bounded measurable function of `ω`. -/
theorem measurable_integral_mul_exp_comp_add_div {Ω : Type*} [MeasurableSpace Ω]
    (hu : Measurable u) {f : ℝ → ℝ} (hf : Measurable f) {a : Ω → ℝ} (ha : Measurable a)
    (c : ℝ) : Measurable fun ω =>
      (∫ ξ, f (a ω + c * ξ) * Real.exp (u (a ω + c * ξ)) ∂(gaussianReal 0 1)) /
        ∫ ξ, Real.exp (u (a ω + c * ξ)) ∂(gaussianReal 0 1) := by
  refine (measurable_integral_mul_exp_comp_add_gaussianReal hu hf ha c).div ?_
  simpa only [one_mul] using
    measurable_integral_mul_exp_comp_add_gaussianReal hu (f := fun _ => 1) measurable_const ha c

/-- A bounded observable valued in a real normed space, averaged with the translated Boltzmann
weight, belongs to every `Lᵖ` of the finite measure on the shifts. -/
theorem memLp_inv_smul_integral_exp_smul_comp_add_of_norm_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ → ℝ} {f : ℝ → F} (hu : Measurable u) (hf : StronglyMeasurable f)
    {a : Ω → ℝ} (ha : Measurable a) (c : ℝ) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) (p : ℝ≥0∞) :
    MemLp (fun ω => (∫ ξ, Real.exp (u (a ω + c * ξ)) ∂gaussianReal 0 1)⁻¹ •
      ∫ ξ, Real.exp (u (a ω + c * ξ)) • f (a ω + c * ξ) ∂gaussianReal 0 1) p μ := by
  have hshift : Measurable (fun p : Ω × ℝ => a p.1 + c * p.2) :=
    (ha.comp measurable_fst).add (measurable_snd.const_mul c)
  have hZ : StronglyMeasurable fun ω => ∫ ξ, Real.exp (u (a ω + c * ξ)) ∂gaussianReal 0 1 :=
    ((hu.comp hshift).exp.stronglyMeasurable).integral_prod_right' (f := fun p : Ω × ℝ =>
      Real.exp (u (a p.1 + c * p.2)))
  have hN : StronglyMeasurable
      fun ω => ∫ ξ, Real.exp (u (a ω + c * ξ)) • f (a ω + c * ξ) ∂gaussianReal 0 1 :=
    ((hu.comp hshift).exp.stronglyMeasurable.smul (hf.comp_measurable hshift)).integral_prod_right'
      (f := fun p : Ω × ℝ => Real.exp (u (a p.1 + c * p.2)) • f (a p.1 + c * p.2))
  exact MemLp.of_bound (hZ.measurable.inv.stronglyMeasurable.smul hN).aestronglyMeasurable B
    (ae_of_all _ fun ω => norm_inv_smul_integral_exp_smul_comp_add_le hB)

/-- A bounded observable averaged with the translated Boltzmann weight belongs to every
`Lᵖ` of the finite measure on the shifts. -/
theorem memLp_integral_mul_exp_comp_add_div_of_abs_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {u f : ℝ → ℝ} (hu : Measurable u) (hf : Measurable f)
    {a : Ω → ℝ} (ha : Measurable a) (c : ℝ) {B : ℝ} (hB : ∀ x, |f x| ≤ B) (p : ℝ≥0∞) :
    MemLp (fun ω => (∫ ξ, f (a ω + c * ξ) * Real.exp (u (a ω + c * ξ)) ∂gaussianReal 0 1) /
      ∫ ξ, Real.exp (u (a ω + c * ξ)) ∂gaussianReal 0 1) p μ := by
  have hm := memLp_inv_smul_integral_exp_smul_comp_add_of_norm_le (μ := μ) hu hf.stronglyMeasurable
    ha c (fun x => (Real.norm_eq_abs _).trans_le (hB x)) p
  simpa only [smul_eq_mul, div_eq_inv_mul, mul_comm (f _)] using hm

/-- Bounds `|u'| ≤ D` and `|u''| ≤ D₂` bound `u'' + u'²`. -/
theorem abs_deriv_deriv_add_sq_deriv_le {D D₂ : ℝ} (hD : ∀ x, |deriv u x| ≤ D)
    (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂) (x : ℝ) :
    |deriv (deriv u) x + deriv u x ^ 2| ≤ D₂ + D ^ 2 := by
  refine (abs_add_le _ _).trans (add_le_add (hD₂ _) ?_)
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hD _) 2

/-- Gaussian integration by parts against `exp ∘ u` at an affine argument: for `u` with bounded
derivative, `𝔼 [ξ e^{u (y + c ξ)}] = c 𝔼 [u' (y + c ξ) e^{u (y + c ξ)}]`. -/
theorem integral_id_mul_exp_comp_add_gaussianReal (hu : Differentiable ℝ u) {D : ℝ}
    (hD : ∀ x, |deriv u x| ≤ D) (y c : ℝ) :
    ∫ ξ, ξ * Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1) =
      c * ∫ ξ, deriv u (y + c * ξ) * Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1) := by
  have hd : ∀ ξ, HasDerivAt (fun ξ => Real.exp (u (y + c * ξ)))
      (c * (deriv u (y + c * ξ) * Real.exp (u (y + c * ξ)))) ξ := fun ξ => by
    have h1 : HasDerivAt (fun ξ => y + c * ξ) c ξ := by
      simpa using ((hasDerivAt_id ξ).const_mul c).const_add y
    refine (((hu _).hasDerivAt.comp ξ h1).exp).congr_deriv ?_
    simp only [Function.comp_apply]
    ring
  have h1 := integrable_mul_exp_comp_add_gaussianReal_of_abs_deriv_le hu hD measurable_id
    (C := 1) (k := 1) (fun _ => by simp) y c
  have hK1 := integrable_mul_exp_comp_add_gaussianReal_of_abs_deriv_le hu hD
    (g := fun ξ => deriv u (y + c * ξ)) ((measurable_deriv u).comp (by fun_prop)) (C := D) (k := 0)
    (fun ξ => by simpa using hD (y + c * ξ)) y c
  have h2 := integral_id_smul_gaussianReal_eq 1 hd h1 (hK1.const_mul c)
  simp only [smul_eq_mul, NNReal.coe_one, one_mul] at h2
  rw [h2, integral_const_mul]

/-- Second-order Gaussian integration by parts against `exp ∘ u` at an affine argument: for `u`
with bounded first two derivatives,
`𝔼 [(ξ² - 1) e^{u (y + c ξ)}] = c² 𝔼 [(u'' + u'²) (y + c ξ) e^{u (y + c ξ)}]`. -/
theorem integral_sq_sub_one_mul_exp_comp_add_gaussianReal (hu : Differentiable ℝ u)
    (hu2 : Differentiable ℝ (deriv u)) {D D₂ : ℝ} (hD : ∀ x, |deriv u x| ≤ D)
    (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂) (y c : ℝ) :
    ∫ ξ, (ξ ^ 2 - 1) * Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1) =
      c ^ 2 * ∫ ξ, (deriv (deriv u) (y + c * ξ) + deriv u (y + c * ξ) ^ 2) *
        Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1) := by
  have hu1m : Measurable fun ξ => deriv u (y + c * ξ) := (measurable_deriv u).comp (by fun_prop)
  have h0 : Integrable (fun ξ => Real.exp (u (y + c * ξ))) (gaussianReal 0 1) := by
    simpa only [one_mul] using integrable_mul_exp_comp_add_gaussianReal_of_abs_deriv_le hu hD
      (g := fun _ => 1) measurable_const (C := 1) (k := 0) (fun _ => by simp) y c
  have hxx : Integrable (fun ξ => ξ * (ξ * Real.exp (u (y + c * ξ)))) (gaussianReal 0 1) := by
    simpa only [mul_assoc] using integrable_mul_exp_comp_add_gaussianReal_of_abs_deriv_le hu hD
      (g := fun ξ => ξ * ξ) (measurable_id.mul measurable_id) (C := 1) (k := 2)
      (fun ξ => by simp [abs_mul, sq]) y c
  have hxK1 : Integrable (fun ξ => ξ * (deriv u (y + c * ξ) * Real.exp (u (y + c * ξ))))
      (gaussianReal 0 1) := by
    simpa only [mul_assoc] using integrable_mul_exp_comp_add_gaussianReal_of_abs_deriv_le hu hD
      (g := fun ξ => ξ * deriv u (y + c * ξ)) (measurable_id.mul hu1m) (C := D) (k := 1)
      (fun ξ => by
        rw [abs_mul, pow_one, mul_comm D]
        exact mul_le_mul_of_nonneg_left (hD _) (abs_nonneg _)) y c
  have hK2 := integrable_mul_exp_comp_add_gaussianReal_of_abs_deriv_le hu hD
    (g := fun ξ => deriv (deriv u) (y + c * ξ) + deriv u (y + c * ξ) ^ 2)
    (((measurable_deriv (deriv u)).comp (by fun_prop)).add (hu1m.pow_const 2))
    (C := D₂ + D ^ 2) (k := 0)
    (fun ξ => by simpa using abs_deriv_deriv_add_sq_deriv_le hD hD₂ (y + c * ξ)) y c
  have hd : ∀ ξ, HasDerivAt (fun ξ => ξ * Real.exp (u (y + c * ξ)))
      (Real.exp (u (y + c * ξ)) + c * (ξ * (deriv u (y + c * ξ) * Real.exp (u (y + c * ξ)))))
      ξ := fun ξ => by
    have h1 : HasDerivAt (fun ξ => y + c * ξ) c ξ := by
      simpa using ((hasDerivAt_id ξ).const_mul c).const_add y
    refine ((hasDerivAt_id ξ).mul (((hu _).hasDerivAt.comp ξ h1).exp)).congr_deriv ?_
    simp only [Function.comp_apply, id_eq]
    ring
  have h := integral_id_smul_gaussianReal_eq 1 hd hxx (h0.add (hxK1.const_mul c))
  simp only [smul_eq_mul] at h
  rw [NNReal.coe_one, one_mul, integral_add h0 (hxK1.const_mul c), integral_const_mul,
    integral_id_mul_deriv_u_mul_exp_affine_gaussianReal_of_integrable 1
      (fun x => (hu x).hasDerivAt) (fun x => (hu2 x).hasDerivAt) y c hxK1 hK2,
    NNReal.coe_one, one_mul] at h
  have hsub : ∫ ξ, (ξ ^ 2 - 1) * Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1) =
      (∫ ξ, ξ * (ξ * Real.exp (u (y + c * ξ))) ∂(gaussianReal 0 1)) -
        ∫ ξ, Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1) := by
    rw [← integral_sub hxx h0]
    exact integral_congr_ae (ae_of_all _ fun ξ => by ring)
  rw [hsub, h]
  ring

/-- Differentiation under the integral against any finite measure `μ`: if `u ≤ U` and `f` are
differentiable with `|u'| ≤ D`, `|f| ≤ B`, `|f'| ≤ B'`, then
`d/dx ∫ f (x + c ξ) e^{u (x + c ξ)} dμ = ∫ (f' + f u') (x + c ξ) e^{u (x + c ξ)} dμ`. -/
theorem hasDerivAt_integral_mul_exp_comp_add {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hu : Differentiable ℝ u) {U : ℝ} (hu0 : ∀ x, u x ≤ U) {D : ℝ} (hD : ∀ x, |deriv u x| ≤ D)
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) {B B' : ℝ} (hB : ∀ x, |f x| ≤ B)
    (hB' : ∀ x, |deriv f x| ≤ B') (c x : ℝ) :
    HasDerivAt (fun x => ∫ ξ, f (x + c * ξ) * Real.exp (u (x + c * ξ)) ∂μ)
      (∫ ξ, (deriv f (x + c * ξ) + f (x + c * ξ) * deriv u (x + c * ξ)) *
        Real.exp (u (x + c * ξ)) ∂μ) x := by
  have hum : Measurable u := hu.continuous.measurable
  have hfm : Measurable f := hf.continuous.measurable
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have haff : ∀ y : ℝ, Measurable fun ξ : ℝ => y + c * ξ := fun y => by fun_prop
  have hexp : ∀ y, Real.exp (u y) ≤ Real.exp U := fun y => Real.exp_le_exp.2 (hu0 y)
  have hmeas : ∀ y, AEStronglyMeasurable (fun ξ => f (y + c * ξ) * Real.exp (u (y + c * ξ)))
      μ := fun y =>
    ((hfm.comp (haff y)).mul (hum.comp (haff y)).exp).aestronglyMeasurable
  have hint : Integrable (fun ξ => f (x + c * ξ) * Real.exp (u (x + c * ξ))) μ :=
    Integrable.of_bound (hmeas x) (B * Real.exp U) (ae_of_all _ fun ξ => by
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
      exact mul_le_mul (hB _) (hexp _) (Real.exp_pos _).le hB0)
  have hd : ∀ y ξ : ℝ, HasDerivAt (fun y => f (y + c * ξ) * Real.exp (u (y + c * ξ)))
      ((deriv f (y + c * ξ) + f (y + c * ξ) * deriv u (y + c * ξ)) *
        Real.exp (u (y + c * ξ))) y := fun y ξ => by
    have h1 := (hf (y + c * ξ)).hasDerivAt.comp_add_const y (c * ξ)
    have h2 := ((hu (y + c * ξ)).hasDerivAt.comp_add_const y (c * ξ)).exp
    refine (h1.mul h2).congr_deriv ?_
    ring
  refine hasDerivAt_integral_of_norm_deriv_le_const (μ := μ)
    (F := fun y ξ => f (y + c * ξ) * Real.exp (u (y + c * ξ))) ((B' + B * D) * Real.exp U) hmeas
    hint (ae_of_all _ fun ξ y => ?_) (ae_of_all _ fun ξ y => hd y ξ)
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
  refine mul_le_mul ((abs_add_le _ _).trans (add_le_add (hB' _) ?_)) (hexp _)
    (Real.exp_pos _).le ((abs_nonneg _).trans (hB' 0) |>.trans (le_add_of_nonneg_right
      (mul_nonneg hB0 ((abs_nonneg _).trans (hD 0)))))
  exact abs_mul_le_mul_of_abs_le (hB _) (hD _)

/-- Differentiation under the Gaussian integral: if `u ≤ 0` and `f` are differentiable with
`|u'| ≤ D`, `|f| ≤ B`, `|f'| ≤ B'`, then
`d/dx ∫ f (x + c ξ) e^{u (x + c ξ)} = ∫ (f' + f u') (x + c ξ) e^{u (x + c ξ)}`. The case
`μ = γ`, `U = 0` of `hasDerivAt_integral_mul_exp_comp_add`. -/
theorem hasDerivAt_integral_mul_exp_comp_add_gaussianReal (hu : Differentiable ℝ u)
    (hu0 : ∀ x, u x ≤ 0) {D : ℝ} (hD : ∀ x, |deriv u x| ≤ D) {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) {B B' : ℝ} (hB : ∀ x, |f x| ≤ B) (hB' : ∀ x, |deriv f x| ≤ B')
    (c x : ℝ) :
    HasDerivAt (fun x => ∫ ξ, f (x + c * ξ) * Real.exp (u (x + c * ξ)) ∂(gaussianReal 0 1))
      (∫ ξ, (deriv f (x + c * ξ) + f (x + c * ξ) * deriv u (x + c * ξ)) *
        Real.exp (u (x + c * ξ)) ∂(gaussianReal 0 1)) x :=
  hasDerivAt_integral_mul_exp_comp_add hu hu0 hD hf hB hB' c x


/-- A monotone potential remains monotone after taking the logarithm of its averaged exponential
at a translated argument. The shift can have any law. -/
theorem _root_.Monotone.log_integral_exp_add {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {u : ℝ → ℝ} (hu : Monotone u) {Z : Ω → ℝ}
    (hi : ∀ x, Integrable (fun z => Real.exp (u (x + Z z))) μ) :
    Monotone (fun x => Real.log (∫ z, Real.exp (u (x + Z z)) ∂μ)) := by
  intro x y hxy
  by_cases hμ : μ = 0
  · simp [hμ]
  have : NeZero μ := ⟨hμ⟩
  exact Real.log_le_log (integral_exp_pos (hi x))
    (integral_mono (hi x) (hi y) fun z => Real.exp_le_exp.mpr (hu (by gcongr)))

/-- **Talagrand, Lemma 3.3.10:** the first two derivatives of `v x = log 𝔼 e^{u (x + c ξ)}` are
`v' = A / Z` and `v'' = K / Z - (A / Z)²`, where `Z = 𝔼 e^{u}`, `A = 𝔼 u' e^{u}` and
`K = 𝔼 (u'' + u'²) e^{u}`. -/
theorem hasDerivAt_log_integral_exp_comp_add_gaussianReal (hu : Differentiable ℝ u)
    (hu' : Differentiable ℝ (deriv u)) (hu0 : ∀ x, u x ≤ 0) {D D₂ : ℝ}
    (hD : ∀ x, |deriv u x| ≤ D) (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂) (c x : ℝ) :
    let Z : ℝ → ℝ := fun y => ∫ ξ, Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1)
    let A : ℝ → ℝ := fun y =>
      ∫ ξ, deriv u (y + c * ξ) * Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1)
    let K : ℝ → ℝ := fun y => ∫ ξ, (deriv (deriv u) (y + c * ξ) + deriv u (y + c * ξ) ^ 2) *
      Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1)
    0 < Z x ∧ HasDerivAt (fun y => Real.log (Z y)) (A x / Z x) x ∧
      HasDerivAt (fun y => A y / Z y) (K x / Z x - (A x / Z x) ^ 2) x := by
  intro Z A K
  let f : ℕ → ℝ → ℝ
    | 0 => fun x => Real.exp (u x)
    | 1 => fun x => deriv u x * Real.exp (u x)
    | _ => fun x => (deriv (deriv u) x + deriv u x ^ 2) * Real.exp (u x)
  have key {a b : ℝ} (x : ℝ) (hab : |a| ≤ b) : |a * Real.exp (u x)| ≤ b * Real.exp (u x) := by
    rw [abs_mul, Real.abs_exp]
    exact mul_le_mul_of_nonneg_right hab (Real.exp_pos _).le
  have hf : IsLogBoundedDerivSeq 2 f 1 (max 1 (max D (D₂ + D ^ 2))) := by
    refine ⟨fun j hj x => ?_, fun x => Real.exp_pos _, fun x => Real.exp_le_one_iff.2 (hu0 x),
      fun j hj x => ?_⟩ <;> interval_cases j
    · exact (hu x).hasDerivAt.exp.congr_deriv (mul_comm _ _)
    · exact ((hu' x).hasDerivAt.mul (hu x).hasDerivAt.exp).congr_deriv (by simp only [f]; ring)
    · exact (abs_of_pos (Real.exp_pos _)).trans_le
        (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _))
    · exact key x ((hD x).trans ((le_max_left _ _).trans (le_max_right _ _)))
    · exact key x ((abs_deriv_deriv_add_sq_deriv_le hD hD₂ x).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
  have h1 := hf.hasDerivAt_ratio (j := 1) one_lt_two c x
  rw [funext (gaussianAverageRatio_def f 1 c), gaussianAverageRatio_def] at h1
  have h2 := hf.hasDerivAt_log c x
  rw [gaussianAverageRatio_def] at h2
  exact ⟨hf.integral_pos c x, h2, h1.congr_deriv (congrArg _ (pow_two _).symm)⟩

/-- **The pointwise form of `r̄ ≤ r`** (Talagrand, Lemma 3.2.3): for concave `u` with
bounded first two derivatives and all `a, c`,
`𝔼[(u'' + u'²)(θ) e^{u θ}] / 𝔼 e^{u θ} ≤ (𝔼[u' θ e^{u θ}] / 𝔼 e^{u θ})²`, where `θ = a + c ξ` and
`ξ` is a standard Gaussian. The case `c = 0` is included, and no upper bound on `u` is
needed. -/
theorem integral_deriv_two_add_sq_mul_exp_div_le_sq {u : ℝ → ℝ} (hu : ConcaveOn ℝ univ u)
    (hu1 : Differentiable ℝ u) (hu2 : Differentiable ℝ (deriv u)) {D D₂ : ℝ}
    (hD : ∀ x, |deriv u x| ≤ D) (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂) (a c : ℝ) :
    (∫ ξ, (deriv (deriv u) (a + c * ξ) + deriv u (a + c * ξ) ^ 2) *
          Real.exp (u (a + c * ξ)) ∂(gaussianReal 0 1)) /
        (∫ ξ, Real.exp (u (a + c * ξ)) ∂(gaussianReal 0 1)) ≤
      ((∫ ξ, deriv u (a + c * ξ) * Real.exp (u (a + c * ξ)) ∂(gaussianReal 0 1)) /
        ∫ ξ, Real.exp (u (a + c * ξ)) ∂(gaussianReal 0 1)) ^ 2 := by
  rcases eq_or_ne c 0 with rfl | hc
  · have h2 : deriv (deriv u) a ≤ 0 := by
      have hanti : Antitone (deriv u) := fun x y hxy =>
        hu.antitoneOn_deriv (fun z _ => hu1 z) (mem_univ x) (mem_univ y) hxy
      exact hanti.deriv_nonpos
    simp only [zero_mul, add_zero, integral_const, probReal_univ, one_smul]
    rw [mul_div_cancel_right₀ _ (Real.exp_pos _).ne',
      mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
    linarith
  have haff : ∀ x : ℝ, HasDerivAt (fun x => a + c * x) c x := fun x => by
    simpa using ((hasDerivAt_id x).const_mul c).const_add a
  set v : ℝ → ℝ := fun x => u (a + c * x) with hv
  have hvd : Differentiable ℝ v := fun x => ((hu1 _).hasDerivAt.comp x (haff x)).differentiableAt
  have hvc : ConcaveOn ℝ univ v := by
    refine ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
    have h := hu.2 (mem_univ (a + c * x)) (mem_univ (a + c * y)) hs ht hst
    have e : a + c * (s • x + t • y) = s • (a + c * x) + t • (a + c * y) := by
      simp only [smul_eq_mul]
      linear_combination (-a) * hst
    simp only [hv, e]
    exact h
  have hint : ∀ {g : ℝ → ℝ}, Measurable g → ∀ {C : ℝ} {k : ℕ}, (∀ ξ, |g ξ| ≤ C * |ξ| ^ k) →
      Integrable (fun x => g x * Real.exp (v x)) (gaussianReal 0 1) := fun hg _ _ hgb =>
    integrable_mul_exp_comp_add_gaussianReal_of_abs_deriv_le hu1 hD hg hgb a c
  have h0 : Integrable (fun x => Real.exp (v x)) (gaussianReal 0 1) := by
    simpa only [one_mul] using hint (g := fun _ => 1) measurable_const (C := 1) (k := 0)
      (fun _ => by simp)
  have h1 : Integrable (fun x => x * Real.exp (v x)) (gaussianReal 0 1) :=
    hint measurable_id (C := 1) (k := 1) fun _ => by simp
  have h2 : Integrable (fun x => x ^ 2 * Real.exp (v x)) (gaussianReal 0 1) :=
    hint (measurable_id.pow_const 2) (C := 1) (k := 2) fun _ => by simp
  obtain ⟨x₀, -, -, hle⟩ := exists_integral_sub_sq_mul_exp_le_gaussianReal hvd hvc
  -- the two Gaussian integrations by parts
  have hIBP1 : ∫ x, x * Real.exp (v x) ∂(gaussianReal 0 1) =
      c * ∫ x, deriv u (a + c * x) * Real.exp (v x) ∂(gaussianReal 0 1) :=
    integral_id_mul_exp_comp_add_gaussianReal hu1 hD a c
  have hIBP2 : ∫ x, x ^ 2 * Real.exp (v x) ∂(gaussianReal 0 1) =
      (∫ x, Real.exp (v x) ∂(gaussianReal 0 1)) +
        c ^ 2 * ∫ x, (deriv (deriv u) (a + c * x) + deriv u (a + c * x) ^ 2) * Real.exp (v x)
          ∂(gaussianReal 0 1) := by
    have e : ∫ x, x ^ 2 * Real.exp (v x) ∂(gaussianReal 0 1) =
        (∫ x, Real.exp (v x) ∂(gaussianReal 0 1)) +
          ∫ x, (x ^ 2 - 1) * Real.exp (u (a + c * x)) ∂(gaussianReal 0 1) := by
      rw [← integral_add h0 ((h2.sub h0).congr (ae_of_all _ fun x => by
        simp only [Pi.sub_apply, hv]
        ring))]
      exact integral_congr_ae (ae_of_all _ fun x => by simp only [hv]; ring)
    rw [e, integral_sq_sub_one_mul_exp_comp_add_gaussianReal hu1 hu2 hD hD₂ a c]
  set Z := ∫ x, Real.exp (v x) ∂(gaussianReal 0 1) with hZ
  set K1 := ∫ x, deriv u (a + c * x) * Real.exp (v x) ∂(gaussianReal 0 1) with hK1d
  set K2 := ∫ x, (deriv (deriv u) (a + c * x) + deriv u (a + c * x) ^ 2) * Real.exp (v x)
    ∂(gaussianReal 0 1) with hK2d
  have hZ0 : 0 < Z := integral_exp_pos h0
  have hexpand : ∫ x, (x - x₀) ^ 2 * Real.exp (v x) ∂(gaussianReal 0 1) =
      (Z + c ^ 2 * K2) - 2 * x₀ * (c * K1) + x₀ ^ 2 * Z := by
    have e : (fun x => (x - x₀) ^ 2 * Real.exp (v x)) = fun x =>
        x ^ 2 * Real.exp (v x) - 2 * x₀ * (x * Real.exp (v x)) + x₀ ^ 2 * Real.exp (v x) := by
      funext x; ring
    have hi : Integrable (fun x => x ^ 2 * Real.exp (v x) -
        2 * x₀ * (x * Real.exp (v x))) (gaussianReal 0 1) := h2.sub (h1.const_mul _)
    rw [e, integral_add hi (h0.const_mul _), integral_sub h2 (h1.const_mul _),
      integral_const_mul, integral_const_mul, hIBP2, hIBP1]
  have hkey : c ^ 2 * (K2 * Z - K1 ^ 2) ≤ 0 := by
    rw [hexpand] at hle
    nlinarith [sq_nonneg (x₀ * Z - c * K1), hZ0]
  have h3 : K2 * Z ≤ K1 ^ 2 := by
    have hc2 : 0 < c ^ 2 := by positivity
    have := nonpos_of_mul_nonpos_right hkey hc2
    linarith
  rw [div_pow, div_le_div_iff₀ hZ0 (pow_pos hZ0 2)]
  nlinarith [mul_le_mul_of_nonneg_right h3 hZ0.le]

/-- **The averaged form of `r̄ ≤ r`** (Talagrand, Lemma 3.2.3): for concave `u` with bounded
first two derivatives and any measurable shift `a` on a finite measure space,
`∫ K (a ω) / Z (a ω) ≤ ∫ (A (a ω) / Z (a ω))²`, in the notation of
`hasDerivAt_log_integral_exp_comp_add_gaussianReal`. Both integrands are integrable. -/
theorem integral_deriv_two_add_sq_div_le_integral_sq_div {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hu : ConcaveOn ℝ univ u)
    (hu1 : Differentiable ℝ u) (hu2 : Differentiable ℝ (deriv u)) {D D₂ : ℝ}
    (hD : ∀ x, |deriv u x| ≤ D) (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂) {a : Ω → ℝ}
    (ha : Measurable a) (c : ℝ) :
    ∫ ω, (∫ ξ, (deriv (deriv u) (a ω + c * ξ) + deriv u (a ω + c * ξ) ^ 2) *
          Real.exp (u (a ω + c * ξ)) ∂(gaussianReal 0 1)) /
        (∫ ξ, Real.exp (u (a ω + c * ξ)) ∂(gaussianReal 0 1)) ∂μ ≤
      ∫ ω, ((∫ ξ, deriv u (a ω + c * ξ) * Real.exp (u (a ω + c * ξ)) ∂(gaussianReal 0 1)) /
        ∫ ξ, Real.exp (u (a ω + c * ξ)) ∂(gaussianReal 0 1)) ^ 2 ∂μ := by
  have hum : Measurable u := hu1.continuous.measurable
  have hKm := memLp_integral_mul_exp_comp_add_div_of_abs_le (μ := μ) hum
    ((measurable_deriv (deriv u)).add ((measurable_deriv u).pow_const 2)) ha c
    (abs_deriv_deriv_add_sq_deriv_le hD hD₂) 1
  have hAm := memLp_integral_mul_exp_comp_add_div_of_abs_le (μ := μ) hum (measurable_deriv u) ha c
    hD 2
  exact integral_mono (hKm.integrable le_rfl) hAm.integrable_sq fun ω =>
    integral_deriv_two_add_sq_mul_exp_div_le_sq hu hu1 hu2 hD hD₂ (a ω) c

/-- **Talagrand, Lemma 3.3.8, Eq. (3.138):** there is a universal `L` with
`(𝔼 [ξ e^{u}] / 𝔼 e^{u})² ≤ (max ((τ - y) / c) 0)² + L` at `y + c ξ`, for every nondecreasing
`u ≤ 0` vanishing on `[τ, ∞)`. No derivative of `u` is involved; a concave `u` with these two
properties is nondecreasing (`ConcaveOn.monotone_of_forall_ge_eq`). -/
theorem exists_sq_integral_id_mul_exp_comp_div_le :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u : ℝ → ℝ, Monotone u → (∀ x, u x ≤ 0) →
      ∀ τ : ℝ, (∀ x, τ ≤ x → u x = 0) → ∀ c : ℝ, 0 < c → ∀ y : ℝ,
        ((∫ ξ, ξ * Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1)) /
            ∫ ξ, Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1)) ^ 2 ≤
          max ((τ - y) / c) 0 ^ 2 + L := by
  obtain ⟨L, hL0, hL⟩ := exists_sq_integral_id_mul_exp_div_le
  refine ⟨L, hL0, fun u hmono hu0 τ hτ c hc y => ?_⟩
  exact hL (fun ξ => u (y + c * ξ)) ((τ - y) / c)
    (fun x x' hx => hmono (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx hc.le)))
    (fun ξ => hu0 _) (fun ξ hξ => hτ _ (by rw [div_le_iff₀ hc] at hξ; linarith))

/-- **Lemma 3.3.8 for the smoothing:** there is a universal `L` with
`(c A y / Z y)² ≤ (max ((τ - y) / c) 0)² + L` for every nondecreasing `u ≤ 0` vanishing on
`[τ, ∞)`, where `Z = 𝔼 e^{u}` and `A = 𝔼 u' e^{u}` at `y + c ξ`. -/
theorem exists_sq_mul_integral_deriv_mul_exp_div_le :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u : ℝ → ℝ, Differentiable ℝ u → Monotone u → (∀ x, u x ≤ 0) →
      ∀ τ : ℝ, (∀ x, τ ≤ x → u x = 0) → ∀ D : ℝ, (∀ x, |deriv u x| ≤ D) → ∀ c : ℝ, 0 < c →
      ∀ y : ℝ,
        (c * (∫ ξ, deriv u (y + c * ξ) * Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1)) /
            ∫ ξ, Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1)) ^ 2 ≤
          max ((τ - y) / c) 0 ^ 2 + L := by
  obtain ⟨L, hL0, hL⟩ := exists_sq_integral_id_mul_exp_comp_div_le
  refine ⟨L, hL0, fun u hu hmono hu0 τ hτ D hD c hc y => ?_⟩
  simpa only [integral_id_mul_exp_comp_add_gaussianReal hu hD y c] using hL u hmono hu0 τ hτ c hc y

/-- The log of the smoothed Boltzmann weight of a nonpositive potential is nonpositive.
Bounds on the first two derivatives of the original potential control its first two derivatives.
The conclusion holds at every Gaussian smoothing scale, including zero. -/
theorem differentiable_and_abs_deriv_deriv_le_log_integral_exp_comp_add_gaussianReal
    {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu₂ : Differentiable ℝ (deriv u))
    (hu0 : ∀ x, u x ≤ 0) {D D₂ : ℝ} (hD : ∀ x, |deriv u x| ≤ D)
    (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂) (c : ℝ) :
    let v (y : ℝ) := Real.log (∫ ξ, Real.exp (u (y + c * ξ)) ∂gaussianReal 0 1)
    Differentiable ℝ v ∧ Differentiable ℝ (deriv v) ∧ (∀ y, v y ≤ 0) ∧
      (∀ y, |deriv v y| ≤ D) ∧ ∀ y, |deriv (deriv v) y| ≤ D₂ + 2 * D ^ 2 := by
  intro v
  have hum : Measurable u := hu.continuous.measurable
  have h (y : ℝ) := hasDerivAt_log_integral_exp_comp_add_gaussianReal hu hu₂ hu0 hD hD₂ c y
  have hfun : deriv v = fun y =>
      (∫ ξ, deriv u (y + c * ξ) * Real.exp (u (y + c * ξ)) ∂gaussianReal 0 1) /
        ∫ ξ, Real.exp (u (y + c * ξ)) ∂gaussianReal 0 1 :=
    funext fun y => (h y).2.1.deriv
  have hi (y : ℝ) := integrable_exp_comp_add_gaussianReal hum hu0 y c
  have h1 (y : ℝ) : |deriv v y| ≤ D := by
    rw [hfun]
    exact abs_integral_mul_exp_comp_add_div_le hD
  refine ⟨fun y => (h y).2.1.differentiableAt, ?_, fun y => ?_, h1, fun y => ?_⟩
  · rw [hfun]
    exact fun y => (h y).2.2.differentiableAt
  · refine Real.log_nonpos (integral_exp_comp_add_gaussianReal_pos hum hu0 y c).le ?_
    exact (integral_mono (hi y) (integrable_const 1)
      fun ξ => Real.exp_le_one_iff.2 (hu0 _)).trans_eq (by simp)
  · have hK := abs_integral_mul_exp_comp_add_div_le
      (f := fun x => deriv (deriv u) x + deriv u x ^ 2)
      (abs_deriv_deriv_add_sq_deriv_le hD hD₂) (μ := gaussianReal 0 1) (u := u) (y := y) (c := c)
    have hA := h1 y
    rw [hfun] at hA
    rw [hfun, (h y).2.2.deriv]
    refine (abs_sub _ _).trans ?_
    rw [abs_pow]
    exact (add_le_add hK (pow_le_pow_left₀ (abs_nonneg _) hA 2)).trans_eq (by ring)

/-- **Concavity and bounds of the Gaussian log-Laplace smoothing** (`u_v` in Eq. (3.99)): for
concave `u ≤ 0` with `u, u'` differentiable and `|u'| ≤ D`, `|u''| ≤ D₂`, and any scale `c`, the
function `y ↦ log 𝔼 e^{u (y + c ξ)}` is concave, nonpositive, has `|v'| ≤ D`, and satisfies
`-D (1 + |c| + |y|) + u 0 ≤ v y` (so `-D' (1 + |y|) ≤ v y` with `D' = |u 0| + D (1 + |c|)`). -/
theorem concaveOn_and_bounds_log_integral_exp_comp_add_gaussianReal {u : ℝ → ℝ}
    (huc : ConcaveOn ℝ univ u) (hu0 : ∀ x, u x ≤ 0) (hu1 : Differentiable ℝ u)
    (hu2 : Differentiable ℝ (deriv u)) {D D₂ : ℝ} (hD : ∀ x, |deriv u x| ≤ D)
    (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂) (c : ℝ) :
    let v : ℝ → ℝ := fun y => Real.log (∫ ξ, Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1))
    ConcaveOn ℝ univ v ∧ (∀ y, v y ≤ 0) ∧ Differentiable ℝ v ∧ (∀ y, |deriv v y| ≤ D) ∧
      ∀ y, -(|u 0| + D * (1 + |c|)) * (1 + |y|) ≤ v y := by
  intro v
  have hum : Measurable u := hu1.continuous.measurable
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have hd : ∀ y, HasDerivAt v
      ((∫ ξ, deriv u (y + c * ξ) * Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1)) /
        ∫ ξ, Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1)) y := fun y =>
    (hasDerivAt_log_integral_exp_comp_add_gaussianReal hu1 hu2 hu0 hD hD₂ c y).2.1
  have hd2 : ∀ y, HasDerivAt (deriv v)
      ((∫ ξ, (deriv (deriv u) (y + c * ξ) + deriv u (y + c * ξ) ^ 2) *
          Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1)) /
        (∫ ξ, Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1)) -
        ((∫ ξ, deriv u (y + c * ξ) * Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1)) /
          ∫ ξ, Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1)) ^ 2) y := fun y => by
    have h := (hasDerivAt_log_integral_exp_comp_add_gaussianReal hu1 hu2 hu0 hD hD₂ c y).2.2
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => (hd z).deriv)
  obtain ⟨hv_diff, -, hv0, hvD, -⟩ :=
    differentiable_and_abs_deriv_deriv_le_log_integral_exp_comp_add_gaussianReal
      hu1 hu2 hu0 hD hD₂ c
  have hv_conc : ConcaveOn ℝ univ v := by
    have hanti : AntitoneOn (deriv v) univ :=
      antitoneOn_of_deriv_nonpos convex_univ
        (fun y _ => (hd2 y).continuousAt.continuousWithinAt)
        (fun y _ => (hd2 y).differentiableAt.differentiableWithinAt) fun y _ => by
          rw [(hd2 y).deriv]
          linarith [integral_deriv_two_add_sq_mul_exp_div_le_sq huc hu1 hu2 hD hD₂ y c]
    exact (hanti.mono interior_subset).concaveOn_of_deriv convex_univ
        hv_diff.continuous.continuousOn
      hv_diff.differentiableOn
  have hlow : ∀ y, -(|u 0| + D * (1 + |c|)) * (1 + |y|) ≤ v y := fun y => by
    have hlip : ∀ x, -(|u 0| + D * |x|) ≤ u x := fun x =>
      neg_le_of_abs_le (norm_le_norm_zero_add_of_norm_deriv_le hu1 hD x)
    have hξ1 : ∫ ξ, |ξ| ∂(gaussianReal 0 1) ≤ 1 := by
      have h1 := sq_norm_integral_le_integral_sq_norm (μ := gaussianReal 0 1)
        (f := fun ξ : ℝ => |ξ|) (memLp_id_gaussianReal (μ := 0) (v := 1) 2).abs
      have h2 : ∫ ξ : ℝ, ‖|ξ|‖ ^ 2 ∂(gaussianReal 0 1) = 1 := by
        simp only [Real.norm_eq_abs, abs_abs, sq_abs]
        simpa using integral_pow_add_two_gaussianReal 0
      rw [h2, Real.norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at h1
      nlinarith [integral_nonneg (μ := gaussianReal 0 1) fun ξ : ℝ => abs_nonneg ξ]
    have hexp_ge : Real.exp (-(|u 0| + D * |y| + D * |c|)) ≤
        ∫ ξ, Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1) := by
      have hid_i : Integrable (fun ξ : ℝ => |ξ|) (gaussianReal 0 1) :=
        integrable_abs_id_gaussianReal
      have hg_i : Integrable (fun ξ : ℝ => -(|u 0| + D * |y| + D * |c| * |ξ|))
          (gaussianReal 0 1) := ((integrable_const _).add (hid_i.const_mul _)).neg
      have hge_i : Integrable (fun ξ : ℝ => Real.exp (-(|u 0| + D * |y| + D * |c| * |ξ|)))
          (gaussianReal 0 1) := by
        refine (integrable_const (1 : ℝ)).mono'
          (by fun_prop : Measurable fun ξ : ℝ =>
            Real.exp (-(|u 0| + D * |y| + D * |c| * |ξ|))).aestronglyMeasurable
          (ae_of_all _ fun ξ => ?_)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
        positivity
      have hjensen := convexOn_exp.map_integral_le (μ := gaussianReal 0 1)
        Real.continuous_exp.continuousOn isClosed_univ (ae_of_all _ fun _ => mem_univ _)
        hg_i hge_i
      have hint_ge : -(|u 0| + D * |y| + D * |c|) ≤
          ∫ ξ, -(|u 0| + D * |y| + D * |c| * |ξ|) ∂(gaussianReal 0 1) := by
        rw [integral_neg, integral_add (integrable_const _) (hid_i.const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul]
        nlinarith [mul_nonneg hD0 (abs_nonneg c)]
      refine (Real.exp_le_exp.2 hint_ge).trans (hjensen.trans ?_)
      refine integral_mono hge_i (integrable_exp_comp_add_gaussianReal hum hu0 y c) fun ξ => ?_
      refine Real.exp_le_exp.2 (le_trans ?_ (hlip (y + c * ξ)))
      have : |y + c * ξ| ≤ |y| + |c| * |ξ| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
      nlinarith [mul_le_mul_of_nonneg_left this hD0]
    have hlog := Real.log_le_log (Real.exp_pos _) hexp_ge
    rw [Real.log_exp] at hlog
    refine le_trans ?_ hlog
    nlinarith [abs_nonneg (u 0), abs_nonneg y, abs_nonneg c, mul_nonneg hD0 (abs_nonneg c),
      mul_nonneg (abs_nonneg (u 0)) (abs_nonneg y),
      mul_nonneg (mul_nonneg hD0 (abs_nonneg c)) (abs_nonneg y)]
  exact ⟨hv_conc, hv0, hv_diff, hvD, hlow⟩

end ProbabilityTheory
