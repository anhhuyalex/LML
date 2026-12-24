/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.BoundedC2
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.SmoothingRegularity
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.GaussianSmoothingPath

/-!
# Smoothing of an exponential weight by two Gaussians

For a potential `u : ℝ → ℝ` the weight `g = exp ∘ u` is smoothed along an affine map,
`ψ(y, a, b) = ∫ exp (u (y + η₁ a + η₂ b)) dμ(η)`.  If `u ≤ D`, `|u'| ≤ D₁`, `|u''| ≤ D₂`, then
`g ≤ e^D`, `|g'| ≤ e^D D₁`, `|g''| ≤ e^D (D₁² + D₂)`, so for `μ = γ ⊗ γ` (two independent standard
Gaussians) the smoothing is `C²` with bounded derivatives, differentiates under the integral, and
satisfies the heat equation along `τ(s) = (cos s · a₀, sin s · √(1 - q))`.  The value bounds
(`e^{-B} ≤ ψ ≤ e^D`, the logarithmic oscillation and the log-derivative bound) and measurability
hold for every probability (resp. s-finite) measure `μ` on `ℝ × ℝ`.

This is the regularity of the cavity smoothing in Talagrand, *Spin Glasses* Vol. I, Section 2.3.

## Main declarations

* `deriv_deriv_exp_comp`: `(exp ∘ u)'' = exp ∘ u · (u'² + u'')`.
* `ProbabilityTheory.boundedC2_integral_exp_comp_gaussian`,
  `ProbabilityTheory.contDiff_two_integral_exp_comp_gaussian`,
  `ProbabilityTheory.contDiff_two_integral_exp_comp_gaussian_section`: regularity.
* `ProbabilityTheory.hasDerivAt_integral_exp_comp_gaussian_y`,
  `ProbabilityTheory.hasDerivAt_integral_exp_comp_gaussian_time`: derivatives in the spin
  variable and along the interpolation.
* `ProbabilityTheory.exp_neg_le_integral_exp_comp_affine`,
  `ProbabilityTheory.integral_exp_comp_affine_le`, `ProbabilityTheory.integral_exp_comp_affine_pos`,
  `ProbabilityTheory.abs_log_integral_exp_comp_affine_sub_le`,
  `ProbabilityTheory.abs_integral_deriv_exp_comp_affine_div_le`,
  `ProbabilityTheory.measurable_integral_exp_comp_affine`: bounds for any probability measure.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

/-- **Second derivative of `exp ∘ u`.**  If `u` is differentiable and `u'` is differentiable at
`x`, then `(exp ∘ u)''(x) = exp (u x) (u'(x)² + u''(x))`. -/
theorem deriv_deriv_exp_comp {u : ℝ → ℝ} (hu : Differentiable ℝ u) {x : ℝ}
    (hu' : DifferentiableAt ℝ (deriv u) x) :
    deriv (deriv fun x => Real.exp (u x)) x =
      Real.exp (u x) * (deriv u x ^ 2 + deriv (deriv u) x) := by
  have h1 : deriv (fun x => Real.exp (u x)) = fun x => Real.exp (u x) * deriv u x :=
    funext fun y => deriv_exp (hu y)
  rw [h1, (((hu x).hasDerivAt.exp).fun_mul hu'.hasDerivAt).deriv]
  ring

namespace ProbabilityTheory

variable {u : ℝ → ℝ}

/-- The value and derivative bounds for `exp ∘ u` from those of a `C²` potential `u`. -/
private theorem abs_deriv_deriv_exp_comp_le (hu : ContDiff ℝ 2 u) {D D₁ D₂ : ℝ}
    (hD : ∀ x, u x ≤ D) (hD₁ : ∀ x, |deriv u x| ≤ D₁) (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂)
    (x : ℝ) : |deriv (deriv fun x => Real.exp (u x)) x| ≤ Real.exp D * (D₁ ^ 2 + D₂) := by
  rw [deriv_deriv_exp_comp (hu.differentiable (by norm_num)) (hu.differentiable_deriv_two x),
    abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul (Real.exp_le_exp.2 (hD x)) ?_ (abs_nonneg _) (Real.exp_pos _).le
  refine (abs_add_le _ _).trans (add_le_add ?_ (hD₂ x))
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hD₁ x) 2

private theorem abs_deriv_exp_comp_le (hu : Differentiable ℝ u) {D D₁ : ℝ}
    (hD : ∀ x, u x ≤ D) (hD₁ : ∀ x, |deriv u x| ≤ D₁) (x : ℝ) :
    |deriv (fun x => Real.exp (u x)) x| ≤ Real.exp D * D₁ := by
  rw [deriv_exp (hu x), abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (Real.exp_le_exp.2 (hD x)) (hD₁ x) (abs_nonneg _) (Real.exp_pos _).le

/-- **The cavity smoothing is `C²` with bounded derivatives.** With `g = exp ∘ u` for a `C²`
potential `u ≤ D` with `|u'| ≤ D₁`, `|u''| ≤ D₂`, the map
`(τ₁, τ₂, y) ↦ ∬ e^{u (y + τ₁ b + τ₂ ξ)} dγ(b) dγ(ξ)` is `BoundedC2`. -/
theorem boundedC2_integral_exp_comp_gaussian {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (ℓ A Bf : P →L[ℝ] ℝ) (hu : ContDiff ℝ 2 u) {D D₁ D₂ : ℝ}
    (hD : ∀ x, u x ≤ D) (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂) :
    BoundedC2 (fun p : P => ∫ η, Real.exp (u (ℓ p + η.1 * A p + η.2 * Bf p))
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) := by
  refine boundedC2_integral_gaussian_smoothing ℓ A Bf (g := fun x => Real.exp (u x))
    (B₀ := Real.exp D) (B₁ := Real.exp D * D₁) (B₂ := Real.exp D * (D₁ ^ 2 + D₂))
    (Real.contDiff_exp.comp hu) (fun x => ?_)
    (abs_deriv_exp_comp_le (hu.differentiable (by norm_num)) hD hD₁)
    (abs_deriv_deriv_exp_comp_le hu hD hD₁ hD₂)
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.2 (hD x)

/-- **The cavity smoothing is `C²`.** -/
theorem contDiff_two_integral_exp_comp_gaussian {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] (ℓ A Bf : P →L[ℝ] ℝ) (hu : ContDiff ℝ 2 u) {D D₁ D₂ : ℝ}
    (hD : ∀ x, u x ≤ D) (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂) :
    ContDiff ℝ 2 (fun p : P => ∫ η, Real.exp (u (ℓ p + η.1 * A p + η.2 * Bf p))
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) :=
  (boundedC2_integral_exp_comp_gaussian ℓ A Bf hu hD hD₁ hD₂).contDiff

/-- **Lower bound for an exponential smoothing.** If `u` is measurable and `-B ≤ u ≤ D`, then
`e^{-B} ≤ ∫ e^{u (y + η₁ a + η₂ b)} dμ(η)` for every probability measure `μ` on `ℝ × ℝ`.  The upper
bound is used only for integrability. -/
theorem exp_neg_le_integral_exp_comp_affine {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    (hu : Measurable u) {B D : ℝ} (hB : ∀ x, -B ≤ u x) (hD : ∀ x, u x ≤ D) (y a b : ℝ) :
    Real.exp (-B) ≤ ∫ η, Real.exp (u (y + η.1 * a + η.2 * b)) ∂μ := by
  have hint : Integrable (fun η : ℝ × ℝ => Real.exp (u (y + η.1 * a + η.2 * b))) μ :=
    Integrable.of_bound (C := Real.exp D)
      ((Real.measurable_exp.comp (hu.comp (by fun_prop))).aestronglyMeasurable)
      (ae_of_all _ fun η => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 (hD _))
  have := integral_mono (integrable_const (Real.exp (-B))) hint
    (fun η => Real.exp_le_exp.2 (hB _))
  simpa using this

/-- **Upper bound for an exponential smoothing.** If `u ≤ D` then
`∫ e^{u (y + η₁ a + η₂ b)} dμ(η) ≤ e^D` for every probability measure `μ`. -/
theorem integral_exp_comp_affine_le {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] {D : ℝ}
    (hD : ∀ x, u x ≤ D) (y a b : ℝ) :
    ∫ η, Real.exp (u (y + η.1 * a + η.2 * b)) ∂μ ≤ Real.exp D := by
  have := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun η : ℝ × ℝ => Real.exp (u (y + η.1 * a + η.2 * b))) (C := Real.exp D)
    (ae_of_all _ fun η => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (hD _))
  simpa using (le_abs_self _).trans this

/-- **An exponential smoothing of a bounded measurable potential is positive.** -/
theorem integral_exp_comp_affine_pos {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    (hu : Measurable u) {B D : ℝ} (hB : ∀ x, -B ≤ u x) (hD : ∀ x, u x ≤ D) (y a b : ℝ) :
    0 < ∫ η, Real.exp (u (y + η.1 * a + η.2 * b)) ∂μ :=
  (Real.exp_pos _).trans_le (exp_neg_le_integral_exp_comp_affine hu hB hD y a b)

/-- **The logarithm of an exponential smoothing lies in `[-B, D]`**, so two values differ by at
most `B + D`. -/
theorem abs_log_integral_exp_comp_affine_sub_le {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    (hu : Measurable u) {B D : ℝ} (hB : ∀ x, -B ≤ u x) (hD : ∀ x, u x ≤ D)
    (y a b y' a' b' : ℝ) :
    |Real.log (∫ η, Real.exp (u (y + η.1 * a + η.2 * b)) ∂μ) -
      Real.log (∫ η, Real.exp (u (y' + η.1 * a' + η.2 * b')) ∂μ)| ≤ B + D := by
  have hlow : ∀ y a b : ℝ, -B ≤ Real.log (∫ η, Real.exp (u (y + η.1 * a + η.2 * b)) ∂μ) :=
    fun y a b => by
    rw [← Real.log_exp (-B)]
    exact Real.log_le_log (Real.exp_pos _) (exp_neg_le_integral_exp_comp_affine hu hB hD y a b)
  have hup : ∀ y a b : ℝ, Real.log (∫ η, Real.exp (u (y + η.1 * a + η.2 * b)) ∂μ) ≤ D :=
    fun y a b => by
    rw [← Real.log_exp D]
    exact Real.log_le_log (integral_exp_comp_affine_pos hu hB hD y a b)
      (integral_exp_comp_affine_le hD y a b)
  rw [abs_le]
  constructor <;> linarith [hlow y a b, hup y a b, hlow y' a' b', hup y' a' b']

/-- **The log-derivative of an exponential smoothing is bounded.** For a differentiable `u` with
`−B ≤ u ≤ D` and `|u'| ≤ D₁`, `|∫ g'| / ∫ g ≤ e^{D + B} D₁`, `g = e^u`, for every probability
measure `μ`. -/
theorem abs_integral_deriv_exp_comp_affine_div_le {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    (hu : Differentiable ℝ u) {B D D₁ : ℝ} (hB : ∀ x, -B ≤ u x) (hD : ∀ x, u x ≤ D)
    (hD₁ : ∀ x, |deriv u x| ≤ D₁) (y a b : ℝ) :
    |∫ η, deriv (fun x => Real.exp (u x)) (y + η.1 * a + η.2 * b) ∂μ| /
      ∫ η, Real.exp (u (y + η.1 * a + η.2 * b)) ∂μ ≤ Real.exp (D + B) * D₁ := by
  have hlow := exp_neg_le_integral_exp_comp_affine (μ := μ) hu.continuous.measurable hB hD y a b
  have hpos : 0 < ∫ η, Real.exp (u (y + η.1 * a + η.2 * b)) ∂μ := (Real.exp_pos _).trans_le hlow
  have hnum : |∫ η, deriv (fun x => Real.exp (u x)) (y + η.1 * a + η.2 * b) ∂μ| ≤
      Real.exp D * D₁ := by
    have := norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun η : ℝ × ℝ => deriv (fun x => Real.exp (u x)) (y + η.1 * a + η.2 * b))
      (C := Real.exp D * D₁)
      (ae_of_all _ fun η => by
        rw [Real.norm_eq_abs]
        exact abs_deriv_exp_comp_le hu hD hD₁ _)
    simpa using this
  have hD₁0 : 0 ≤ D₁ := (abs_nonneg _).trans (hD₁ 0)
  rw [div_le_iff₀ hpos]
  calc _ ≤ Real.exp D * D₁ := hnum
    _ = Real.exp (D + B) * D₁ * Real.exp (-B) := by
        rw [Real.exp_add]; field_simp; rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (mul_nonneg (Real.exp_pos _).le hD₁0)

/-- **An exponential smoothing is measurable in the spin variable**, for a measurable `u` and any
s-finite measure `μ`. -/
theorem measurable_integral_exp_comp_affine {μ : Measure (ℝ × ℝ)} [SFinite μ] (hu : Measurable u)
    (a b : ℝ) : Measurable fun y : ℝ => ∫ η, Real.exp (u (y + η.1 * a + η.2 * b)) ∂μ :=
  (Measurable.stronglyMeasurable (by fun_prop :
    Measurable fun p : ℝ × (ℝ × ℝ) => Real.exp (u (p.1 + p.2.1 * a + p.2.2 * b)))
    ).integral_prod_right'.measurable

/-- **The cavity smoothing is `C²` in the spin variable** for fixed smoothing parameters. -/
theorem contDiff_two_integral_exp_comp_gaussian_section (hu : ContDiff ℝ 2 u) {D D₁ D₂ : ℝ}
    (hD : ∀ x, u x ≤ D) (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂) (c₁ c₂ : ℝ) :
    ContDiff ℝ 2 (fun y : ℝ => ∫ η, Real.exp (u (y + η.1 * c₁ + η.2 * c₂))
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) := by
  have h := contDiff_two_integral_exp_comp_gaussian
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))
    hu hD hD₁ hD₂
  have hmap : ContDiff ℝ 2 (fun y : ℝ => (((c₁, c₂) : ℝ × ℝ), y)) :=
    contDiff_const.prodMk contDiff_id
  simpa [Function.comp_def] using h.comp hmap

/-- **The first two `y`-derivatives of the cavity smoothing.** With `g = e^u` and
`ψ_τ (y) = ∬ g (y + b τ₁ + ξ τ₂) dγ dγ`, `ψ_τ' = ∬ g'` and `ψ_τ'' = ∬ g''`, for a `C²` potential
with `u ≤ D`, `|u'| ≤ D₁`, `|u''| ≤ D₂`. -/
theorem hasDerivAt_integral_exp_comp_gaussian_y (hu : ContDiff ℝ 2 u) {D D₁ D₂ : ℝ}
    (hD : ∀ x, u x ≤ D) (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂) (τ₁ τ₂ y : ℝ) :
    HasDerivAt (fun y : ℝ => ∫ η, Real.exp (u (y + η.1 * τ₁ + η.2 * τ₂))
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)))
      (∫ η, deriv (fun x => Real.exp (u x)) (y + η.1 * τ₁ + η.2 * τ₂)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) y ∧
    HasDerivAt (fun y : ℝ => ∫ η, deriv (fun x => Real.exp (u x)) (y + η.1 * τ₁ + η.2 * τ₂)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)))
      (∫ η, deriv (deriv fun x => Real.exp (u x)) (y + η.1 * τ₁ + η.2 * τ₂)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) y := by
  have hg : ContDiff ℝ 2 fun x => Real.exp (u x) := Real.contDiff_exp.comp hu
  have hg1 : Differentiable ℝ fun x => Real.exp (u x) := hg.differentiable (by norm_num)
  have hdg : Differentiable ℝ (deriv fun x => Real.exp (u x)) := hg.differentiable_deriv_two
  have b0 : ∀ x, |Real.exp (u x)| ≤ Real.exp D := fun x => by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.2 (hD x)
  have b1 := abs_deriv_exp_comp_le (hu.differentiable (by norm_num)) hD hD₁
  have b2 := abs_deriv_deriv_exp_comp_le hu hD hD₁ hD₂
  refine ⟨hasDerivAt_integral_gaussian_smoothing_y (g := fun x => Real.exp (u x))
    (fun x => (hg1 x).hasDerivAt) b0 b1 τ₁ τ₂ y, ?_⟩
  exact hasDerivAt_integral_gaussian_smoothing_y (g := deriv fun x => Real.exp (u x))
    (fun x => (hdg x).hasDerivAt) b1 b2 τ₁ τ₂ y

/-- **Time derivative of the cavity smoothing along the interpolation.** Along
`τ(s) = (cos s · a₀, sin s √(1 - q))`, for `q ≤ 1`,
`d/ds ∬ e^{u (x + cos s a₀ b + sin s √(1-q) ξ)} dγ dγ = sin s cos s (1 - q - a₀²) ψ_{τ(s)}''(x)`
with `ψ'' = ∬ g''`, `g = e^u` (the heat equation of the two-Gaussian smoothing).  The first-order
bounds `u ≤ D`, `|u'| ≤ D₁`, `|u''| ≤ D₂` give the bound on `g''` that the heat equation needs. -/
theorem hasDerivAt_integral_exp_comp_gaussian_time (hu : ContDiff ℝ 2 u) {D D₁ D₂ : ℝ}
    (hD : ∀ x, u x ≤ D) (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂) {q : ℝ} (hq : q ≤ 1) (a₀ x t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ η, Real.exp (u (x + Real.cos s * a₀ * η.1 +
          Real.sin s * Real.sqrt (1 - q) * η.2))
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)))
      (Real.sin t * Real.cos t * (1 - q - a₀ ^ 2) *
        ∫ η, deriv (deriv fun x => Real.exp (u x))
          (x + Real.cos t * a₀ * η.1 + Real.sin t * Real.sqrt (1 - q) * η.2)
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) t := by
  have hg : ContDiff ℝ 2 fun x => Real.exp (u x) := Real.contDiff_exp.comp hu
  have hg1 : Differentiable ℝ fun x => Real.exp (u x) := hg.differentiable (by norm_num)
  have hdg : Differentiable ℝ (deriv fun x => Real.exp (u x)) := hg.differentiable_deriv_two
  have ha : ∀ s, HasDerivAt (fun s => Real.cos s * a₀) (-(Real.sin s * a₀)) s := fun s => by
    simpa using (Real.hasDerivAt_cos s).mul_const a₀
  have hb : ∀ s, HasDerivAt (fun s => Real.sin s * Real.sqrt (1 - q))
      (Real.cos s * Real.sqrt (1 - q)) s := fun s => by
    simpa using (Real.hasDerivAt_sin s).mul_const (Real.sqrt (1 - q))
  have key := hasDerivAt_integral_gaussian_pair_path (f := fun x => Real.exp (u x))
    (f' := deriv fun x => Real.exp (u x)) (f'' := deriv (deriv fun x => Real.exp (u x)))
    (fun x => (hg1 x).hasDerivAt) (fun x => (hdg x).hasDerivAt)
    (abs_deriv_deriv_exp_comp_le hu hD hD₁ hD₂) (s₀ := t)
    (Filter.Eventually.of_forall ha) (Filter.Eventually.of_forall hb) (by fun_prop) (by fun_prop) x
  refine key.congr_deriv ?_
  have hs : Real.sqrt (1 - q) * Real.sqrt (1 - q) = 1 - q :=
    Real.mul_self_sqrt (sub_nonneg.2 hq)
  congr 1
  linear_combination (Real.sin t * Real.cos t) * hs

end ProbabilityTheory
