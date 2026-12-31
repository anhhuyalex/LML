/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.ScaledStdGaussian
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.StdGaussianRadial
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.ScaledStdGaussianJensen
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Densities with a quadratic confinement

Integrals against `exp (-b ‖v‖² + ⟪a, v⟫)` on a finite-dimensional real inner product space.

## Main declarations

* `integrable_exp_neg_mul_sq_norm_add_inner`, `integral_exp_neg_mul_sq_norm_add_inner`:
  the Gaussian integral with a linear term.
* `setIntegral_le_mul_rpow_of_le_mul_exp_neg_mul_sq_norm_sub`: a set integral dominated by
  `C exp (-s ‖z - c‖²)` is at most `C (π / s) ^ (d / 2)`;
  `setIntegral_le_mul_rpow_of_le_mul_exp_neg_mul_sq_norm_linearMap_sub` is the version for
  `C exp (-s ‖T z - c‖²)` with an invertible linear map `T`.
* `integrable_one_add_norm_pow_mul_exp`: polynomials are integrable against a confining weight,
  on any finite-dimensional real normed space.
* `integrable_norm_sub_pow_mul_exp_of_le_sub_mul_sq`: a density with Gaussian decay around a point
  has moments of every order.
* `integral_mul_exp_neg_mul_sq_norm`, `integral_smul_exp_neg_mul_sq_norm`: the weight
  `exp (-b ‖v‖²)` is a rescaled standard Gaussian (the latter for integrands in any normed space).
* `ProbabilityTheory.map_inv_sqrt_smul_stdGaussian_eq_tilted_volume`,
  `ProbabilityTheory.stdGaussian_eq_tilted_volume`: a Gaussian is Lebesgue measure tilted by a
  quadratic; `ProbabilityTheory.tilted_map_inv_sqrt_smul_stdGaussian_eq` and the general
  `MeasureTheory.tilted_tilted_eq_tilted_tilted`: Gaussians of different variances are quadratic
  tilts of each other.
* `integral_abs_inner_stdGaussian_le`: `𝔼 |⟪a, z⟫| ≤ ‖a‖`.
* `integral_tilted_restrict_neg_half_sq_norm`, `integral_tilted_restrict_neg_half_sq_norm_eq_smul`:
  conditioning a standard Gaussian on a set.
* `integrable_exp_add_neg_mul_sq_norm_add_inner` and
  `integral_exp_half_sq_norm_tilted_le`: for a nonpositive perturbation `U`, the density
  proportional to `exp (U v - κ ‖v‖² + ⟪a, v⟫)` satisfies
  `∫ exp (κ ‖v‖² / 2) ≤ Z⁻¹ (2 π / κ) ^ (d / 2) exp (‖a‖² / (2 κ))`
  (Talagrand, *Spin Glasses*, Vol. I, Lemma 3.1.5).
* `inv_integral_exp_add_neg_mul_sq_norm_add_inner_le` and
  `integral_exp_half_sq_norm_tilted_le_two_rpow`: Jensen lower bound on the normalizer `Z` and
  dimension-free-scale exponential moment `⟨exp (κ ‖v‖² / 2)⟩ ≤ 2^{d/2} exp (‖a‖² / (2 κ) - 𝔼 U)`.
* `integral_exp_half_sq_norm_tilted_ridge_le`: the exponential moment of `c ‖x‖²` for a potential
  that is a sum of functions of linear forms, minus the square of a linear form.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace Real

/-- A polynomial times the exponential of a confining quadratic is integrable for a Haar measure
on a finite-dimensional real normed space. -/
theorem integrable_one_add_norm_pow_mul_exp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {μ : Measure F}
    [μ.IsAddHaarMeasure] {κ : ℝ} (hκ : 0 < κ) (B : ℝ) (n : ℕ) :
    Integrable (fun x : F => (1 + ‖x‖) ^ n * Real.exp (B * ‖x‖ - κ * ‖x‖ ^ 2)) μ := by
  set d : ℕ := finrank ℝ F + 1 with hd
  have hbase : Integrable (fun x : F => (1 + ‖x‖) ^ (-(d : ℝ))) μ :=
    integrable_one_add_norm (by rw [hd]; exact_mod_cast Nat.lt_succ_self _)
  refine (hbase.const_mul (Real.exp ((B + (n + d : ℕ)) ^ 2 / (4 * κ)))).mono'
    (by fun_prop : Continuous fun x : F =>
      (1 + ‖x‖) ^ n * Real.exp (B * ‖x‖ - κ * ‖x‖ ^ 2)).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  have h0 : (0 : ℝ) < 1 + ‖x‖ := by positivity
  have hd' : (1 + ‖x‖) ^ (-(d : ℝ)) = ((1 + ‖x‖) ^ d)⁻¹ := by
    rw [Real.rpow_neg h0.le, Real.rpow_natCast]
  rw [Real.norm_of_nonneg (by positivity), hd', ← div_eq_mul_inv, le_div_iff₀ (pow_pos h0 _)]
  rw [mul_right_comm, ← pow_add]
  have h1 : (1 + ‖x‖) ^ (n + d) ≤ Real.exp ((n + d : ℕ) * ‖x‖) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ h0.le (by linarith [Real.add_one_le_exp ‖x‖]) _
  refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have h2 : 0 ≤ (2 * κ * ‖x‖ - (B + (n + d : ℕ))) ^ 2 / (4 * κ) := by positivity
  have h3 : (2 * κ * ‖x‖ - (B + (n + d : ℕ))) ^ 2 / (4 * κ) =
      κ * ‖x‖ ^ 2 - (B + (n + d : ℕ)) * ‖x‖ + (B + (n + d : ℕ)) ^ 2 / (4 * κ) := by
    field_simp
    ring
  linarith

/-- **Moments of a density with Gaussian decay.** If `w x ≤ A - b ‖x - a‖²` with `b > 0`, then
`‖x - a‖ⁿ exp (w x)` is integrable for every `n`, for a Haar measure on a finite-dimensional real
normed space. -/
theorem integrable_norm_sub_pow_mul_exp_of_le_sub_mul_sq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {μ : Measure F}
    [μ.IsAddHaarMeasure] {w : F → ℝ} (hw : AEMeasurable w μ) {a : F} {A b : ℝ} (hb : 0 < b)
    (h : ∀ᵐ x ∂μ, w x ≤ A - b * ‖x - a‖ ^ 2) (n : ℕ) :
    Integrable (fun x => ‖x - a‖ ^ n * Real.exp (w x)) μ := by
  refine (((integrable_one_add_norm_pow_mul_exp (μ := μ) hb 0 n).comp_sub_right a).const_mul
    (Real.exp A)).mono' ((by fun_prop : Measurable fun x : F => ‖x - a‖ ^ n).aemeasurable.mul
      hw.exp).aestronglyMeasurable (h.mono fun x hx => ?_)
  rw [Real.norm_of_nonneg (by positivity), mul_left_comm, ← Real.exp_add]
  gcongr
  · linarith
  · linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem cexp_neg_mul_sq_norm_add_inner (b : ℝ) (a v : E) :
    Complex.exp (-(b : ℂ) * (‖v‖ : ℂ) ^ 2 + 1 * (⟪a, v⟫ : ℂ)) =
      ((Real.exp (-b * ‖v‖ ^ 2 + ⟪a, v⟫) : ℝ) : ℂ) := by
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- `exp (-b ‖v‖² + ⟪a, v⟫)` is integrable for `b > 0`. -/
theorem integrable_exp_neg_mul_sq_norm_add_inner {b : ℝ} (hb : 0 < b) (a : E) :
    Integrable fun v : E => Real.exp (-b * ‖v‖ ^ 2 + ⟪a, v⟫) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) (b := (b : ℂ))
    (by simpa using hb) 1 a
  refine h.re.congr (ae_of_all _ fun v => ?_)
  exact (congrArg Complex.re (cexp_neg_mul_sq_norm_add_inner b a v)).trans (Complex.ofReal_re _)

/-- The standard Gaussian weight `exp (-‖x‖² / 2)` is integrable. -/
theorem integrable_exp_neg_half_sq_norm :
    Integrable fun x : E => Real.exp (-(‖x‖ ^ 2 / 2)) := by
  refine (integrable_exp_neg_mul_sq_norm_add_inner (E := E) (by norm_num : (0 : ℝ) < 1 / 2)
    0).congr (ae_of_all _ fun x => ?_)
  simp only [inner_zero_left, add_zero]
  congr 1
  ring

/-- **Gaussian integral with a linear term:**
`∫ exp (-b ‖v‖² + ⟪a, v⟫) = (π / b) ^ (d / 2) exp (‖a‖² / (4 b))`. -/
theorem integral_exp_neg_mul_sq_norm_add_inner {b : ℝ} (hb : 0 < b) (a : E) :
    ∫ v : E, Real.exp (-b * ‖v‖ ^ 2 + ⟪a, v⟫) =
      (π / b) ^ ((finrank ℝ E : ℝ) / 2) * Real.exp (‖a‖ ^ 2 / (4 * b)) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := E) (b := (b : ℂ))
    (by simpa using hb) 1 a
  rw [integral_congr_ae (ae_of_all _ (cexp_neg_mul_sq_norm_add_inner b a)),
    integral_complex_ofReal] at h
  have hpow : ((π : ℂ) / (b : ℂ)) ^ ((finrank ℝ E : ℂ) / 2) =
      (((π / b) ^ ((finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by positivity)]
    push_cast
    ring_nf
  have hexp : Complex.exp ((1 : ℂ) ^ 2 * (‖a‖ : ℂ) ^ 2 / (4 * (b : ℂ))) =
      ((Real.exp (‖a‖ ^ 2 / (4 * b)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hpow, hexp, ← Complex.ofReal_mul] at h
  exact_mod_cast h

/-- **A set integral dominated by a Gaussian bump composed with a linear map.** Let `T` be a linear
map with nonzero determinant. If `0 ≤ f ≤ C exp (-s ‖T z - c‖²)` on a measurable set `A`, with
`s > 0` and `C ≥ 0`, then `∫_A f ≤ C |det T|⁻¹ (π / s) ^ (d / 2)`, `d = dim E`. -/
theorem setIntegral_le_mul_rpow_of_le_mul_exp_neg_mul_sq_norm_linearMap_sub {A : Set E}
    (hA : MeasurableSet A) {f : E → ℝ} {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C) {T : E →ₗ[ℝ] E}
    (hT : LinearMap.det T ≠ 0) (c : E)
    (hf : ∀ z ∈ A, f z ≤ C * Real.exp (-s * ‖T z - c‖ ^ 2)) :
    ∫ z in A, f z ≤ C * |(LinearMap.det T)⁻¹| * (π / s) ^ ((finrank ℝ E : ℝ) / 2) := by
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure E) hT
  have hTe : MeasurableEmbedding T :=
    (T.equivOfDetNeZero hT).toContinuousLinearEquiv.toHomeomorph
      |>.measurableEmbedding
  have hG : Integrable (fun z : E => Real.exp (-s * ‖z - c‖ ^ 2)) := by
    simpa using (integrable_exp_neg_mul_sq_norm_add_inner hs (0 : E)).comp_sub_right c
  have hg : Integrable (fun z : E => C * Real.exp (-s * ‖T z - c‖ ^ 2)) := by
    refine Integrable.const_mul ((hTe.integrable_map_iff (g := fun z : E =>
      Real.exp (-s * ‖z - c‖ ^ 2))).1 ?_) C
    rw [hmap]
    exact hG.smul_measure ENNReal.ofReal_ne_top
  rw [← integral_indicator hA]
  -- Without integrability the integral is `0`, below the nonnegative right-hand side.
  by_cases hi : Integrable (A.indicator f)
  swap
  · rw [integral_undef hi]
    positivity
  refine (integral_mono hi hg fun z => ?_).trans_eq ?_
  · by_cases hz : z ∈ A
    · rw [Set.indicator_of_mem hz]
      exact hf z hz
    · rw [Set.indicator_of_notMem hz]
      positivity
  · have hG := (integral_sub_right_eq_self (μ := volume) (fun z : E => Real.exp (-s * ‖z‖ ^ 2))
      c).trans (GaussianFourier.integral_rexp_neg_mul_sq_norm hs)
    rw [integral_const_mul, ← hTe.integral_map (fun z => Real.exp (-s * ‖z - c‖ ^ 2)), hmap]
    simp only [integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), hG, smul_eq_mul,
      mul_assoc]

/-- **A set integral dominated by a Gaussian bump.** If `0 ≤ f ≤ C exp (-s ‖z - c‖²)` on a
measurable set `A`, with `s > 0` and `C ≥ 0`, then `∫_A f ≤ C (π / s) ^ (d / 2)`, `d = dim E`. -/
theorem setIntegral_le_mul_rpow_of_le_mul_exp_neg_mul_sq_norm_sub {A : Set E}
    (hA : MeasurableSet A) {f : E → ℝ} {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C) (c : E)
    (hf : ∀ z ∈ A, f z ≤ C * Real.exp (-s * ‖z - c‖ ^ 2)) :
    ∫ z in A, f z ≤ C * (π / s) ^ ((finrank ℝ E : ℝ) / 2) := by
  simpa using setIntegral_le_mul_rpow_of_le_mul_exp_neg_mul_sq_norm_linearMap_sub hA hs hC
    (T := LinearMap.id) (by simp) c hf

/-- **The quadratic weight is a rescaled standard Gaussian:**
`∫ exp (-b ‖v‖²) • f v dv = (π / b) ^ (d / 2) • 𝔼 f (z / √(2 b))`, for `f` valued in any real
normed space. This is `integral_map_inv_sqrt_smul_stdGaussian_eq_smul` with `s = 2 b`. -/
theorem integral_smul_exp_neg_mul_sq_norm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {b : ℝ} (hb : 0 < b) (f : E → V) :
    ∫ v : E, Real.exp (-b * ‖v‖ ^ 2) • f v =
      (π / b) ^ ((finrank ℝ E : ℝ) / 2) •
        ∫ z, f ((Real.sqrt (2 * b))⁻¹ • z) ∂stdGaussian E := by
  have h2b : 0 < 2 * b := by positivity
  rw [← (measurableEmbedding_const_smul₀ (inv_ne_zero (Real.sqrt_pos.2 h2b).ne')).integral_map,
    integral_map_inv_sqrt_smul_stdGaussian_eq_smul h2b, smul_smul,
    ← Real.mul_rpow (by positivity) (by positivity)]
  have h1 : π / b * (2 * b / (2 * π)) = 1 := by field_simp
  simp only [h1, Real.one_rpow, one_smul]
  refine integral_congr_ae (.of_forall fun v => ?_)
  simp only [neg_mul]
  ring_nf

/-- **The quadratic weight is a rescaled standard Gaussian:**
`∫ f v exp (-b ‖v‖²) dv = (π / b) ^ (d / 2) 𝔼 f (z / √(2 b))`. -/
theorem integral_mul_exp_neg_mul_sq_norm {b : ℝ} (hb : 0 < b) (f : E → ℝ) :
    ∫ v : E, f v * Real.exp (-b * ‖v‖ ^ 2) =
      (π / b) ^ ((finrank ℝ E : ℝ) / 2) *
        ∫ z, f ((Real.sqrt (2 * b))⁻¹ • z) ∂stdGaussian E := by
  simpa only [smul_eq_mul, mul_comm (Real.exp _)] using integral_smul_exp_neg_mul_sq_norm hb f

/-- The mean absolute value of a linear form of a standard Gaussian is at most the norm of its
coefficient vector. -/
theorem integral_abs_inner_stdGaussian_le (a : E) :
    ∫ z, |⟪a, z⟫| ∂stdGaussian E ≤ ‖a‖ := by
  set L : StrongDual ℝ E := innerSL ℝ a with hL
  have hLz : ∀ z, L z = ⟪a, z⟫ := fun z => rfl
  have hmem : MemLp L 2 (stdGaussian E) := IsGaussian.memLp_dual _ L 2 (by norm_num)
  have h2 : ∫ z, ⟪a, z⟫ ^ 2 ∂stdGaussian E = ‖a‖ ^ 2 := by
    have hv := variance_dual_stdGaussian L
    rw [variance_of_integral_eq_zero hmem.aemeasurable (integral_strongDual_stdGaussian L),
      show ‖L‖ = ‖a‖ from innerSL_apply_norm ℝ a] at hv
    simpa only [hLz] using hv
  have habs : MemLp (fun z => |⟪a, z⟫|) 2 (stdGaussian E) := by
    simpa only [Real.norm_eq_abs, hLz] using hmem.norm
  have h := sq_norm_integral_le_integral_sq_norm habs
  simp only [Real.norm_eq_abs, sq_abs, h2] at h
  exact le_of_sq_le_sq h (norm_nonneg a)

/-- A function with `‖f z‖ ≤ A + B |⟪a, z⟫|` is integrable under the standard Gaussian, with
`‖∫ f‖ ≤ A + B ‖a‖`. -/
theorem integrable_and_norm_integral_stdGaussian_le_of_le_abs_inner {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G}
    (hf : AEStronglyMeasurable f (stdGaussian E)) {a : E} {A B : ℝ} (hB : 0 ≤ B)
    (hbd : ∀ z, ‖f z‖ ≤ A + B * |⟪a, z⟫|) :
    Integrable f (stdGaussian E) ∧ ‖∫ z, f z ∂stdGaussian E‖ ≤ A + B * ‖a‖ := by
  have habs : Integrable (fun z => |⟪a, z⟫|) (stdGaussian E) :=
    ((IsGaussian.memLp_dual (stdGaussian E) (innerSL ℝ a) 1 (by norm_num)).integrable
      le_rfl).abs
  have hmaj : Integrable (fun z => A + B * |⟪a, z⟫|) (stdGaussian E) :=
    (integrable_const A).add (habs.const_mul B)
  refine ⟨hmaj.mono' hf (ae_of_all _ hbd),
    (norm_integral_le_of_norm_le hmaj (ae_of_all _ hbd)).trans ?_⟩
  rw [integral_add (integrable_const A) (habs.const_mul B)]
  simp only [integral_const, probReal_univ, one_smul, integral_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (integral_abs_inner_stdGaussian_le a) hB)

/-- **A rescaled standard Gaussian is Lebesgue measure tilted by a quadratic.** For `a > 0`, the
law of `g / √a`, `g ∼ stdGaussian E` (the centered Gaussian of variance `1 / a`), is the
probability measure with density proportional to `exp (-a ‖x‖² / 2)`. -/
theorem ProbabilityTheory.map_inv_sqrt_smul_stdGaussian_eq_tilted_volume {a : ℝ} (ha : 0 < a) :
    (stdGaussian E).map (fun g => (Real.sqrt a)⁻¹ • g) =
      (volume : Measure E).tilted fun x => -(a * ‖x‖ ^ 2 / 2) := by
  have hI : ∫ x : E, Real.exp (-(a * ‖x‖ ^ 2 / 2)) =
      (2 * Real.pi / a) ^ ((finrank ℝ E : ℝ) / 2) := by
    have := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) (b := a / 2) (by positivity)
    rw [show Real.pi / (a / 2) = 2 * Real.pi / a by field_simp] at this
    rw [← this]
    congr 1
    funext x
    congr 1
    ring
  rw [map_inv_sqrt_smul_stdGaussian_eq_withDensity ha, Measure.tilted, hI]
  congr 1
  funext x
  congr 1
  have h : (2 * Real.pi / a) ^ ((finrank ℝ E : ℝ) / 2) =
      ((a / (2 * Real.pi)) ^ ((finrank ℝ E : ℝ) / 2))⁻¹ := by
    rw [← Real.inv_rpow (by positivity), inv_div]
  rw [h, div_inv_eq_mul, mul_comm]

/-- **The standard Gaussian is Lebesgue measure tilted by `-‖x‖² / 2`.** -/
theorem ProbabilityTheory.stdGaussian_eq_tilted_volume :
    stdGaussian E = (volume : Measure E).tilted fun x => -(‖x‖ ^ 2 / 2) := by
  simpa only [Real.sqrt_one, inv_one, one_smul, Measure.map_id', one_mul] using
    ProbabilityTheory.map_inv_sqrt_smul_stdGaussian_eq_tilted_volume (E := E) one_pos

/-- **Moving a function between the base measure and the energy.** For a base measure `μ` and
`f, g` with `exp f`, `exp g` integrable, `(μ.tilted f).tilted U = (μ.tilted g).tilted (U + f - g)`.
With `f = -a ‖x‖² / 2`, `g = -a' ‖x‖² / 2` and `μ` Lebesgue measure this is the statement that
Gaussians of variances `1 / a` and `1 / a'` are quadratic tilts of each other
(`ProbabilityTheory.tilted_map_inv_sqrt_smul_stdGaussian_eq`); the same holds for products of
`gaussianReal 0 w` through `Measure.pi` and `pi_gaussianReal_zero_eq_volume_tilted`. -/
theorem MeasureTheory.tilted_tilted_eq_tilted_tilted {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ} (hf : Integrable (fun x => Real.exp (f x)) μ)
    (hg : Integrable (fun x => Real.exp (g x)) μ) (U : α → ℝ) :
    (μ.tilted f).tilted U = (μ.tilted g).tilted fun x => U x + f x - g x := by
  rw [tilted_tilted hf, tilted_tilted hg]
  congr 1
  funext x
  simp only [Pi.add_apply]
  ring

/-- `MeasureTheory.tilted_tilted_eq_tilted_tilted` with the integrability hypotheses replaced by
the nonvanishing of the two tilted measures (a tilted measure is `0` when the exponential is not
integrable), for instance because both are probability measures. -/
theorem MeasureTheory.tilted_tilted_eq_tilted_tilted_of_ne_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ} (hf : μ.tilted f ≠ 0) (hg : μ.tilted g ≠ 0) (U : α → ℝ) :
    (μ.tilted f).tilted U = (μ.tilted g).tilted fun x => U x + f x - g x :=
  tilted_tilted_eq_tilted_tilted (by_contra fun h => hf (tilted_of_not_integrable h))
    (by_contra fun h => hg (tilted_of_not_integrable h)) U

/-- **Gaussians of different variances are quadratic tilts of each other.** For `a, a' > 0`, the
Gaussian of variance `1 / a` tilted by `U` is the Gaussian of variance `1 / a'` tilted by
`U - (a - a') ‖x‖² / 2`, on any finite-dimensional real inner product space. -/
theorem ProbabilityTheory.tilted_map_inv_sqrt_smul_stdGaussian_eq {a a' : ℝ} (ha : 0 < a)
    (ha' : 0 < a') (U : E → ℝ) :
    ((stdGaussian E).map fun g => (Real.sqrt a)⁻¹ • g).tilted U =
      ((stdGaussian E).map fun g => (Real.sqrt a')⁻¹ • g).tilted
        fun x => U x - (a - a') / 2 * ‖x‖ ^ 2 := by
  have hint (b : ℝ) (hb : 0 < b) : Integrable (fun x : E => Real.exp (-(b * ‖x‖ ^ 2 / 2))) := by
    refine (integrable_exp_neg_mul_sq_norm_add_inner (E := E) (b := b / 2) (by positivity)
      0).congr (ae_of_all _ fun x => ?_)
    simp only [inner_zero_left, add_zero]
    congr 1
    ring
  rw [map_inv_sqrt_smul_stdGaussian_eq_tilted_volume ha,
    map_inv_sqrt_smul_stdGaussian_eq_tilted_volume ha',
    tilted_tilted_eq_tilted_tilted (hint a ha) (hint a' ha')]
  congr 1
  funext x
  ring

/-- The standard Gaussian integral over a measurable set, of a function valued in any real normed
space, as a Lebesgue integral against `exp (-‖v‖² / 2)`. -/
theorem setIntegral_smul_exp_neg_half_sq_norm {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {C : Set E} (hC : MeasurableSet C) (g : E → V) :
    ∫ v in C, Real.exp (-(‖v‖ ^ 2 / 2)) • g v =
      (π / (1 / 2)) ^ ((finrank ℝ E : ℝ) / 2) • ∫ v in C, g v ∂stdGaussian E := by
  have h := integral_smul_exp_neg_mul_sq_norm (E := E) (by norm_num : (0 : ℝ) < 1 / 2)
    (C.indicator g)
  rw [show Real.sqrt (2 * (1 / 2)) = 1 by norm_num, inv_one] at h
  simp only [one_smul] at h
  rw [← integral_indicator hC, ← integral_indicator hC, ← h]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  have e : -(1 / 2 : ℝ) * ‖v‖ ^ 2 = -(‖v‖ ^ 2 / 2) := by ring
  by_cases hv : v ∈ C
  · simp only [Set.indicator_of_mem hv, e]
  · simp [hv]

/-- **Conditioning a standard Gaussian on a measurable set** is the probability measure with
density proportional to `exp (-‖v‖² / 2)` on that set; the observable is valued in any real
normed space. -/
theorem integral_tilted_restrict_neg_half_sq_norm_eq_smul {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {C : Set E} (hC : MeasurableSet C) (f : E → V) :
    ∫ v, f v ∂((volume.restrict C).tilted fun v => -(‖v‖ ^ 2 / 2)) =
      ((stdGaussian E).real C)⁻¹ • ∫ v in C, f v ∂stdGaussian E := by
  have h1 := setIntegral_smul_exp_neg_half_sq_norm hC (fun _ : E => (1 : ℝ))
  simp only [smul_eq_mul, mul_one, setIntegral_const] at h1
  have h2 : ∀ Z : ℝ, ∫ v in C, (Real.exp (-(‖v‖ ^ 2 / 2)) / Z) • f v =
      Z⁻¹ • ∫ v in C, Real.exp (-(‖v‖ ^ 2 / 2)) • f v := fun Z => by
    rw [← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [smul_smul, div_eq_inv_mul]
  have hK : (π / (1 / 2)) ^ ((finrank ℝ E : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  simp only [integral_tilted, h2, h1]
  rw [setIntegral_smul_exp_neg_half_sq_norm hC f, smul_smul, mul_inv_rev,
    inv_mul_cancel_right₀ hK]

/-- **Conditioning a standard Gaussian on a measurable set** is the probability measure with
density proportional to `exp (-‖v‖² / 2)` on that set. -/
theorem integral_tilted_restrict_neg_half_sq_norm {C : Set E} (hC : MeasurableSet C)
    (f : E → ℝ) :
    ∫ v, f v ∂((volume.restrict C).tilted fun v => -(‖v‖ ^ 2 / 2)) =
      (∫ v in C, f v ∂stdGaussian E) / (stdGaussian E).real C := by
  rw [integral_tilted_restrict_neg_half_sq_norm_eq_smul hC f, smul_eq_mul, inv_mul_eq_div]

section NonpositivePerturbation

variable {U : E → ℝ} {κ : ℝ}

/-- For `U ≤ 0` the weight `exp (U v - κ ‖v‖² + ⟪a, v⟫)` is integrable. -/
theorem integrable_exp_add_neg_mul_sq_norm_add_inner (hU : Measurable U) (hU0 : ∀ v, U v ≤ 0)
    (hκ : 0 < κ) (a : E) :
    Integrable fun v : E => Real.exp (U v - κ * ‖v‖ ^ 2 + ⟪a, v⟫) := by
  refine Integrable.mono' (integrable_exp_neg_mul_sq_norm_add_inner hκ a)
    (by fun_prop : Measurable fun v : E =>
      Real.exp (U v - κ * ‖v‖ ^ 2 + ⟪a, v⟫)).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  linarith [hU0 v]

/-- **Talagrand, Lemma 3.1.5.** If `U ≤ 0` and `μ` has density proportional to
`exp (U v - κ ‖v‖² + ⟪a, v⟫)`, with normalizer `Z`, then
`∫ exp (κ ‖v‖² / 2) dμ ≤ Z⁻¹ (2 π / κ) ^ (d / 2) exp (‖a‖² / (2 κ))`.
Integrability is part of the conclusion. -/
theorem integral_exp_half_sq_norm_tilted_le (hU : Measurable U) (hU0 : ∀ v, U v ≤ 0)
    (hκ : 0 < κ) (a : E) :
    Integrable (fun v : E => Real.exp (κ / 2 * ‖v‖ ^ 2))
        (volume.tilted fun v => U v - κ * ‖v‖ ^ 2 + ⟪a, v⟫) ∧
      ∫ v, Real.exp (κ / 2 * ‖v‖ ^ 2)
          ∂(volume.tilted fun v => U v - κ * ‖v‖ ^ 2 + ⟪a, v⟫) ≤
        (∫ v : E, Real.exp (U v - κ * ‖v‖ ^ 2 + ⟪a, v⟫))⁻¹ *
          ((2 * π / κ) ^ ((finrank ℝ E : ℝ) / 2) * Real.exp (‖a‖ ^ 2 / (2 * κ))) := by
  set W : E → ℝ := fun v => U v - κ * ‖v‖ ^ 2 + ⟪a, v⟫ with hW
  set Z : ℝ := ∫ v, Real.exp (W v) with hZ
  have hWi : Integrable fun v => Real.exp (W v) :=
    integrable_exp_add_neg_mul_sq_norm_add_inner hU hU0 hκ a
  have hZ0 : 0 < Z := integral_exp_pos hWi
  have hκ2 : 0 < κ / 2 := by positivity
  have hdom := integrable_exp_neg_mul_sq_norm_add_inner hκ2 a
  have hpt : ∀ v, Real.exp (W v) * Real.exp (κ / 2 * ‖v‖ ^ 2) ≤
      Real.exp (-(κ / 2) * ‖v‖ ^ 2 + ⟪a, v⟫) := fun v => by
    rw [← Real.exp_add, Real.exp_le_exp, hW]
    linarith [hU0 v]
  have hprod : Integrable fun v => Real.exp (W v) * Real.exp (κ / 2 * ‖v‖ ^ 2) :=
    Integrable.mono' hdom (by fun_prop : Measurable fun v : E =>
        Real.exp (U v - κ * ‖v‖ ^ 2 + ⟪a, v⟫) *
          Real.exp (κ / 2 * ‖v‖ ^ 2)).aestronglyMeasurable (ae_of_all _ fun v => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hpt v)
  refine ⟨(integrable_tilted_iff hWi _).2 (by simpa only [smul_eq_mul] using hprod), ?_⟩
  rw [integral_tilted]
  have e : ∀ v, (Real.exp (W v) / Z) • Real.exp (κ / 2 * ‖v‖ ^ 2) =
      Z⁻¹ * (Real.exp (W v) * Real.exp (κ / 2 * ‖v‖ ^ 2)) := fun v => by
    rw [smul_eq_mul]; ring
  simp_rw [← hZ, e]
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ((integral_mono hprod hdom hpt).trans_eq ?_)
    (inv_nonneg.2 hZ0.le)
  rw [integral_exp_neg_mul_sq_norm_add_inner hκ2 a]
  congr 2
  · field_simp
  · congr 1
    ring

/-- **Jensen bound on the inverse normalizer** (model-free core of Talagrand, Lemma 3.1.6): if
`U ≤ 0` is measurable, `κ > 0`, and `z ↦ U (z / √(2 κ))` is integrable under `stdGaussian E`, then
`(∫ exp (U v - κ ‖v‖² + ⟪a, v⟫))⁻¹ ≤ (κ / π) ^ (d / 2) exp (-𝔼 U (z / √(2 κ)))`. -/
theorem inv_integral_exp_add_neg_mul_sq_norm_add_inner_le (hU : Measurable U)
    (hU0 : ∀ v, U v ≤ 0) (hκ : 0 < κ) (a : E)
    (hUi : Integrable (fun z : E => U ((Real.sqrt (2 * κ))⁻¹ • z)) (stdGaussian E)) :
    (∫ v : E, Real.exp (U v - κ * ‖v‖ ^ 2 + ⟪a, v⟫))⁻¹ ≤
      (κ / π) ^ ((finrank ℝ E : ℝ) / 2) *
        Real.exp (-(∫ z : E, U ((Real.sqrt (2 * κ))⁻¹ • z) ∂stdGaussian E)) := by
  have hm : AEMeasurable (fun z : E => (√(2 * κ))⁻¹ • z) (stdGaussian E) := by fun_prop
  have hUν : Integrable U ((stdGaussian E).map fun z => (√(2 * κ))⁻¹ • z) :=
    (integrable_map_measure hU.aestronglyMeasurable hm).2 hUi
  have ha : Integrable (fun v => ⟪a, v⟫) ((stdGaussian E).map fun z => (√(2 * κ))⁻¹ • z) := by
    simpa using integrable_inner_pow_map_inv_sqrt_smul_stdGaussian (2 * κ) a 1
  have ha0 : ∫ v, ⟪a, v⟫ ∂(stdGaussian E).map (fun z => (√(2 * κ))⁻¹ • z) = 0 := by
    simpa using integral_inner_pow_map_inv_sqrt_smul_stdGaussian (2 * κ) a 1
  have hψ := integrable_exp_add_neg_mul_sq_norm_add_inner hU hU0 hκ a
  have hJ := exp_integral_le_mul_integral_exp_of_le_add_sq_norm (by positivity : 0 < 2 * κ) 0 hψ
    (hUν.add ha) fun v => by
      simp only [zero_add, Pi.add_apply]
      linarith
  simp only [Pi.add_apply] at hJ
  have hsum := integral_add hUν ha
  rw [ha0, add_zero, integral_map hm hU.aestronglyMeasurable] at hsum
  rw [hsum, mul_div_mul_left _ _ two_ne_zero] at hJ
  rwa [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _),
    inv_mul_le_iff₀ (integral_exp_pos hψ), mul_comm (∫ v, _)]

/-- **Exponential moment of a quadratically confined Gibbs measure** (combining Lemma 3.1.5 and
the Jensen normalizer bound): if `U ≤ 0` is measurable, `κ > 0`, and `z ↦ U (z / √(2 κ))` is
integrable under `stdGaussian E`, then
`⟨exp (κ ‖v‖² / 2)⟩ ≤ 2 ^ (d / 2) exp (‖a‖² / (2 κ) - 𝔼 U (z / √(2 κ)))`. -/
theorem integral_exp_half_sq_norm_tilted_le_two_rpow (hU : Measurable U) (hU0 : ∀ v, U v ≤ 0)
    (hκ : 0 < κ) (a : E)
    (hUi : Integrable (fun z : E => U ((Real.sqrt (2 * κ))⁻¹ • z)) (stdGaussian E)) :
    Integrable (fun v : E => Real.exp (κ / 2 * ‖v‖ ^ 2))
        (volume.tilted fun v => U v - κ * ‖v‖ ^ 2 + ⟪a, v⟫) ∧
      ∫ v, Real.exp (κ / 2 * ‖v‖ ^ 2)
          ∂(volume.tilted fun v => U v - κ * ‖v‖ ^ 2 + ⟪a, v⟫) ≤
        (2 : ℝ) ^ ((finrank ℝ E : ℝ) / 2) *
          Real.exp (‖a‖ ^ 2 / (2 * κ) -
            ∫ z : E, U ((Real.sqrt (2 * κ))⁻¹ • z) ∂stdGaussian E) := by
  obtain ⟨hi, hle⟩ := integral_exp_half_sq_norm_tilted_le hU hU0 hκ a
  refine ⟨hi, hle.trans ?_⟩
  refine (mul_le_mul_of_nonneg_right
    (inv_integral_exp_add_neg_mul_sq_norm_add_inner_le hU hU0 hκ a hUi)
    (by positivity)).trans_eq ?_
  have hpow : (κ / π) ^ ((finrank ℝ E : ℝ) / 2) * (2 * π / κ) ^ ((finrank ℝ E : ℝ) / 2) =
      (2 : ℝ) ^ ((finrank ℝ E : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  calc (κ / π) ^ ((finrank ℝ E : ℝ) / 2) *
        Real.exp (-(∫ z : E, U ((Real.sqrt (2 * κ))⁻¹ • z) ∂stdGaussian E)) *
        ((2 * π / κ) ^ ((finrank ℝ E : ℝ) / 2) * Real.exp (‖a‖ ^ 2 / (2 * κ)))
      = ((κ / π) ^ ((finrank ℝ E : ℝ) / 2) * (2 * π / κ) ^ ((finrank ℝ E : ℝ) / 2)) *
          (Real.exp (‖a‖ ^ 2 / (2 * κ)) *
            Real.exp (-(∫ z : E, U ((Real.sqrt (2 * κ))⁻¹ • z) ∂stdGaussian E))) := by ring
    _ = (2 : ℝ) ^ ((finrank ℝ E : ℝ) / 2) *
          Real.exp (‖a‖ ^ 2 / (2 * κ) -
            ∫ z : E, U ((Real.sqrt (2 * κ))⁻¹ • z) ∂stdGaussian E) := by
        rw [hpow, ← Real.exp_add, sub_eq_add_neg]

/-- **The exponential moment for a ridge potential:** let `u k ≤ 0` be measurable functions of one
real variable with `-(A k + B |x|) ≤ u k x`, and let `c ≥ 0`. For the potential
`U x = ∑ k, u k ⟪v k, x⟫ - c ⟪e, x⟫²`, the bound of `integral_exp_half_sq_norm_tilted_le_two_rpow`
is explicit in `A`, `B`, `c` and the norms of `v k`, `e` and `a`. -/
theorem integral_exp_half_sq_norm_tilted_ridge_le {ι : Type*} [Fintype ι] (hκ : 0 < κ)
    {u : ι → ℝ → ℝ} (hu : ∀ k, Measurable (u k)) (hu0 : ∀ k x, u k x ≤ 0) {A : ι → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hub : ∀ k x, -(A k + B * |x|) ≤ u k x) {c : ℝ} (hc : 0 ≤ c) (v : ι → E)
    (e a : E) :
    Integrable (fun x : E => Real.exp (κ / 2 * ‖x‖ ^ 2)) (volume.tilted fun x =>
        ((∑ k, u k ⟪v k, x⟫) - c * ⟪e, x⟫ ^ 2) - κ * ‖x‖ ^ 2 + ⟪a, x⟫) ∧
      ∫ x, Real.exp (κ / 2 * ‖x‖ ^ 2) ∂(volume.tilted fun x =>
          ((∑ k, u k ⟪v k, x⟫) - c * ⟪e, x⟫ ^ 2) - κ * ‖x‖ ^ 2 + ⟪a, x⟫) ≤
        (2 : ℝ) ^ ((finrank ℝ E : ℝ) / 2) * Real.exp (‖a‖ ^ 2 / (2 * κ) + ((∑ k, A k) +
          B * ((Real.sqrt (2 * κ))⁻¹ * ∑ k, ‖v k‖) + c * (‖e‖ ^ 2 / (2 * κ)))) := by
  set s : ℝ := (Real.sqrt (2 * κ))⁻¹ with hs
  have hs0 : 0 ≤ s := by positivity
  have hk (k : ι) := integrable_and_norm_integral_stdGaussian_le_of_le_abs_inner
    (f := fun z : E => u k ⟪v k, s • z⟫) (a := v k) (A := A k) (B := B * s)
    ((hu k).comp (by fun_prop)).aestronglyMeasurable (by positivity) fun z => by
      rw [Real.norm_of_nonpos (hu0 _ _), neg_le]
      refine le_of_eq_of_le ?_ (hub k _)
      rw [real_inner_smul_right, abs_mul, abs_of_nonneg hs0, mul_assoc]
  have he2 (z : E) : ⟪e, s • z⟫ ^ 2 = (2 * κ)⁻¹ * (⟪e, z⟫ * ⟪e, z⟫) := by
    have hs2 : s ^ 2 = (2 * κ)⁻¹ := by rw [hs, inv_pow, Real.sq_sqrt (by positivity)]
    rw [real_inner_smul_right, mul_pow, hs2, sq ⟪e, z⟫]
  have heL : MemLp (fun z : E => ⟪e, z⟫) 2 (stdGaussian E) :=
    IsGaussian.memLp_dual (stdGaussian E) (innerSL ℝ e) 2 (by norm_num)
  have hei : Integrable (fun z : E => ⟪e, s • z⟫ ^ 2) (stdGaussian E) := by
    simp only [he2]
    exact (heL.integrable_mul heL).const_mul _
  have heI : ∫ z : E, ⟪e, s • z⟫ ^ 2 ∂stdGaussian E = ‖e‖ ^ 2 / (2 * κ) := by
    simp only [he2]
    rw [integral_const_mul, integral_inner_mul_inner_stdGaussian, real_inner_self_eq_norm_sq,
      inv_mul_eq_div]
  have hsi := integrable_finsetSum Finset.univ fun k _ => (hk k).1
  obtain ⟨h1, h2⟩ := integral_exp_half_sq_norm_tilted_le_two_rpow
    (U := fun x => (∑ k, u k ⟪v k, x⟫) - c * ⟪e, x⟫ ^ 2)
    ((Finset.measurable_sum _ fun k _ => (hu k).comp (by fun_prop)).sub (by fun_prop))
    (fun x => sub_nonpos.2 ((Finset.sum_nonpos fun k _ => hu0 k _).trans (by positivity))) hκ a
    (hsi.sub (hei.const_mul c))
  refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))⟩
  rw [integral_sub hsi (hei.const_mul c), integral_finsetSum _ fun k _ => (hk k).1,
    integral_const_mul, heI]
  have h3 : -(∑ k, ∫ z : E, u k ⟪v k, s • z⟫ ∂stdGaussian E) ≤
      (∑ k, A k) + B * (s * ∑ k, ‖v k‖) := by
    rw [← Finset.sum_neg_distrib, ← mul_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ => (neg_le_abs _).trans (hk k).2
  linarith only [h3]

end NonpositivePerturbation
