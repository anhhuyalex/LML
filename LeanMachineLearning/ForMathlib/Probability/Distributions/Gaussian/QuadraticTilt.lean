/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BoundedTilted
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianPiLinearForm
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ScaledStdGaussian
public import LeanMachineLearning.ForMathlib.Probability.StdGaussianRadial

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
* `hasDerivAt_integral_tilted_sum_comp_inner_line`: differentiation of `⟨F⟩` along a line of the
  vectors defining the density proportional to
  `exp (∑ k, u ⟪v k, σ⟫ - κ ‖σ‖² + ⟪a, σ⟫)`.
* `integrable_exp_add_neg_mul_sq_norm_add_inner` and
  `integral_exp_half_sq_norm_tilted_le`: for a nonpositive perturbation `U`, the density
  proportional to `exp (U v - κ ‖v‖² + ⟪a, v⟫)` satisfies
  `∫ exp (κ ‖v‖² / 2) ≤ Z⁻¹ (2 π / κ) ^ (d / 2) exp (‖a‖² / (2 κ))`
  (Talagrand, *Spin Glasses*, Vol. I, Lemma 3.1.5).
* `inv_integral_exp_add_neg_mul_sq_norm_add_inner_le` and
  `integral_exp_half_sq_norm_tilted_le_two_rpow`: Jensen lower bound on the normalizer `Z` and
  dimension-free-scale exponential moment `⟨exp (κ ‖v‖² / 2)⟩ ≤ 2^{d/2} exp (‖a‖² / (2 κ) - 𝔼 U)`.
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
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg h0.le, Real.rpow_natCast,
    ← div_eq_mul_inv, le_div_iff₀ (pow_pos h0 _), mul_right_comm, ← pow_add]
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
  · rw [integral_const_mul, ← hTe.integral_map (fun z => Real.exp (-s * ‖z - c‖ ^ 2)), hmap,
      integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
      integral_sub_right_eq_self (fun z => Real.exp (-s * ‖z‖ ^ 2)) c,
      GaussianFourier.integral_rexp_neg_mul_sq_norm hs, smul_eq_mul, mul_assoc]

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
    ← Real.mul_rpow (by positivity) (by positivity),
    show π / b * (2 * b / (2 * π)) = 1 by field_simp, Real.one_rpow, one_smul]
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
  rw [integral_add (integrable_const A) (habs.const_mul B), integral_const, probReal_univ,
    one_smul, integral_const_mul]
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
  rw [integral_tilted, h2, setIntegral_smul_exp_neg_half_sq_norm hC f, h1, smul_smul]
  have hK : (π / (1 / 2)) ^ ((finrank ℝ E : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  congr 1
  rw [mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ hK, one_mul]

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
  set c : ℝ := (Real.sqrt (2 * κ))⁻¹
  set Y : E → ℝ := fun z => U (c • z) + ⟪a, c • z⟫
  have hZ : ∫ v : E, Real.exp (U v - κ * ‖v‖ ^ 2 + ⟪a, v⟫) =
      (π / κ) ^ ((finrank ℝ E : ℝ) / 2) * ∫ z : E, Real.exp (Y z) ∂stdGaussian E := by
    have e : ∀ v : E, Real.exp (U v - κ * ‖v‖ ^ 2 + ⟪a, v⟫) =
        Real.exp (U v + ⟪a, v⟫) * Real.exp (-κ * ‖v‖ ^ 2) := fun v => by
      rw [← Real.exp_add]; congr 1; ring
    simp_rw [e]
    exact integral_mul_exp_neg_mul_sq_norm hκ (fun v : E => Real.exp (U v + ⟪a, v⟫))
  have hai : Integrable (fun z : E => ⟪a, c • z⟫) (stdGaussian E) := by
    simp_rw [real_inner_smul_right]
    exact ((IsGaussian.memLp_dual (stdGaussian E) (innerSL ℝ a) 1
      (by norm_num)).integrable le_rfl).const_mul c
  have ha0 : ∫ z : E, ⟪a, c • z⟫ ∂stdGaussian E = 0 := by
    have h0 : ∫ z : E, ⟪a, z⟫ ∂stdGaussian E = 0 := integral_strongDual_stdGaussian (innerSL ℝ a)
    simp_rw [real_inner_smul_right]
    rw [integral_const_mul, h0, mul_zero]
  have hYi : Integrable Y (stdGaussian E) := hUi.add hai
  have hexpi : Integrable (fun z : E => Real.exp (Y z)) (stdGaussian E) := by
    have hYm : Measurable Y := (hU.comp (measurable_id.const_smul c)).add
      (by fun_prop : Measurable fun z : E => ⟪a, c • z⟫)
    refine (integrable_exp_inner_stdGaussian (c • a)).mono' hYm.exp.aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp, real_inner_smul_left,
      ← real_inner_smul_right]
    exact add_le_of_nonpos_left (hU0 _)
  have hJ : Real.exp (∫ z : E, U (c • z) ∂stdGaussian E) ≤
      ∫ z : E, Real.exp (Y z) ∂stdGaussian E := by
    have h1 := ConvexOn.map_integral_le convexOn_exp Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ => Set.mem_univ _) hYi hexpi
    have h2 : ∫ z : E, Y z ∂stdGaussian E = ∫ z : E, U (c • z) ∂stdGaussian E := by
      dsimp only [Y]
      rw [integral_add hUi hai, ha0, add_zero]
    rwa [h2] at h1
  have hZlow : (π / κ) ^ ((finrank ℝ E : ℝ) / 2) *
      Real.exp (∫ z : E, U (c • z) ∂stdGaussian E) ≤
        ∫ v : E, Real.exp (U v - κ * ‖v‖ ^ 2 + ⟪a, v⟫) := by
    rw [hZ]
    exact mul_le_mul_of_nonneg_left hJ (Real.rpow_nonneg (by positivity) _)
  have hpos : 0 < (π / κ) ^ ((finrank ℝ E : ℝ) / 2) *
      Real.exp (∫ z : E, U (c • z) ∂stdGaussian E) :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)
  refine (inv_anti₀ hpos hZlow).trans_eq ?_
  rw [mul_inv, ← Real.exp_neg, ← Real.inv_rpow (by positivity), inv_div]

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

end NonpositivePerturbation

section RidgePotential

variable {ι : Type*} [Fintype ι]

/-- **Differentiation of a Gibbs average along a line of the parameters.** Let the density be
proportional to `exp (∑ k, u k ⟪v k, σ⟫ - κ ‖σ‖² + ⟪a, σ⟫)`, with every `u k` differentiable,
bounded above, and `|u k'| ≤ D`. For an observable of polynomial growth, `r ↦ ⟨F⟩` along
`(v + r w, a + r c)` has derivative `⟨F X⟩ - ⟨F⟩ ⟨X⟩` at `t`, where
`X σ = ∑ k, u k' ⟪v k + t w k, σ⟫ ⟪w k, σ⟫ + ⟪c, σ⟫`. -/
theorem hasDerivAt_integral_tilted_sum_comp_inner_line {κ : ℝ} (hκ : 0 < κ) {u : ι → ℝ → ℝ}
    (hu : ∀ k, Differentiable ℝ (u k)) {B₀ : ℝ} (hu0 : ∀ k x, u k x ≤ B₀) {D : ℝ}
    (hD : ∀ k x, |deriv (u k) x| ≤ D)
    (v w : ι → E) (a c : E) {F : E → ℝ} (hF : Measurable F) {C : ℝ} {m : ℕ}
    (hFb : ∀ σ, |F σ| ≤ C * (1 + ‖σ‖) ^ m) (t : ℝ) :
    HasDerivAt (fun r : ℝ => ∫ σ, F σ ∂(volume.tilted fun σ =>
        (∑ k, u k ⟪v k + r • w k, σ⟫) - κ * ‖σ‖ ^ 2 + ⟪a + r • c, σ⟫))
      ((∫ σ, F σ * ((∑ k, deriv (u k) ⟪v k + t • w k, σ⟫ * ⟪w k, σ⟫) + ⟪c, σ⟫)
          ∂(volume.tilted fun σ =>
            (∑ k, u k ⟪v k + t • w k, σ⟫) - κ * ‖σ‖ ^ 2 + ⟪a + t • c, σ⟫)) -
        (∫ σ, F σ ∂(volume.tilted fun σ =>
            (∑ k, u k ⟪v k + t • w k, σ⟫) - κ * ‖σ‖ ^ 2 + ⟪a + t • c, σ⟫)) *
          ∫ σ, (∑ k, deriv (u k) ⟪v k + t • w k, σ⟫ * ⟪w k, σ⟫) + ⟪c, σ⟫
            ∂(volume.tilted fun σ =>
              (∑ k, u k ⟪v k + t • w k, σ⟫) - κ * ‖σ‖ ^ 2 + ⟪a + t • c, σ⟫)) t := by
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (hFb 0)
  have hum (k : ι) : Measurable (u k) := (hu k).continuous.measurable
  set e : ℝ → E → ℝ := fun r σ =>
    (∑ k, u k ⟪v k + r • w k, σ⟫) - κ * ‖σ‖ ^ 2 + ⟪a + r • c, σ⟫ with he
  set X : ℝ → E → ℝ := fun r σ =>
    (∑ k, deriv (u k) ⟪v k + r • w k, σ⟫ * ⟪w k, σ⟫) + ⟪c, σ⟫ with hX
  set L : ℝ := D * (∑ k, ‖w k‖) + ‖c‖ with hL
  set R : ℝ := ‖a‖ + (|t| + 1) * ‖c‖ with hR
  have hXb : ∀ r σ, |X r σ| ≤ L * ‖σ‖ := fun r σ => by
    have h1 : |∑ k, deriv (u k) ⟪v k + r • w k, σ⟫ * ⟪w k, σ⟫| ≤ D * (∑ k, ‖w k‖) * ‖σ‖ := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul, mul_assoc]
      exact mul_le_mul (hD k _) (abs_real_inner_le_norm _ _) (abs_nonneg _)
        ((abs_nonneg _).trans (hD k 0))
    rw [hX, hL, add_mul]
    exact (abs_add_le _ _).trans (add_le_add h1 (abs_real_inner_le_norm _ _))
  set S : ℝ := Fintype.card ι * B₀ with hS
  have hconf : ∀ r ∈ Metric.ball t 1, ∀ σ : E, e r σ ≤ S + R * ‖σ‖ - κ * ‖σ‖ ^ 2 :=
      fun r hr σ => by
    have hr' : |r| ≤ |t| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hr
      have := abs_sub_abs_le_abs_sub r t
      linarith
    have h1 : ∑ k, u k ⟪v k + r • w k, σ⟫ ≤ S :=
      (Finset.sum_le_sum fun k _ => hu0 k _).trans_eq (by simp [hS])
    have h2 : ⟪a + r • c, σ⟫ ≤ R * ‖σ‖ := by
      refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hr' (norm_nonneg _)
    simp only [he]
    linarith
  set b : E → ℝ := fun σ => (1 + C) * Real.exp (S + (R + L + m) ^ 2 / (2 * κ)) *
    Real.exp (-(κ / 2) * ‖σ‖ ^ 2) with hb
  have hbi : Integrable b := by
    have := integrable_exp_neg_mul_sq_norm_add_inner (E := E) (half_pos hκ) 0
    simp only [inner_zero_left, add_zero] at this
    exact this.const_mul _
  have hder : ∀ (σ : E) (r : ℝ), HasDerivAt (fun q => e q σ) (X r σ) r := fun σ r => by
    have hlin : ∀ x y : E, HasDerivAt (fun q : ℝ => ⟪x + q • y, σ⟫) ⟪y, σ⟫ r := fun x y => by
      have e : (fun q : ℝ => ⟪x + q • y, σ⟫) = fun q => ⟪x, σ⟫ + q * ⟪y, σ⟫ := by
        funext q
        rw [inner_add_left, real_inner_smul_left]
      rw [e]
      simpa using ((hasDerivAt_id r).mul_const ⟪y, σ⟫).const_add ⟪x, σ⟫
    have hsum : HasDerivAt (fun q => ∑ k, u k ⟪v k + q • w k, σ⟫)
        (∑ k, deriv (u k) ⟪v k + r • w k, σ⟫ * ⟪w k, σ⟫) r :=
      HasDerivAt.fun_sum fun k _ => (hu k _).hasDerivAt.comp r (hlin (v k) (w k))
    exact (hsum.sub_const (κ * ‖σ‖ ^ 2)).add (hlin a c)
  have hem : ∀ r, Measurable (e r) := fun r => by
    refine Measurable.add (Measurable.sub ?_ (by fun_prop)) (by fun_prop)
    exact Finset.measurable_sum _ fun k _ => (hum k).comp (by fun_prop)
  have hXm : Measurable (X t) := by
    refine Measurable.add (Finset.measurable_sum _ fun k _ => ?_) (by fun_prop)
    exact ((measurable_deriv (u k)).comp (by fun_prop : Measurable fun σ : E =>
      ⟪v k + t • w k, σ⟫)).mul (by fun_prop)
  refine hasDerivAt_integral_tilted_of_envelope (μ := volume) (s := Metric.ball t 1) (e := e)
    (e' := X) (Metric.ball_mem_nhds t one_pos) (fun r _ => hem r) hXm hF hbi
    (fun r hr σ => ?_) (fun σ r _ => hder σ r)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, ‖σ‖ = s := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ norm_nonneg _
  have h1 : 1 + |F σ| ≤ (1 + C) * Real.exp (m * s) := by
    have h2 : (1 + s) ^ m ≤ Real.exp (m * s) := by
      rw [Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp s]) m
    have h3 : 1 + |F σ| ≤ (1 + C) * (1 + s) ^ m := by
      have := hFb σ
      rw [hs] at this
      rw [add_mul, one_mul]
      exact add_le_add (one_le_pow₀ (le_add_of_nonneg_right hs0)) this
    exact h3.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
  have h4 : 1 + |X r σ| ≤ Real.exp (L * s) :=
    hs ▸ (add_le_add le_rfl (hXb r σ)).trans ((add_comm _ _).trans_le (Real.add_one_le_exp _))
  have h5 : e r σ ≤ S + R * s - κ * s ^ 2 := hs ▸ hconf r hr σ
  refine (mul_le_mul (mul_le_mul h1 h4 (by positivity) (by positivity))
    (Real.exp_le_exp.2 h5) (Real.exp_pos _).le (by positivity)).trans ?_
  rw [hb]
  simp only
  rw [hs, mul_assoc (1 + C), mul_assoc (1 + C), mul_assoc (1 + C), ← Real.exp_add,
    ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by linarith)
  have hsq : (R + L + m) * s ≤ (R + L + m) ^ 2 / (2 * κ) + κ / 2 * s ^ 2 := by
    have h0 : 0 ≤ (κ * s - (R + L + m)) ^ 2 / (2 * κ) :=
      div_nonneg (sq_nonneg _) (by positivity)
    have e : (κ * s - (R + L + m)) ^ 2 / (2 * κ) =
        (R + L + m) ^ 2 / (2 * κ) + κ / 2 * s ^ 2 - (R + L + m) * s := by
      field_simp
      ring
    linarith
  nlinarith

end RidgePotential
