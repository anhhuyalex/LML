/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianClassRecurrence
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein

/-!
# Moments of the one-dimensional marginals of a standard Gaussian

For `g ∼ stdGaussian E` and `a : E`, the variable `⟪a, g⟫` is a centered real Gaussian of variance
`‖a‖²`. We record its first four moments (all integrable), together with the real moments
`E y² = 1`, `E y⁴ = 3` of the standard normal law and the second moment
`E (b + c y)² = (b + c m)² + c² v` for `y ∼ N(m, v)`.
-/

@[expose] public section

open MeasureTheory Module ProbabilityTheory
open scoped RealInnerProductSpace NNReal

namespace ProbabilityTheory

/-- `E y² = 1` for `y ∼ N(0, 1)`. -/
theorem integral_sq_gaussianReal_zero_one : ∫ y : ℝ, y ^ 2 ∂gaussianReal 0 1 = 1 := by
  simpa using integral_pow_add_two_gaussianReal 0

/-- `E y⁴ = 3` for `y ∼ N(0, 1)`. -/
theorem integral_pow_four_gaussianReal_zero_one : ∫ y : ℝ, y ^ 4 ∂gaussianReal 0 1 = 3 := by
  have := integral_pow_add_two_gaussianReal 2
  rw [integral_sq_gaussianReal_zero_one] at this
  norm_num at this
  exact this

/-- A standard Gaussian variable has a third absolute moment, which is at most `2`. -/
theorem integrable_abs_pow_three_gaussianReal_and_le :
    Integrable (fun x => |x| ^ 3) (gaussianReal 0 1) ∧ ∫ x, |x| ^ 3 ∂gaussianReal 0 1 ≤ 2 := by
  have i2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 2 (by simp)).integrable_sq
  have i4 : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 1) := by
    refine ((memLp_id_gaussianReal' (μ := 0) (v := 1) 4 (by simp)).integrable_norm_pow
      (by norm_num)).congr (ae_of_all _ fun x => ?_)
    simp [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ x ^ 4)]
  have hle : ∀ x : ℝ, |x| ^ 3 ≤ (x ^ 2 + x ^ 4) / 2 := fun x => by
    have e2 := sq_abs x
    have e4 : |x| ^ 4 = x ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg |x|) (sq_nonneg (|x| - 1))]
  have i3 : Integrable (fun x : ℝ => |x| ^ 3) (gaussianReal 0 1) :=
    ((i2.add i4).div_const 2).mono' (by fun_prop) (ae_of_all _ fun x => by
      simpa using hle x)
  refine ⟨i3, (integral_mono i3 ((i2.add i4).div_const 2) hle).trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_div, integral_add i2 i4, integral_pow_four_gaussianReal_zero_one,
    integral_sq_gaussianReal_zero_one]
  norm_num

/-- The second moment of an affine function of a Gaussian: for `z ∼ N(m, v)`,
`E (b + c z)² = (b + c m)² + c² v`. -/
theorem integral_add_mul_sq_gaussianReal (b c m : ℝ) (v : ℝ≥0) :
    ∫ z, (b + c * z) ^ 2 ∂(gaussianReal m v) = (b + c * m) ^ 2 + c ^ 2 * v := by
  have hz : Integrable (fun z : ℝ => z) (gaussianReal m v) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hz2 : Integrable (fun z : ℝ => z ^ 2) (gaussianReal m v) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have h1 : Integrable (fun z : ℝ => b ^ 2 + 2 * b * c * z) (gaussianReal m v) :=
    (integrable_const _).add (hz.const_mul _)
  have h2 : Integrable (fun z : ℝ => c ^ 2 * z ^ 2) (gaussianReal m v) := hz2.const_mul _
  have h3 : Integrable (fun z : ℝ => 2 * b * c * z) (gaussianReal m v) := hz.const_mul _
  have e : (fun z : ℝ => (b + c * z) ^ 2) = fun z => b ^ 2 + 2 * b * c * z + c ^ 2 * z ^ 2 := by
    funext z; ring
  rw [e, integral_add h1 h2, integral_add (integrable_const _) h3,
    integral_const_mul (2 * b * c)]
  simp only [integral_const_mul, integral_const, integral_id_gaussianReal, probReal_univ, one_smul,
    TauCeti.Probability.integral_sq_gaussianReal]
  ring

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **One-dimensional marginals of a standard Gaussian, as a rescaled standard normal.** For
`g ∼ stdGaussian E`, `⟪a, g⟫` has the law of `‖a‖ * y` with `y ∼ N(0, 1)`. -/
theorem map_inner_stdGaussian_eq_map_mul (a : E) :
    (stdGaussian E).map (fun g => ⟪a, g⟫) = (gaussianReal 0 1).map (fun y => ‖a‖ * y) := by
  simp_rw [real_inner_comm _ a]
  rw [TauCeti.Probability.map_inner_stdGaussian, gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext
    simp

/-- Integrals of functions of `⟪a, g⟫` under `stdGaussian E` reduce to the real law; the
function is valued in any real normed space. -/
theorem integral_comp_inner_stdGaussian {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : E) {f : ℝ → F} (hf : AEStronglyMeasurable f
    ((gaussianReal 0 1).map (fun y => ‖a‖ * y))) :
    ∫ g, f ⟪a, g⟫ ∂stdGaussian E = ∫ y, f (‖a‖ * y) ∂gaussianReal 0 1 := by
  rw [← integral_map (φ := fun y : ℝ => ‖a‖ * y) (by fun_prop) hf,
    ← map_inner_stdGaussian_eq_map_mul a,
    integral_map (by fun_prop) (map_inner_stdGaussian_eq_map_mul a ▸ hf)]

/-- Every power of `⟪a, g⟫` is integrable under `stdGaussian E`. -/
theorem integrable_inner_pow_stdGaussian (a : E) (k : ℕ) :
    Integrable (fun g => ⟪a, g⟫ ^ k) (stdGaussian E) := by
  have h : Integrable (fun y : ℝ => (‖a‖ * y) ^ k) (gaussianReal 0 1) := by
    simp_rw [mul_pow]
    exact (TauCeti.integrable_pow_gaussianReal 0 1 k).const_mul _
  have hm : Integrable (fun t : ℝ => t ^ k) ((stdGaussian E).map (fun g => ⟪a, g⟫)) := by
    rw [map_inner_stdGaussian_eq_map_mul,
      integrable_map_measure (by fun_prop) (by fun_prop : AEMeasurable (fun y : ℝ => ‖a‖ * y) _)]
    exact h
  exact (integrable_map_measure (by fun_prop : AEStronglyMeasurable (fun t : ℝ => t ^ k) _)
    (by fun_prop : AEMeasurable (fun g : E => ⟪a, g⟫) _)).1 hm

/-- `E ⟪a, g⟫ ^ k = ‖a‖ ^ k E y ^ k`. -/
theorem integral_inner_pow_stdGaussian (a : E) (k : ℕ) :
    ∫ g, ⟪a, g⟫ ^ k ∂stdGaussian E = ‖a‖ ^ k * ∫ y : ℝ, y ^ k ∂gaussianReal 0 1 := by
  rw [integral_comp_inner_stdGaussian a (f := fun t => t ^ k) (by fun_prop)]
  simp_rw [mul_pow]
  exact integral_const_mul _ _

/-- A measurable function of exponential growth of a real Gaussian variable is in every `Lᵖ`. -/
theorem HasGaussianLaw.memLp_comp_of_abs_le_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasGaussianLaw X P) {f : ℝ → ℝ} (hf : Measurable f) {C c : ℝ}
    (hC : ∀ t, |f t| ≤ C * Real.exp (c * |t|)) {p : ENNReal} (hp : p ≠ ⊤) :
    MemLp (fun ω => f (X ω)) p P := by
  have := hX.isProbabilityMeasure
  have hm : AEStronglyMeasurable (fun ω => f (X ω)) P :=
    (hf.comp_aemeasurable hX.aemeasurable).aestronglyMeasurable
  have he : ∀ q : ENNReal, q ≠ 0 → q ≠ ⊤ → MemLp (fun ω => Real.exp (c * |X ω|)) q P := by
    intro q h0 hq
    have hme : AEStronglyMeasurable (fun ω => Real.exp (c * |X ω|)) P :=
      ((by fun_prop : Measurable fun t : ℝ => Real.exp (c * |t|)).comp_aemeasurable
        hX.aemeasurable).aestronglyMeasurable
    refine (integrable_norm_rpow_iff hme h0 hq).1
      ((hX.integrable_exp_mul_norm (q.toReal * c)).congr (.of_forall fun ω => ?_))
    simp only [Real.norm_eq_abs, Real.abs_exp, ← Real.exp_mul]
    ring_nf
  have he' : MemLp (fun ω => Real.exp (c * |X ω|)) p P := by
    rcases eq_or_ne p 0 with rfl | h0
    · exact (he 1 one_ne_zero ENNReal.one_ne_top).mono_exponent zero_le
    · exact he p h0 hp
  refine he'.of_le_mul (c := C) hm (.of_forall fun ω => ?_)
  simpa only [Real.norm_eq_abs, Real.abs_exp] using hC (X ω)

/-- Shifting a function of exponential growth keeps its rate. -/
theorem abs_comp_add_le_exp {f : ℝ → ℝ} {C c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ t, |f t| ≤ C * Real.exp (c * |t|)) (b t : ℝ) :
    |f (t + b)| ≤ C * Real.exp (c * |b|) * Real.exp (c * |t|) := by
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (hf 0)
  refine (hf _).trans ?_
  rw [mul_assoc, ← Real.exp_add, ← mul_add, add_comm |b|]
  gcongr
  exact abs_add_le _ _

/-- Products of functions of exponential growth add the rates. -/
theorem abs_mul_le_exp {x y t K c : ℝ} (hx : |x| ≤ K * Real.exp (c * |t|))
    (hy : |y| ≤ K * Real.exp (c * |t|)) : |x * y| ≤ K ^ 2 * Real.exp (2 * c * |t|) := by
  rw [abs_mul, show K ^ 2 * Real.exp (2 * c * |t|)
    = (K * Real.exp (c * |t|)) * (K * Real.exp (c * |t|)) by
      rw [mul_mul_mul_comm, ← Real.exp_add, sq]; ring_nf]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

/-- **Gaussian integration by parts for two linear forms**:
`𝔼[⟪u, g⟫ F ⟪a, g⟫] = ⟪u, a⟫ 𝔼[F' ⟪a, g⟫]` for `F` and `F'` of exponential growth. -/
theorem integral_inner_mul_comp_inner_stdGaussian (u a : E) {F F' : ℝ → ℝ}
    (hF : ∀ x, HasDerivAt F (F' x) x) {C c D d : ℝ} (hC : ∀ x, |F x| ≤ C * Real.exp (c * |x|))
    (hD : ∀ x, |F' x| ≤ D * Real.exp (d * |x|)) :
    ∫ g, ⟪u, g⟫ * F ⟪a, g⟫ ∂stdGaussian E = ⟪u, a⟫ * ∫ g, F' ⟪a, g⟫ ∂stdGaussian E := by
  have hWX : HasGaussianLaw (fun g : E => (⟪u, g⟫, ⟪a, g⟫)) (stdGaussian E) :=
    (IsGaussian.hasGaussianLaw_id (μ := stdGaussian E)).map_fun
      ((innerSL ℝ u).prod (innerSL ℝ a))
  have hfd (x : ℝ) : fderiv ℝ F x = (1 : ℝ →L[ℝ] ℝ).smulRight (F' x) :=
    (hF x).hasFDerivAt.fderiv
  have h := integral_smul_comp_eq_integral_fderiv_apply hWX
    (integral_strongDual_stdGaussian (innerSL ℝ u))
    (fun x => (hF x).differentiableAt) (C := C) (c := c) (D := D) (d := d)
    (fun x => by simpa only [Real.norm_eq_abs] using hC x) fun x => by
      rw [hfd, ContinuousLinearMap.norm_smulRight_apply]
      simpa using hD x
  simp only [smul_eq_mul] at h
  rw [h, integral_inner_mul_inner_stdGaussian, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun g => by simp [hfd])

end Inner

/-- A unit vector built without the `j`-th of several independent standard Gaussian vectors has a
bounded fourth moment against it. -/
theorem lintegral_inner_pow_four_pi_stdGaussian_le {E κ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype κ] [DecidableEq κ] (j : κ) {F : (κ → E) → E} (hF : Measurable F)
    (hFj : ∀ g y, F (Function.update g j y) = F g) (hF1 : ∀ g, ‖F g‖ ≤ 1) :
    ∫⁻ g, ENNReal.ofReal (inner ℝ (F g) (g j) ^ 4) ∂(Measure.pi fun _ : κ => stdGaussian E) ≤ 3
    := by
  have hm : Measurable fun g : κ → E => ENNReal.ofReal (inner ℝ (F g) (g j) ^ 4) := by
    have h : Measurable fun g : κ → E => inner ℝ (F g) (g j) :=
      Measurable.inner hF (measurable_pi_apply j)
    exact (h.pow_const 4).ennreal_ofReal
  refine (lintegral_le_of_lmarginal_le (μ := fun _ : κ => stdGaussian E) {j} hm
    (measurable_const (a := (3 : ENNReal))) fun g => ?_).trans (by simp)
  simp only [lmarginal_singleton, Function.update_self, hFj, lintegral_const, measure_univ,
    mul_one]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_inner_pow_stdGaussian (F g) 4)
    (ae_of_all _ fun y => by positivity), integral_inner_pow_stdGaussian,
    integral_pow_four_gaussianReal_zero_one]
  exact (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left zero_le_three
    (pow_le_one₀ (norm_nonneg _) (hF1 g)))).trans_eq (by simp)

end ProbabilityTheory
