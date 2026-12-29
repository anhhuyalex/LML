/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.DerivUpdate
import LeanMachineLearning.ForMathlib.Analysis.Convex.ConcaveSum
import LeanMachineLearning.ForMathlib.Analysis.Convex.LogConcaveMarginal
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.ProductTiltedMarginal
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.LogConcaveSublevel
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate
import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcave.ConcaveTilt
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AEStronglyMeasurableDeriv
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.QuadraticTilt

/-!
# The mean and the third moment of one coordinate under a concave energy

Let `s` be Gaussian with the mean `m` and the variance `v`, let `y` be independent of `s` with a law
`ν` that has the Prékopa-Leindler property, and let the energy `V s y` be jointly concave. Under the
Gibbs measure with the density `exp V`, the third absolute moment of `s` is at most
`(K (1 + |m| + |c|)) ^ 3`. Here `K` depends only on `v`, and `c` is the average of `∂ V / ∂ s` at
`s = 0` under the Gibbs measure of the variable `y` alone. So the number `c` does not depend on the
coordinate `s`, and the bound does not depend on the size of the derivatives of `V` or on the
dimension.

By the Prékopa-Leindler inequality the law of `s` has the density `exp f` with a concave `f`, with
respect to its Gaussian law, and `f' 0 = c`. So the statement is one-dimensional.

The same argument with Lebesgue measure as the law of the coordinate and a quadratic energy bounds
the mean of the coordinate.

## Main results

* `MeasureTheory.abs_integral_fst_tilted_prod_le_of_concaveOn`: the mean of one coordinate, the
  general form of Talagrand's Eq. (3.86).
* `ProbabilityTheory.hasPrekopaLeindler_gaussianReal`: the Prékopa-Leindler inequality for a
  Gaussian measure on `ℝ`.
* `MeasureTheory.concaveOn_log_integral_exp_prod_right`: the logarithm of a marginal of a
  log-concave density is concave, for every measure with the Prékopa-Leindler property.
* `ProbabilityTheory.exists_integral_abs_pow_three_tilted_gaussianReal_le`: the third moment in
  dimension one.
* `ProbabilityTheory.exists_integral_abs_fst_pow_three_tilted_prod_le`: the third moment of one
  coordinate.
* `ProbabilityTheory.exists_integral_abs_apply_pow_three_tilted_pi_le`: the same for an energy
  `∑ p, u p (a p ⬝ᵥ σ)` and a product measure.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses I*, Springer, 2011], Section 3.2.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace MeasureTheory

/-- **The logarithm of a marginal of a log-concave density is concave.** The measure `ν` has the
Prékopa-Leindler property, for example a Gaussian measure or a product of such measures. -/
theorem concaveOn_log_integral_exp_prod_right {E F : Type*} [MeasurableSpace E] [AddCommMonoid E]
    [Module ℝ E] [MeasurableSpace F] [AddCommMonoid F] [Module ℝ F] {ν : Measure F} [NeZero ν]
    (hν : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ) {V : E × F → ℝ}
    (hV : ConcaveOn ℝ univ V) (hVm : Measurable V)
    (hi : ∀ x, Integrable (fun y => Real.exp (V (x, y))) ν) :
    ConcaveOn ℝ univ fun x => Real.log (∫ y, Real.exp (V (x, y)) ∂ν) := by
  have e (x : E) : ENNReal.ofReal (∫ y, Real.exp (V (x, y)) ∂ν) =
      ∫⁻ y, ENNReal.ofReal (Real.exp (V (x, y))) ∂ν :=
    ofReal_integral_eq_lintegral_ofReal (hi x) (ae_of_all _ fun _ => (Real.exp_pos _).le)
  have h := (TauCeti.logConcave_ofReal_exp_iff.2 hV).lintegral_prod_right hν
    hVm.exp.ennreal_ofReal
  simp only [← e] at h
  refine (h.concaveOn_log_toReal convex_univ (fun x _ => ?_) fun _ _ => ENNReal.ofReal_ne_top).congr
    fun x _ => ?_
  · exact (ENNReal.ofReal_pos.2 (integral_exp_pos (hi x))).ne'
  · simp only [ENNReal.toReal_ofReal (integral_exp_pos (hi x)).le]

/-- A tilted measure under a measure-preserving map, which need not be invertible: the image of the
tilt by `f ∘ T` is the tilt by `f` of the image. -/
theorem MeasurePreserving.map_tilted_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {T : α → β} (hT : MeasurePreserving T μ ν) {f : β → ℝ}
    (hf : Measurable f) : (μ.tilted fun a => f (T a)).map T = ν.tilted f := by
  ext s hs
  have hZ : ∫ a, Real.exp (f (T a)) ∂μ = ∫ b, Real.exp (f b) ∂ν := by
    rw [← hT.map_eq, integral_map hT.measurable.aemeasurable hf.exp.aestronglyMeasurable]
  rw [Measure.map_apply hT.measurable hs, tilted_apply' _ _ (hT.measurable hs),
    tilted_apply' _ _ hs, hZ]
  exact hT.setLIntegral_comp_preimage hs (hf.exp.div_const _).ennreal_ofReal

/-- **The mean of one coordinate under a log-concave Gibbs measure.** The energy of the pair
`(x, ρ)` is `∑ k, u k (a k ρ + c k x) + V ρ - κ x² + d x`, with concave functions `u k ≤ 0` that
have bounded derivatives, linear forms `a k` and a concave function `V`. The mean of `x` is at most
`(2 κ)^{-1/2} + |f' + d| / (2 κ)`. Here `f' = ∑ k, c k ⟨u k' (a k ρ)⟩`, with the average for the
Gibbs measure of the variable `ρ` alone, so `f'` is linear in the numbers `c k`. This is the general
form of Talagrand's Eq. (3.86). -/
theorem abs_integral_fst_tilted_prod_le_of_concaveOn {ι A : Type*} [Fintype ι] [AddCommGroup A]
    [Module ℝ A] [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousSMul ℝ A] [T2Space A]
    [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A] {μ : Measure A}
    [μ.IsAddHaarMeasure] [SFinite μ] {u : ι → ℝ → ℝ} (hu : ∀ k, ConcaveOn ℝ univ (u k))
    (hu0 : ∀ k x, u k x ≤ 0) (hud : ∀ k, Differentiable ℝ (u k)) {D : ℝ}
    (hD : ∀ k x, |deriv (u k) x| ≤ D) (a : ι → A →ₗ[ℝ] ℝ) (c : ι → ℝ) {V : A → ℝ}
    (hV : ConcaveOn ℝ univ V) (hVi : Integrable (fun ρ => Real.exp (V ρ)) μ) {κ : ℝ} (hκ : 0 < κ)
    (d : ℝ) :
    |∫ p, p.1 ∂((volume : Measure ℝ).prod μ).tilted fun p =>
        (∑ k, u k (a k p.2 + c k * p.1)) + V p.2 + (d * p.1 - κ * p.1 ^ 2)| ≤
      √(2 * κ)⁻¹ + |(∑ k, c k * ∫ ρ, deriv (u k) (a k ρ)
        ∂(μ.tilted fun ρ => (∑ k, u k (a k ρ)) + V ρ)) + d| / (2 * κ) := by
  have ham (k : ι) : Measurable (a k) := (a k).continuous_of_finiteDimensional.measurable
  have hum (k : ι) : Measurable (u k) := (hud k).continuous.measurable
  have hUm : Measurable fun p : ℝ × A => Real.exp (∑ k, u k (a k p.2 + c k * p.1)) :=
    (Finset.measurable_sum _ fun k _ => (hum k).comp (by fun_prop)).exp
  have hslice (x : ℝ) : Integrable (fun ρ => Real.exp ((∑ k, u k (a k ρ + c k * x)) + V ρ)) μ := by
    simp only [Real.exp_add]
    exact hVi.bdd_mul (c := 1)
      (hUm.comp measurable_prodMk_left).aestronglyMeasurable (ae_of_all _ fun ρ => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact Finset.sum_nonpos fun k _ => hu0 k _)
  have hquad : Integrable fun x : ℝ => Real.exp (d * x - κ * x ^ 2) := by
    refine (integrable_exp_neg_mul_sq_norm_add_inner hκ d).congr (ae_of_all _ fun x => ?_)
    simp only [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
    ring_nf
  have hE : Integrable (fun p : ℝ × A => Real.exp ((∑ k, u k (a k p.2 + c k * p.1)) + V p.2 +
      (d * p.1 - κ * p.1 ^ 2))) (volume.prod μ) := by
    refine ((hquad.mul_prod hVi).bdd_mul (c := 1)
      (f := fun p : ℝ × A => Real.exp (∑ k, u k (a k p.2 + c k * p.1))) hUm.aestronglyMeasurable
      (ae_of_all _ fun p => ?_)).congr (ae_of_all _ fun p => ?_)
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact Finset.sum_nonpos fun k _ => hu0 k _
    · simp only [Real.exp_add]
      ring
  -- the logarithm of the partition function of `ρ` is a concave function of `x`
  have hf : ConcaveOn ℝ univ fun x =>
      Real.log (∫ ρ, Real.exp ((∑ k, u k (a k ρ + c k * x)) + V ρ) ∂μ) := by
    refine concaveOn_log_integral_exp μ
      (F := fun p : A × ℝ => (∑ k, u k (a k p.1 + c k * p.2)) + V p.1) ?_ hslice
    refine ((ConcaveOn.sum convex_univ Finset.univ fun k _ =>
      (hu k).comp_linearMap ((a k).coprod (c k • LinearMap.id))).add
        (hV.comp_linearMap (LinearMap.fst ℝ A ℝ))).congr fun p _ => ?_
    simp
  have h := abs_integral_volume_tilted_concave_sub_mul_sq_le hf
    (hasDerivAt_log_integral_exp_sum_comp_add_mul_indexed hud hu0 hD ham c hVi) hκ d
  -- and it is the density of the law of `x`
  have hmarg (x : ℝ) : Real.log (∫ ρ, Real.exp ((∑ k, u k (a k ρ + c k * x)) + V ρ +
      (d * x - κ * x ^ 2)) ∂μ) =
      Real.log (∫ ρ, Real.exp ((∑ k, u k (a k ρ + c k * x)) + V ρ) ∂μ) - κ * x ^ 2 + d * x := by
    simp only [Real.exp_add _ (d * x - κ * x ^ 2)]
    rw [integral_mul_const, Real.log_mul (integral_exp_pos (hslice x)).ne' (Real.exp_pos _).ne',
      Real.log_exp]
    ring
  simp only [← hmarg, mul_zero, add_zero] at h
  rwa [← map_fst_tilted_prod hE, integral_map measurable_fst.aemeasurable (by fun_prop)] at h

end MeasureTheory

namespace ProbabilityTheory

/-- **The Prékopa-Leindler inequality for a Gaussian measure on `ℝ`.** -/
theorem hasPrekopaLeindler_gaussianReal (m : ℝ) (v : ℝ≥0) ⦃θ : ℝ⦄ (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (gaussianReal m v).HasPrekopaLeindler θ := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [gaussianReal_zero_var]
    exact Measure.hasPrekopaLeindler_dirac _ _
  rw [gaussianReal_of_var_ne_zero _ hv]
  refine (TauCeti.Real.hasPrekopaLeindler_volume h0 h1).withDensity h0 h1
    (measurable_gaussianPDF m v) ?_
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have e : gaussianPDF m v = fun x => ENNReal.ofReal
      (Real.exp (-(x - m) ^ 2 / (2 * v) + Real.log (√(2 * Real.pi * v))⁻¹)) := by
    funext x
    rw [Real.exp_add, Real.exp_log (by positivity), mul_comm]
    exact congrFun (gaussianPDF_def m v) x
  rw [e, TauCeti.logConcave_ofReal_exp_iff]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  obtain rfl : a = 1 - b := by linarith
  have h : 0 ≤ (1 - b) * b * (x - y) ^ 2 / (2 * v) := by positivity
  have e2 : -((1 - b) * x + b * y - m) ^ 2 / (2 * v) = (1 - b) * (-(x - m) ^ 2 / (2 * v)) +
      b * (-(y - m) ^ 2 / (2 * v)) + (1 - b) * b * (x - y) ^ 2 / (2 * v) := by
    field_simp; ring
  simp only [smul_eq_mul]
  rw [e2]
  linarith

/-- A tilt of the Gaussian measure `𝒩(m, v)` as a tilt of Lebesgue measure. -/
theorem tilted_gaussianReal_eq_tilted_volume {v : ℝ≥0} (hv : v ≠ 0) (m : ℝ) (f : ℝ → ℝ) :
    (gaussianReal m v).tilted f =
      (volume : Measure ℝ).tilted fun x => f x - (2 * v : ℝ)⁻¹ * x ^ 2 + (v : ℝ)⁻¹ * m * x := by
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have h := volume_tilted_mul_sub_mul_sq_eq_gaussianReal (inv_pos.2 hv') ((v : ℝ)⁻¹ * m)
  rw [mul_div_cancel_left₀ m (inv_ne_zero hv'.ne'), inv_inv, Real.toNNReal_coe] at h
  have hi : Integrable (fun x : ℝ => Real.exp ((v : ℝ)⁻¹ * m * x - (v : ℝ)⁻¹ * x ^ 2 / 2)) := by
    by_contra hc
    rw [tilted_of_not_integrable hc] at h
    exact IsProbabilityMeasure.ne_zero (gaussianReal m v) h.symm
  rw [← h, tilted_tilted hi]
  congr 1
  funext x
  simp only [Pi.add_apply]
  field_simp
  ring

/-- The third absolute moment at `0` from the fourth moment at `a`. -/
private theorem integral_abs_pow_three_le_of_integrable_sub_pow_four {G : Measure ℝ}
    [IsProbabilityMeasure G] {a : ℝ} (h : Integrable (fun x => (x - a) ^ 4) G) :
    Integrable (fun x => |x| ^ 3) G ∧
      ∫ x, |x| ^ 3 ∂G ≤ 4 * (1 + ∫ x, (x - a) ^ 4 ∂G + |a| ^ 3) := by
  have hpt (x : ℝ) : |x| ^ 3 ≤ 4 * (1 + (x - a) ^ 4 + |a| ^ 3) := by
    have h1 : |x| ≤ |x - a| + |a| := by simpa using abs_add_le (x - a) a
    have h2 := pow_le_pow_left₀ (abs_nonneg x) h1 3
    have h3 : |x - a| ^ 3 ≤ 1 + (x - a) ^ 4 := by
      rw [← (by decide : Even 4).pow_abs]
      rcases le_total |x - a| 1 with h | h
      · linarith [pow_le_one₀ (n := 3) (abs_nonneg _) h, pow_nonneg (abs_nonneg (x - a)) 4]
      · linarith [pow_le_pow_right₀ h (by norm_num : 3 ≤ 4)]
    have h4 : (|x - a| + |a|) ^ 3 ≤ 4 * (|x - a| ^ 3 + |a| ^ 3) := by
      nlinarith [mul_nonneg (add_nonneg (abs_nonneg (x - a)) (abs_nonneg a))
        (sq_nonneg (|x - a| - |a|))]
    linarith
  have hi : Integrable (fun x => 1 + (x - a) ^ 4) G := (integrable_const _).add h
  have hbi : Integrable (fun x => 4 * (1 + (x - a) ^ 4 + |a| ^ 3)) G :=
    (hi.add (integrable_const _)).const_mul _
  have hi3 : Integrable (fun x : ℝ => |x| ^ 3) G :=
    hbi.mono' (by fun_prop) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpt x)
  refine ⟨hi3, (integral_mono hi3 hbi hpt).trans_eq ?_⟩
  rw [integral_const_mul, integral_add hi (integrable_const _),
    integral_add (integrable_const _) h]
  simp

/-- **The mean of a concave tilt of a Gaussian measure on `ℝ`.** If `f` is concave and
differentiable, then the mean of the measure with the density `exp f` with respect to `𝒩(m, v)` is
at most `(1 + √v + v) (1 + |m| + |f' 0|)` in absolute value. -/
theorem abs_integral_tilted_gaussianReal_le_of_concaveOn {v : ℝ≥0} (hv : v ≠ 0) (m : ℝ)
    {f f' : ℝ → ℝ} (hf : ConcaveOn ℝ univ f) (hfd : ∀ x, HasDerivAt f (f' x) x) :
    |∫ x, x ∂(gaussianReal m v).tilted f| ≤ (1 + √v + v) * (1 + |m| + |f' 0|) := by
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have hκ : (0 : ℝ) < (2 * v : ℝ)⁻¹ := by positivity
  rw [tilted_gaussianReal_eq_tilted_volume hv]
  refine (abs_integral_volume_tilted_concave_sub_mul_sq_le hf hfd hκ _).trans ?_
  have e1 : (2 * (2 * (v : ℝ))⁻¹)⁻¹ = v := by field_simp
  have e2 : |f' 0 + (v : ℝ)⁻¹ * m| / (2 * (2 * (v : ℝ))⁻¹) ≤ v * |f' 0| + |m| := by
    rw [div_eq_mul_inv, e1, mul_comm]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hv'.le).trans_eq ?_
    rw [abs_mul, abs_of_pos (inv_pos.2 hv')]
    field_simp
  rw [e1]
  refine (add_le_add le_rfl e2).trans ?_
  nlinarith [Real.sqrt_nonneg (v : ℝ), abs_nonneg m, abs_nonneg (f' 0),
    mul_nonneg (Real.sqrt_nonneg (v : ℝ)) (abs_nonneg m),
    mul_nonneg (Real.sqrt_nonneg (v : ℝ)) (abs_nonneg (f' 0)), mul_nonneg hv'.le (abs_nonneg m)]

/-- **The third moment of a concave tilt of a Gaussian measure on `ℝ`.** If `f` is concave and
differentiable, then the third absolute moment of the measure with the density `exp f` with respect
to `𝒩(m, v)` is at most `(K (1 + |m| + |f' 0|)) ^ 3`, where `K` depends only on `v`. -/
theorem exists_integral_abs_pow_three_tilted_gaussianReal_le {v : ℝ≥0} (hv : v ≠ 0) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (m : ℝ) (f f' : ℝ → ℝ), ConcaveOn ℝ univ f →
      (∀ x, HasDerivAt f (f' x) x) →
      Integrable (fun x => |x| ^ 3) ((gaussianReal m v).tilted f) ∧
      ∫ x, |x| ^ 3 ∂(gaussianReal m v).tilted f ≤ (K * (1 + |m| + |f' 0|)) ^ 3 := by
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  set K₁ : ℝ := 1 + √v + v with hK₁
  have hK₁1 : 1 ≤ K₁ := by rw [hK₁]; linarith [Real.sqrt_nonneg (v : ℝ)]
  obtain ⟨K, hK⟩ : ∃ K, K = 4 * (1 + 4096 * (v : ℝ) ^ 2) + 4 * K₁ ^ 3 := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by nlinarith [sq_nonneg (v : ℝ), pow_pos (zero_lt_one.trans_le hK₁1) 3]
  refine ⟨K, hK1, fun m f f' hf hfd => ?_⟩
  by_cases hint : Integrable (fun x => Real.exp (f x)) (gaussianReal m v)
  swap
  · rw [tilted_of_not_integrable hint]
    exact ⟨integrable_zero_measure, by rw [integral_zero_measure]; positivity⟩
  have hprob := isProbabilityMeasure_tilted hint
  set R : ℝ := 1 + |m| + |f' 0| with hR
  have hR1 : 1 ≤ R := by rw [hR]; linarith [abs_nonneg m, abs_nonneg (f' 0)]
  have hG := tilted_gaussianReal_eq_tilted_volume hv m f
  have hmean := abs_integral_tilted_gaussianReal_le_of_concaveOn hv m hf hfd
  rw [hG] at hprob hmean ⊢
  set G := (volume : Measure ℝ).tilted fun x => f x - (2 * v : ℝ)⁻¹ * x ^ 2 + (v : ℝ)⁻¹ * m * x
    with hGdef
  have hκ : (0 : ℝ) < (2 * v : ℝ)⁻¹ := by positivity
  have hconc : ConcaveOn ℝ univ fun z : ℝ =>
      (f z - (2 * v : ℝ)⁻¹ * z ^ 2 + (v : ℝ)⁻¹ * m * z) + (2 * v : ℝ)⁻¹ * ‖z‖ ^ 2 := by
    refine (hf.add ((LinearMap.mul ℝ ℝ ((v : ℝ)⁻¹ * m)).concaveOn convex_univ)).congr
      fun z _ => ?_
    simp only [Pi.add_apply, LinearMap.mul_apply_apply, Real.norm_eq_abs, sq_abs]
    ring
  have h4 := hconc.integral_sub_integral_pow_tilted_le (μ₀ := (volume : Measure ℝ)) hκ
    (f := fun x => x) (A := 1) LipschitzWith.id 2
  rw [← hGdef] at h4
  have h3 := integral_abs_pow_three_le_of_integrable_sub_pow_four h4.1
  refine ⟨h3.1, h3.2.trans ?_⟩
  have h5 : ∫ x, (x - ∫ y, y ∂G) ^ 4 ∂G ≤ 4096 * v ^ 2 := by
    refine h4.2.trans_eq ?_
    simp only [NNReal.coe_one, Nat.cast_ofNat]
    field_simp
    norm_num
  have h6 := pow_le_pow_left₀ (abs_nonneg _) hmean 3
  rw [mul_pow] at h6
  have hR3 : 1 ≤ R ^ 3 := one_le_pow₀ hR1
  calc 4 * (1 + ∫ x, (x - ∫ y, y ∂G) ^ 4 ∂G + |∫ y, y ∂G| ^ 3)
      ≤ 4 * (1 + 4096 * v ^ 2) + 4 * (K₁ ^ 3 * R ^ 3) := by linarith
    _ ≤ K * R ^ 3 := by nlinarith [sq_nonneg (v : ℝ)]
    _ ≤ K ^ 3 * R ^ 3 :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hK1 three_ne_zero) (by positivity)
    _ = (K * R) ^ 3 := (mul_pow _ _ _).symm

/-- **The third moment of one Gaussian coordinate under a concave energy.** The coordinate `s` has
the law `𝒩(m, v)`, the other variable has a law `ν` with the Prékopa-Leindler property, and the
energy `V` is jointly concave and bounded above, with a bounded derivative in `s`. The third
moment is at most `(K (1 + |m| + |c|)) ^ 3`. Here `K` depends only on `v`, and `c` is the average of
the derivative at `s = 0` under the Gibbs measure of the other variable. -/
theorem exists_integral_abs_fst_pow_three_tilted_prod_le {v : ℝ≥0} (hv : v ≠ 0) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {F : Type*} [MeasurableSpace F] [AddCommMonoid F] [Module ℝ F]
      {ν : Measure F} [IsProbabilityMeasure ν] (m : ℝ) {V V' : ℝ × F → ℝ} {A L : ℝ},
      (∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ) →
      ConcaveOn ℝ univ V → Measurable V → (∀ p, V p ≤ A) →
      (∀ p, |V' p| ≤ L) → (∀ s y, HasDerivAt (fun r => V (r, y)) (V' (s, y)) s) →
      Integrable (fun p => |p.1| ^ 3) (((gaussianReal m v).prod ν).tilted V) ∧
      ∫ p, |p.1| ^ 3 ∂((gaussianReal m v).prod ν).tilted V ≤
        (K * (1 + |m| + |∫ y, V' (0, y) ∂ν.tilted fun y => V (0, y)|)) ^ 3 := by
  obtain ⟨K, hK, h⟩ := exists_integral_abs_pow_three_tilted_gaussianReal_le hv
  refine ⟨K, hK, fun {F} _ _ _ {ν} _ m {V V' A L} hν hV hVm hA hL hd => ?_⟩
  have hexp (x : ℝ) : Integrable (fun y => Real.exp (V (x, y))) ν :=
    integrable_exp_of_ae_le (hVm.comp measurable_prodMk_left).aemeasurable
      (ae_of_all _ fun y => hA (x, y))
  have hf := concaveOn_log_integral_exp_prod_right hν hV hVm hexp
  have hfd (s : ℝ) := hasDerivAt_log_integral_exp_of_dominated (μ := ν) (E := fun r y => V (r, y))
    (E' := fun r y => V' (r, y)) (Metric.ball_mem_nhds s one_pos)
    (.of_forall fun r => (hVm.comp measurable_prodMk_left).exp.aestronglyMeasurable)
    (hexp s)
    (integrable_const (L * Real.exp A))
    (ae_of_all _ fun y r _ => abs_mul_exp_le (hL (r, y)) (hA (r, y)))
    (ae_of_all _ fun y r _ => hd r y)
  have h3 := h m _ _ hf hfd
  rw [← map_fst_tilted_prod (integrable_exp_of_ae_le hVm.aemeasurable (ae_of_all _ hA))] at h3
  refine ⟨(integrable_map_measure (by fun_prop) (by fun_prop)).1 h3.1, ?_⟩
  rw [integral_map (by fun_prop) (by fun_prop)] at h3
  exact h3.2

open scoped Matrix in
/-- An energy `∑ p, u p (a p ⬝ᵥ σ)` with concave functions `u p` is jointly concave in one
coordinate of `σ` and the other coordinates. -/
theorem concaveOn_sum_comp_dotProduct_update {P I : Type*} [Fintype P] [Fintype I] [DecidableEq I]
    {u : P → ℝ → ℝ} (hu : ∀ p, ConcaveOn ℝ univ (u p)) (a : P → I → ℝ) (i : I) :
    ConcaveOn ℝ univ fun q : ℝ × (I → ℝ) => ∑ p, u p (a p ⬝ᵥ Function.update q.2 i q.1) :=
  let Λ (p : P) : ℝ × (I → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun q => a p ⬝ᵥ Function.update q.2 i q.1
      map_add' := fun q q' => by
        rw [← dotProduct_add, ← Function.update_add]; rfl
      map_smul' := fun c q => by
        rw [RingHom.id_apply, ← dotProduct_smul, ← Function.update_smul]; rfl }
  ConcaveOn.sum convex_univ _ fun p _ => (hu p).comp_linearMap (Λ p)

open scoped Matrix in
/-- **The third moment of one Gaussian coordinate for an energy `∑ p, u p (a p ⬝ᵥ σ)`** with concave
functions `u p`. The coordinates of `σ` are independent, the coordinate `i` has the law `𝒩(m, v)`,
and the others have laws with the Prékopa-Leindler property. The number `c p` in the bound is the
average of the derivative of `u p` in the system without the coordinate `i`, so it does not depend
on the column `i` of the matrix `a`. The constant `K` depends only on `v`. -/
theorem exists_integral_abs_apply_pow_three_tilted_pi_le {v : ℝ≥0} (hv : v ≠ 0) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {P I : Type*} [Fintype P] [Fintype I] [DecidableEq I]
      {μ : I → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
      {i : I} {m : ℝ} {u u₁ : P → ℝ → ℝ} {A L : ℝ} (a : P → I → ℝ),
      (∀ j, ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → (μ j).HasPrekopaLeindler θ) →
      μ i = gaussianReal m v → (∀ p, ConcaveOn ℝ univ (u p)) →
      (∀ p t, HasDerivAt (u p) (u₁ p t) t) → (∀ p t, u p t ≤ A) → (∀ p t, |u₁ p t| ≤ L) →
      Integrable (fun σ => |σ i| ^ 3) ((Measure.pi μ).tilted fun σ => ∑ p, u p (a p ⬝ᵥ σ)) ∧
      ∫ σ, |σ i| ^ 3 ∂(Measure.pi μ).tilted (fun σ => ∑ p, u p (a p ⬝ᵥ σ)) ≤
        (K * (1 + |m| + |∑ p, a p i * ∫ σ, u₁ p (a p ⬝ᵥ Function.update σ i 0)
          ∂(Measure.pi μ).tilted fun σ => ∑ p, u p (a p ⬝ᵥ Function.update σ i 0)|)) ^ 3 := by
  obtain ⟨K, hK, h⟩ := exists_integral_abs_fst_pow_three_tilted_prod_le hv
  refine ⟨K, hK, fun {P I} _ _ _ {μ} _ {i m u u₁ A L} a hμ hi hu hd hA hL => ?_⟩
  have hum (p : P) : Measurable (u p) :=
    (continuous_iff_continuousAt.2 fun t => (hd p t).continuousAt).measurable
  have hum' (p : P) : Measurable (u₁ p) :=
    (stronglyMeasurable_of_forall_hasDerivAt (hd p)).measurable
  -- the coordinate `i` is replaced by an independent copy
  have hT : MeasurePreserving (fun q : ℝ × (I → ℝ) => Function.update q.2 i q.1)
      ((gaussianReal m v).prod (Measure.pi μ)) (Measure.pi μ) := by
    rw [← hi]
    exact (TauCeti.measurePreserving_update_prod_pi μ i).comp Measure.measurePreserving_swap
  have hE : Measurable fun σ : I → ℝ => ∑ p, u p (a p ⬝ᵥ σ) := by
    simp only [dotProduct]; fun_prop
  have hconc : ConcaveOn ℝ univ fun q : ℝ × (I → ℝ) =>
      ∑ p, u p (a p ⬝ᵥ Function.update q.2 i q.1) :=
    concaveOn_sum_comp_dotProduct_update hu a i
  have hmoment := h (ν := Measure.pi μ) m
    (V' := fun q => ∑ p, a p i * u₁ p (a p ⬝ᵥ Function.update q.2 i q.1))
    (A := ∑ _p : P, A) (L := ∑ p, |a p i| * L)
    (fun _ h0 h1 => Measure.HasPrekopaLeindler.pi fun j => hμ j h0 h1) hconc
    (hE.comp hT.measurable)
    (fun q => Finset.sum_le_sum fun p _ => hA p _)
    (fun q => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hL p _) (abs_nonneg _)))
    fun s y => (HasDerivAt.fun_sum fun p _ => (hd p _).comp s
      (hasDerivAt_dotProduct_update (a p) y i s)).congr_deriv
        (Finset.sum_congr rfl fun p _ => mul_comm _ _)
  have hmap := hT.map_tilted_comp hE
  rw [← hmap]
  have e : (fun q : ℝ × (I → ℝ) => |Function.update q.2 i q.1 i| ^ 3) = fun q => |q.1| ^ 3 := by
    simp
  have hm3 : Measurable fun σ : I → ℝ => |σ i| ^ 3 := by fun_prop
  refine ⟨(integrable_map_measure hm3.aestronglyMeasurable hT.measurable.aemeasurable).2 ?_, ?_⟩
  · rw [Function.comp_def, e]; exact hmoment.1
  rw [integral_map hT.measurable.aemeasurable hm3.aestronglyMeasurable, e]
  refine hmoment.2.trans_eq ?_
  have : IsFiniteMeasure ((Measure.pi μ).tilted fun σ =>
      ∑ p, u p (a p ⬝ᵥ Function.update σ i 0)) := inferInstance
  have hint (p : P) : Integrable (fun σ => a p i * u₁ p (a p ⬝ᵥ Function.update σ i 0))
      ((Measure.pi μ).tilted fun σ => ∑ p, u p (a p ⬝ᵥ Function.update σ i 0)) :=
    (Integrable.of_bound ((hum' p).comp (by simp only [dotProduct]; fun_prop)).aestronglyMeasurable
      L (ae_of_all _ fun y => hL p _)).const_mul _
  rw [integral_finsetSum _ fun p _ => hint p]
  simp only [integral_const_mul]

end ProbabilityTheory
