/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Probability.Moments.SecondMoment
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Measure.Tilted
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
public import Mathlib.Probability.Moments.Variance

/-!
# Line derivatives under an exponential tilt

Integration by parts for a Haar density proportional to `exp (-H)` gives
a lower bound on the variance in terms of the derivative along one direction.
The energy itself only needs a derivative along that direction.

If the second derivative of `H` is at most `c ‖v‖²` in every direction `v`, then the variance of `g`
is at least `c⁻¹` times the squared norm of the mean of the derivative of `g`
(`MeasureTheory.sq_norm_integral_fderiv_le_mul_variance`). The upper bound with the inverse of the
second derivative is in `ForMathlib/Probability/Moments/LogConcave/BrascampLieb.lean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ₀ : Measure E} [μ₀.IsAddHaarMeasure]

/-- Integration by parts for a line derivative of a vector-valued observable under a density
proportional to `exp (-H)`. The three tilted integrability hypotheses are the ones used in the
unnormalized identity. -/
theorem integral_lineDeriv_tilted_neg_eq_integral_smul
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H S : E → ℝ} {g g' : E → F} {v : E}
    (hH : ∀ x ∈ tsupport g, HasLineDerivAt ℝ H (S x) x v)
    (hg : ∀ x, HasLineDerivAt ℝ g (g' x) x v)
    (hZ : Integrable (fun x => Real.exp (-H x)) μ₀)
    (hgi : Integrable g (μ₀.tilted (-H)))
    (hdi : Integrable g' (μ₀.tilted (-H)))
    (hsi : Integrable (fun x => S x • g x) (μ₀.tilted (-H))) :
    (∫ x, g' x ∂(μ₀.tilted (-H))) = ∫ x, S x • g x ∂(μ₀.tilted (-H)) := by
  let w (x : E) := Real.exp (-H x)
  have hw (x : E) (hx : x ∈ tsupport g) : HasLineDerivAt ℝ w (-S x * w x) x v := by
    have h : HasDerivAt (fun t : ℝ => H (x + t • v)) (S x) 0 := hH x hx
    change HasDerivAt (fun t : ℝ => w (x + t • v)) (-S x * w x) 0
    simpa only [Pi.neg_apply, zero_smul, add_zero, w, mul_comm] using h.neg.exp
  have h₁ : Integrable (fun x => w x • g' x) μ₀ := by
    simpa only [Pi.neg_apply, w] using (integrable_tilted_iff hZ g').1 hdi
  have h₂ : Integrable (fun x => (-S x * w x) • g x) μ₀ := by
    refine ((integrable_tilted_iff hZ (fun x => S x • g x)).1 hsi).neg.congr
      (ae_of_all _ fun x => ?_)
    simp only [Pi.neg_apply, smul_smul, w, ← neg_smul]
    ring_nf
  have h₃ : Integrable (fun x => w x • g x) μ₀ := by
    simpa only [Pi.neg_apply, w] using (integrable_tilted_iff hZ g).1 hgi
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).flip) (μ := μ₀)
    (f := g) (f' := g') (g := w) (g' := fun x => -S x * w x)
    (by simpa using h₁) (by simpa using h₂) (by simpa using h₃) (fun x _ => hg x) hw
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply] at h
  have he : (∫ x, w x • g' x ∂μ₀) = ∫ x, w x • S x • g x ∂μ₀ := by
    rw [← neg_eq_iff_eq_neg.mpr h, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [smul_smul, ← neg_smul]
    ring_nf
  rw [integral_tilted, integral_tilted]
  simp only [div_eq_inv_mul, ← smul_smul, integral_smul]
  exact congrArg _ he

/-- A lower bound on the variance in terms of a directional derivative and the squared
score. Differentiability is required only in the chosen direction. -/
theorem sq_integral_lineDeriv_le_variance_mul_integral_sq
    {H S g g' : E → ℝ} {v : E}
    (hH : ∀ x, HasLineDerivAt ℝ H (S x) x v) (hg : ∀ x, HasLineDerivAt ℝ g (g' x) x v)
    (hZ : Integrable (fun x => Real.exp (-H x)) μ₀)
    (hg2 : MemLp g 2 (μ₀.tilted (-H))) (hS2 : MemLp S 2 (μ₀.tilted (-H)))
    (hdi : Integrable g' (μ₀.tilted (-H))) :
    (∫ x, g' x ∂(μ₀.tilted (-H))) ^ 2 ≤
      Var[g; μ₀.tilted (-H)] * ∫ x, S x ^ 2 ∂(μ₀.tilted (-H)) := by
  let μ := μ₀.tilted (-H)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_tilted hZ
  let c := ∫ x, g x ∂μ
  let G (x : E) := g x - c
  have hg' (x : E) : HasLineDerivAt ℝ G (g' x) x v := (hg x).sub_const c
  have hGc : MemLp G 2 μ := hg2.sub (memLp_const c)
  have he : (∫ x, g' x ∂μ) = ∫ x, G x * S x ∂μ := by
    simp only [mul_comm (G _), ← smul_eq_mul (a := S _)]
    exact integral_lineDeriv_tilted_neg_eq_integral_smul (fun x _ => hH x) hg' hZ
      (hGc.integrable one_le_two) hdi (hS2.integrable_mul hGc)
  have hsq := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hGc hS2
  rw [← he] at hsq
  exact (variance_eq_integral hg2.aemeasurable).symm ▸ hsq

/-- **The inequality of Cramér and Rao for a density proportional to `exp (-H)`.** If `S` and `S'`
are the first two derivatives of `H` in the direction `v`, and `g'` is the derivative of `g`, then
`(∫ g')² ≤ Var g * ∫ S'`. By an integration by parts `∫ S'` is the second moment of the score
`S`. -/
theorem sq_integral_lineDeriv_le_variance_mul_integral_lineDeriv {H S S' g g' : E → ℝ} {v : E}
    (hH : ∀ x, HasLineDerivAt ℝ H (S x) x v) (hS : ∀ x, HasLineDerivAt ℝ S (S' x) x v)
    (hg : ∀ x, HasLineDerivAt ℝ g (g' x) x v) (hZ : Integrable (fun x => Real.exp (-H x)) μ₀)
    (hg2 : MemLp g 2 (μ₀.tilted (-H))) (hS2 : MemLp S 2 (μ₀.tilted (-H)))
    (hdi : Integrable g' (μ₀.tilted (-H))) (hSi : Integrable S' (μ₀.tilted (-H))) :
    (∫ x, g' x ∂(μ₀.tilted (-H))) ^ 2 ≤
      Var[g; μ₀.tilted (-H)] * ∫ x, S' x ∂(μ₀.tilted (-H)) := by
  have : IsProbabilityMeasure (μ₀.tilted (-H)) := isProbabilityMeasure_tilted hZ
  have h := integral_lineDeriv_tilted_neg_eq_integral_smul (fun x _ => hH x) hS hZ
    (hS2.integrable one_le_two) hSi (by simpa only [smul_eq_mul, ← pow_two] using hS2.integrable_sq)
  simp only [smul_eq_mul, ← pow_two] at h
  exact h ▸ sq_integral_lineDeriv_le_variance_mul_integral_sq hH hg hZ hg2 hS2 hdi

/-- **A lower bound for the variance under a density with a bounded second derivative.** Let the
second derivative of `H` satisfy `H'' x v v ≤ c ‖v‖²`. Then, for the probability measure with
density proportional to `exp (-H)`, the squared norm of the mean of the derivative `g'` is at most
`c * Var g`. The Gaussian measure with covariance `c⁻¹ Id` has equality for linear functions. -/
theorem sq_norm_integral_fderiv_le_mul_variance {H g : E → ℝ} {H' g' : E → E →L[ℝ] ℝ}
    {H'' : E → E →L[ℝ] E →L[ℝ] ℝ} (hH : ∀ x, HasFDerivAt H (H' x) x)
    (hH' : ∀ x, HasFDerivAt H' (H'' x) x) (hg : ∀ x, HasFDerivAt g (g' x) x)
    (hZ : Integrable (fun x => Real.exp (-H x)) μ₀) (hg2 : MemLp g 2 (μ₀.tilted (-H)))
    (hH2 : ∀ v, MemLp (fun x => H' x v) 2 (μ₀.tilted (-H)))
    (hgi : Integrable g' (μ₀.tilted (-H)))
    (hHi : ∀ v, Integrable (fun x => H'' x v v) (μ₀.tilted (-H))) {c : ℝ} (hc : 0 ≤ c)
    (hcH : ∀ x v, H'' x v v ≤ c * ‖v‖ ^ 2) :
    ‖∫ x, g' x ∂(μ₀.tilted (-H))‖ ^ 2 ≤ c * Var[g; μ₀.tilted (-H)] := by
  have : IsProbabilityMeasure (μ₀.tilted (-H)) := isProbabilityMeasure_tilted hZ
  have hcV : 0 ≤ c * Var[g; μ₀.tilted (-H)] := mul_nonneg hc (variance_nonneg _ _)
  refine (Real.le_sqrt (norm_nonneg _) hcV).1
    (ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_)
  rw [Real.norm_eq_abs, ContinuousLinearMap.integral_apply hgi]
  have hHv (x : E) : HasFDerivAt (fun x => H' x v) ((H'' x).flip v) x := by
    simpa using (hH' x).clm_apply (hasFDerivAt_const v x)
  have h := sq_integral_lineDeriv_le_variance_mul_integral_lineDeriv (v := v)
    (fun x => (hH x).hasLineDerivAt v) (S' := fun x => H'' x v v)
    (fun x => (hHv x).hasLineDerivAt v)
    (fun x => (hg x).hasLineDerivAt v) hZ hg2 (hH2 v) (hgi.apply_continuousLinearMap v)
    (hHi v)
  have hb : ∫ x, H'' x v v ∂(μ₀.tilted (-H)) ≤ c * ‖v‖ ^ 2 := by
    simpa using integral_mono (hHi v) (integrable_const _) fun x => hcH x v
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt hcV]
  linarith [mul_le_mul_of_nonneg_left hb (variance_nonneg g (μ₀.tilted (-H)))]

end MeasureTheory
