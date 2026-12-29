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

end MeasureTheory
