/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.Tilted.ConvexityAlongTilts
public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.Probability.Distributions.Tilted
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# A tilted Gaussian step preserves convexity of one function in terms of another

Let `K F x` be the mean of `F (x + s y)` for a standard Gaussian `y` tilted by `exp (W (x + s y))`.
The law of `x + s y` under the tilted measure is an exponential tilt, with the parameter
`x / s ^ 2`, of one measure that does not depend on `x`. So the results on exponential tilts
apply: `K` preserves monotonicity and strict monotonicity, and it preserves the relation "`f` is a
convex function of `g`", which is stated by the slopes of `f` and `g` as in
`MeasureTheory.integral_tilted_mul_slope_le`.

No symmetry of `W`, `f` or `g` is needed.

## Main results

* `ProbabilityTheory.map_tilted_comp_add_mul_gaussianReal`: the law after the step.
* `ProbabilityTheory.strictMono_integral_tilted_comp_add_mul_gaussianReal`: strict monotonicity.
* `ProbabilityTheory.monotone_integral_tilted_comp_add_mul_gaussianReal`: monotonicity.
* `ProbabilityTheory.integral_tilted_comp_add_mul_gaussianReal_slope_le`: convexity.

## References

* S. Karlin, *Total Positivity*, Stanford University Press, 1968, for variation-diminishing kernels.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

variable {W f g F : ℝ → ℝ} {s x x₁ x₂ x₃ : ℝ}

/-- **The law after a tilted Gaussian step** from `x` is the tilt by `exp (x z / s ^ 2)` of a
measure that does not depend on `x`. -/
theorem map_tilted_comp_add_mul_gaussianReal (hW : Measurable W) (hs : s ≠ 0)
    (h0 : Integrable (fun y => Real.exp (W (s * y))) (gaussianReal 0 1)) (x : ℝ) :
    ((gaussianReal 0 1).tilted fun y => W (x + s * y)).map (fun y => x + s * y) =
      (((gaussianReal 0 1).map (s * ·)).tilted W).tilted fun z => x / s ^ 2 * z := by
  have h1 : (gaussianReal 0 1).map (fun y => x + s * y) =
      ((gaussianReal 0 1).map (s * ·)).tilted fun z => x / s ^ 2 * z := by
    have h := Measure.map_map (μ := gaussianReal 0 1) (measurable_const_add x)
      (measurable_const_mul s)
    simp only [Function.comp_def] at h
    rw [← h, gaussianReal_map_const_mul, gaussianReal_map_const_add,
      TauCeti.Probability.gaussianReal_tilted_mul]
    congr 1
    simp [mul_div_cancel₀ x (pow_ne_zero 2 hs)]
  have h2 : Integrable (fun z => Real.exp (W z)) ((gaussianReal 0 1).map (s * ·)) :=
    (integrable_map_measure hW.exp.aestronglyMeasurable (by fun_prop)).2 h0
  have h3 : Integrable (fun z => Real.exp (x / s ^ 2 * z)) ((gaussianReal 0 1).map (s * ·)) := by
    rw [gaussianReal_map_const_mul]
    exact integrable_exp_mul_gaussianReal _
  have h4 := Measure.map_tilted (gaussianReal 0 1) (f := fun y => x + s * y) (by fun_prop) hW
  simp only [Function.comp_def] at h4
  rw [tilted_tilted h2, add_comm, ← tilted_tilted h3]
  rw [← h1, h4]

/-- An affine map with a nonzero slope is a measurable embedding. -/
theorem measurableEmbedding_const_add_const_mul (hs : s ≠ 0) (x : ℝ) :
    MeasurableEmbedding fun y => x + s * y :=
  (Homeomorph.addLeft x).measurableEmbedding.comp (Homeomorph.mulLeft₀ s hs).measurableEmbedding

/-- The mean after a tilted Gaussian step as a mean under an exponential tilt. -/
private theorem integral_step_eq (hW : Measurable W) (hs : s ≠ 0)
    (h0 : Integrable (fun y => Real.exp (W (s * y))) (gaussianReal 0 1)) (x : ℝ) (F : ℝ → ℝ) :
    ∫ y, F (x + s * y) ∂(gaussianReal 0 1).tilted (fun y => W (x + s * y)) =
      ∫ z, F z ∂(((gaussianReal 0 1).map (s * ·)).tilted W).tilted fun z => x / s ^ 2 * z := by
  rw [← map_tilted_comp_add_mul_gaussianReal hW hs h0,
    (measurableEmbedding_const_add_const_mul hs x).integral_map]

/-- Integrability after a tilted Gaussian step as integrability under an exponential tilt. -/
private theorem integrable_step_iff (hW : Measurable W) (hs : s ≠ 0)
    (h0 : Integrable (fun y => Real.exp (W (s * y))) (gaussianReal 0 1)) :
    Integrable F ((((gaussianReal 0 1).map (s * ·)).tilted W).tilted fun z => x / s ^ 2 * z) ↔
      Integrable (fun y => F (x + s * y))
        ((gaussianReal 0 1).tilted fun y => W (x + s * y)) := by
  rw [← map_tilted_comp_add_mul_gaussianReal hW hs h0,
    (measurableEmbedding_const_add_const_mul hs x).integrable_map_iff, Function.comp_def]

/-- The exponential of the tilt is integrable. -/
private theorem integrable_exp_step (hW : Measurable W) (hs : s ≠ 0)
    (h0 : Integrable (fun y => Real.exp (W (s * y))) (gaussianReal 0 1))
    (hx : Integrable (fun y => Real.exp (W (x + s * y))) (gaussianReal 0 1)) :
    Integrable (fun z => Real.exp (x / s ^ 2 * z)) (((gaussianReal 0 1).map (s * ·)).tilted W) := by
  by_contra h
  have h1 := map_tilted_comp_add_mul_gaussianReal hW hs h0 x
  have := isProbabilityMeasure_tilted hx
  rw [tilted_of_not_integrable h, Measure.map_eq_zero_iff (by fun_prop)] at h1
  exact this.ne_zero _ h1

/-- **A tilted Gaussian step preserves strict monotonicity.** -/
theorem strictMono_integral_tilted_comp_add_mul_gaussianReal (hW : Measurable W)
    (hg : StrictMono g)
    (hi : ∀ x, Integrable (fun y => Real.exp (W (x + s * y))) (gaussianReal 0 1))
    (hgi : ∀ x, Integrable (fun y => g (x + s * y))
      ((gaussianReal 0 1).tilted fun y => W (x + s * y))) :
    StrictMono fun x => ∫ y, g (x + s * y) ∂(gaussianReal 0 1).tilted fun y => W (x + s * y) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simpa using hg
  have h0 : Integrable (fun y => Real.exp (W (s * y))) (gaussianReal 0 1) := by simpa using hi 0
  intro x x' hx
  simp only [integral_step_eq hW hs h0]
  refine integral_tilted_mul_lt hg.monotone (fun c hc => ?_) (by gcongr)
    (integrable_exp_step hW hs h0 (hi x))
    (integrable_exp_step hW hs h0 (hi x')) ((integrable_step_iff hW hs h0).2 (hgi x))
    ((integrable_step_iff hW hs h0).2 (hgi x'))
  -- otherwise the law is concentrated at a point `b`
  have : IsProbabilityMeasure (((gaussianReal 0 1).map (s * ·)).tilted W) :=
    isProbabilityMeasure_tilted
      ((integrable_map_measure hW.exp.aestronglyMeasurable (by fun_prop)).2 h0)
  obtain ⟨b, hb⟩ := hc.exists
  have h1 : ∀ᵐ z ∂(gaussianReal 0 1).map (s * ·), z ≠ b := by
    refine (ae_map_iff (by fun_prop) (measurableSet_singleton b).compl).2 ?_
    have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
    filter_upwards [Measure.ae_ne (gaussianReal 0 1) (b / s)] with y hy h
    exact hy (by rw [← h, mul_div_cancel_left₀ _ hs])
  obtain ⟨z, h2, h3⟩ := (hc.and ((tilted_absolutelyContinuous _ W).ae_le h1)).exists
  exact h3 (hg.injective (h2.trans hb.symm))

/-- **A tilted Gaussian step preserves monotonicity.** -/
theorem monotone_integral_tilted_comp_add_mul_gaussianReal (hW : Measurable W) (hg : Monotone g)
    (hi : ∀ x, Integrable (fun y => Real.exp (W (x + s * y))) (gaussianReal 0 1))
    (hgi : ∀ x, Integrable (fun y => g (x + s * y))
      ((gaussianReal 0 1).tilted fun y => W (x + s * y))) :
    Monotone fun x => ∫ y, g (x + s * y) ∂(gaussianReal 0 1).tilted fun y => W (x + s * y) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simpa using hg
  have h0 : Integrable (fun y => Real.exp (W (s * y))) (gaussianReal 0 1) := by simpa using hi 0
  intro x x' hx
  simp only [integral_step_eq hW hs h0]
  exact integral_tilted_mul_le hg (by gcongr) (integrable_exp_step hW hs h0 (hi x))
    (integrable_exp_step hW hs h0 (hi x')) ((integrable_step_iff hW hs h0).2 (hgi x))
    ((integrable_step_iff hW hs h0).2 (hgi x'))

/-- **A tilted Gaussian step preserves convexity in terms of another function.** Let `g` be
nondecreasing and let `f` be a convex function of `g`, in the form of the inequality of the slopes.
Then the mean of `f` after the step is a convex function of the mean of `g`, in the same form. -/
theorem integral_tilted_comp_add_mul_gaussianReal_slope_le (hW : Measurable W) (hg : Monotone g)
    (hfg : ∀ a b c, a < b → b < c → (g c - g b) * (f b - f a) ≤ (g b - g a) * (f c - f b))
    (hi : ∀ x, Integrable (fun y => Real.exp (W (x + s * y))) (gaussianReal 0 1))
    (hfi : ∀ x, Integrable (fun y => f (x + s * y))
      ((gaussianReal 0 1).tilted fun y => W (x + s * y)))
    (hgi : ∀ x, Integrable (fun y => g (x + s * y))
      ((gaussianReal 0 1).tilted fun y => W (x + s * y))) (h12 : x₁ < x₂) (h23 : x₂ < x₃) :
    (∫ y, g (x₃ + s * y) ∂(gaussianReal 0 1).tilted (fun y => W (x₃ + s * y)) -
          ∫ y, g (x₂ + s * y) ∂(gaussianReal 0 1).tilted (fun y => W (x₂ + s * y))) *
        (∫ y, f (x₂ + s * y) ∂(gaussianReal 0 1).tilted (fun y => W (x₂ + s * y)) -
          ∫ y, f (x₁ + s * y) ∂(gaussianReal 0 1).tilted (fun y => W (x₁ + s * y))) ≤
      (∫ y, g (x₂ + s * y) ∂(gaussianReal 0 1).tilted (fun y => W (x₂ + s * y)) -
          ∫ y, g (x₁ + s * y) ∂(gaussianReal 0 1).tilted (fun y => W (x₁ + s * y))) *
        (∫ y, f (x₃ + s * y) ∂(gaussianReal 0 1).tilted (fun y => W (x₃ + s * y)) -
          ∫ y, f (x₂ + s * y) ∂(gaussianReal 0 1).tilted (fun y => W (x₂ + s * y))) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simpa using hfg _ _ _ h12 h23
  have h0 : Integrable (fun y => Real.exp (W (s * y))) (gaussianReal 0 1) := by simpa using hi 0
  simp only [integral_step_eq hW hs h0]
  have h (x : ℝ) := And.intro (integrable_exp_step hW hs h0 (hi x)) <|
    And.intro ((integrable_step_iff hW hs h0).2 (hfi x)) ((integrable_step_iff hW hs h0).2 (hgi x))
  refine integral_tilted_mul_slope_le hg hfg (by gcongr) (by gcongr) ?_
  rintro _ (rfl | rfl | rfl)
  exacts [h x₁, h x₂, h x₃]

end ProbabilityTheory
