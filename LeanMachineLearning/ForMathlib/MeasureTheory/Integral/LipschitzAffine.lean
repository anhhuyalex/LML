/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianMomentBound
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Averages of a Lipschitz function along an affine family

If `f : ℝ → E` is `L`-Lipschitz and `μ` is a finite measure on `ℝ` with a first moment, then
`r ↦ ∫ f (r z + h) ∂μ` is Lipschitz with constant `L ∫ |z| ∂μ`.

* `norm_integral_comp_mul_add_sub_le`: the bound for any finite measure with integrable identity.
* `norm_integral_gaussianReal_comp_sub_le`: the standard Gaussian case, constant `L`.
* `continuous_integral_comp_mul_add`: `(r, h) ↦ ∫ f (r z + h) ∂μ` is jointly continuous.

No continuity or boundedness of `f` is assumed: the Lipschitz bound gives continuity and linear
growth, hence integrability against any measure with a first moment.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Lipschitz dependence of an affine average.** For an `L`-Lipschitz `f : ℝ → E` and a finite
measure `μ` on `ℝ` with integrable identity,
`‖∫ f (r z + h) ∂μ - ∫ f (r' z + h) ∂μ‖ ≤ L |r - r'| ∫ |z| ∂μ`. -/
theorem norm_integral_comp_mul_add_sub_le {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable (fun z : ℝ => z) μ) (f : ℝ → E) (L : ℝ)
    (hf : ∀ u v, ‖f u - f v‖ ≤ L * |u - v|) (r r' h : ℝ) :
    ‖(∫ z, f (r * z + h) ∂μ) - ∫ z, f (r' * z + h) ∂μ‖ ≤ L * |r - r'| * ∫ z, |z| ∂μ := by
  have hL : 0 ≤ L := by simpa using (norm_nonneg _).trans (hf 1 0)
  have hlip : LipschitzWith (Real.toNNReal L) f := LipschitzWith.of_dist_le_mul fun u v => by
    rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ hL]; exact hf u v
  have habs : Integrable (fun z : ℝ => |z|) μ := hμ.abs
  have hint (c : ℝ) : Integrable (fun z : ℝ => f (c * z + h)) μ := by
    refine Integrable.mono' ((integrable_const (‖f h‖)).add (habs.const_mul (L * |c|)))
      (hlip.continuous.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    have h1 := hf (c * z + h) h
    have h2 : ‖f (c * z + h)‖ ≤ ‖f h‖ + ‖f (c * z + h) - f h‖ := by
      simpa using norm_le_insert' (f (c * z + h)) (f h)
    calc ‖f (c * z + h)‖ ≤ ‖f h‖ + L * |c * z + h - h| := h2.trans (by linarith)
      _ = ‖f h‖ + L * |c| * |z| := by rw [add_sub_cancel_right, abs_mul]; ring
  rw [← integral_sub (hint r) (hint r')]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ z, ‖f (r * z + h) - f (r' * z + h)‖ ∂μ ≤ ∫ z, L * |r - r'| * |z| ∂μ := by
        refine integral_mono ((hint r).sub (hint r')).norm (habs.const_mul _) fun z => ?_
        calc _ ≤ L * |r * z + h - (r' * z + h)| := hf _ _
          _ = L * |r - r'| * |z| := by
              rw [show r * z + h - (r' * z + h) = (r - r') * z by ring, abs_mul]; ring
    _ = L * |r - r'| * ∫ z, |z| ∂μ := integral_const_mul _ _

/-- **Integral form of a Lipschitz bound, Gaussian case.** If `f : ℝ → E` is `L`-Lipschitz, the
standard Gaussian average of `f (r z + h)` is `L`-Lipschitz in `r`. -/
theorem norm_integral_gaussianReal_comp_sub_le (f : ℝ → E) (L : ℝ)
    (hf : ∀ u v, ‖f u - f v‖ ≤ L * |u - v|) (r r' h : ℝ) :
    ‖(∫ z : ℝ, f (r * z + h) ∂gaussianReal 0 1) - ∫ z : ℝ, f (r' * z + h) ∂gaussianReal 0 1‖ ≤
      L * |r - r'| := by
  have hL : 0 ≤ L := by simpa using (norm_nonneg _).trans (hf 1 0)
  refine (norm_integral_comp_mul_add_sub_le
    ((memLp_id_gaussianReal 2).integrable (by norm_num)) f L hf r r' h).trans ?_
  calc L * |r - r'| * ∫ z : ℝ, |z| ∂gaussianReal 0 1 ≤ L * |r - r'| * 1 :=
        mul_le_mul_of_nonneg_left integral_abs_gaussianReal_le_one (by positivity)
    _ = L * |r - r'| := mul_one _

/-- **Joint continuity of an affine average.** If `f : ℝ → E` is Lipschitz and `μ` is a finite
measure on `ℝ` with a first moment, then `∫ f (r z + h) ∂μ` is a continuous function of the pair
`(r, h)`. -/
theorem continuous_integral_comp_mul_add {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable (fun z : ℝ => z) μ) {f : ℝ → E} {K : ℝ≥0} (hf : LipschitzWith K f) :
    Continuous fun p : ℝ × ℝ => ∫ z, f (p.1 * z + p.2) ∂μ := by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  refine continuousAt_of_dominated
    (bound := fun z => ‖f 0‖ + K * ((‖p₀‖ + 1) * |z| + (‖p₀‖ + 1)))
    (.of_forall fun p => (hf.continuous.comp (by fun_prop)).aestronglyMeasurable) ?_ ?_
    (.of_forall fun z => (hf.continuous.comp (by fun_prop)).continuousAt)
  · filter_upwards [Metric.ball_mem_nhds p₀ one_pos] with p hp
    refine .of_forall fun z => ?_
    have h0 : ‖p‖ ≤ ‖p₀‖ + 1 := by
      have h1 := norm_le_insert' p p₀
      rw [Metric.mem_ball, dist_eq_norm] at hp
      linarith
    have h1 := (norm_fst_le p).trans h0
    have h2 := (norm_snd_le p).trans h0
    rw [Real.norm_eq_abs] at h1 h2
    have h3 : ‖f (p.1 * z + p.2) - f 0‖ ≤ K * |p.1 * z + p.2| := by
      simpa [dist_eq_norm] using hf.dist_le_mul (p.1 * z + p.2) 0
    have h4 : |p.1 * z + p.2| ≤ (‖p₀‖ + 1) * |z| + (‖p₀‖ + 1) :=
      (abs_add_le _ _).trans (by rw [abs_mul]; gcongr)
    have h5 := norm_le_insert' (f (p.1 * z + p.2)) (f 0)
    have h6 := mul_le_mul_of_nonneg_left h4 K.coe_nonneg
    linarith
  · exact (integrable_const _).add (((hμ.abs.const_mul _).add (integrable_const _)).const_mul _)
