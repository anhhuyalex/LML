/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianMomentBound

/-!
# Averages of a Lipschitz function along an affine family

If `f : ℝ → E` is `L`-Lipschitz and `μ` is a finite measure on `ℝ` with a first moment, then
`r ↦ ∫ f (r z + h) ∂μ` is Lipschitz with constant `L ∫ |z| ∂μ`.

* `norm_integral_comp_mul_add_sub_le`: the bound for any finite measure with integrable identity.
* `norm_integral_gaussianReal_comp_sub_le`: the standard Gaussian case, constant `L`.

No continuity or boundedness of `f` is assumed: the Lipschitz bound gives continuity and linear
growth, hence integrability against any measure with a first moment.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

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
