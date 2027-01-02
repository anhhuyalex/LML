/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.MillsRatioAsymptotics
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.AffineCompositionInMean
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments

/-!
# A standard Gaussian reweighted by a soft threshold

Let `g` be standard Gaussian and `w` measurable with `1_[τ, ∞) ≤ w ≤ 1`. This file studies the
weight `w (a + b g)`, `b > 0`: its mean is positive, the mean of `g` under the weight is at most the
inverse Mills ratio at `(τ - a) / b`, and both moments are continuous in `(a, b)`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace ProbabilityTheory

variable {w : ℝ → ℝ} {a b τ : ℝ}

/-- The mean of a soft threshold at an affine image of a standard Gaussian variable is positive. -/
theorem integral_comp_add_mul_gaussianReal_pos_of_eq_one (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x)
    (hw1 : ∀ x, w x ≤ 1) (hwτ : ∀ x, τ ≤ x → w x = 1) (hb : 0 < b) :
    0 < ∫ g, w (a + b * g) ∂gaussianReal 0 1 := by
  refine (measureReal_gaussianReal_Ici_pos ((τ - a) / b)).trans_le ?_
  rw [← integral_indicator_one measurableSet_Ici]
  refine integral_mono ((integrable_const 1).indicator measurableSet_Ici)
    (.of_bound (hw.comp (by fun_prop)).aestronglyMeasurable 1 (.of_forall fun g => ?_)) fun g =>
      indicator_le' (g := fun x => w (a + b * x)) (fun y hy => ?_) (fun y _ => hw0 _) g
  · rw [Real.norm_of_nonneg (hw0 _)]
    exact hw1 _
  · have h := (div_le_iff₀' hb).1 hy
    exact (hwτ (a + b * y) (by linarith)).ge

/-- The mean of a standard Gaussian variable reweighted by a soft threshold is at most the inverse
Mills ratio at the rescaled level, in absolute value. -/
theorem abs_integral_id_mul_comp_add_mul_div_le_mills (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x)
    (hw1 : ∀ x, w x ≤ 1) (hwτ : ∀ x, τ ≤ x → w x = 1) (hb : 0 < b) :
    |(∫ g, g * w (a + b * g) ∂gaussianReal 0 1) / ∫ g, w (a + b * g) ∂gaussianReal 0 1| ≤
      mills ((τ - a) / b) := by
  have hpos := integral_comp_add_mul_gaussianReal_pos_of_eq_one (a := a) hw hw0 hw1 hwτ hb
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  refine abs_integral_id_mul_gaussianReal_le_mills (w := fun g => w (a + b * g))
    (hw.comp (by fun_prop)) (fun g => hw0 _) (fun g => hw1 _) fun g hg => hwτ _ ?_
  have h := (div_le_iff₀' hb).1 hg
  linarith

/-- The first moment of a standard Gaussian variable under a bounded weight at an affine image is
continuous in the coefficients. No continuity of the weight is needed. -/
theorem tendsto_integral_id_mul_comp_add_mul_gaussianReal {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {u v : ι → ℝ} (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b))
    (hb : b ≠ 0) (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C) :
    Tendsto (fun i => ∫ g, g * w (u i + v i * g) ∂gaussianReal 0 1) l
      (𝓝 (∫ g, g * w (a + b * g) ∂gaussianReal 0 1)) := by
  set γ := gaussianReal 0 1 with hγ
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hid : MemLp (fun g : ℝ => g) 2 γ := memLp_id_gaussianReal 2
  have hm (c d : ℝ) : MemLp (fun g => w (c + d * g)) 2 γ :=
    .of_bound (hw.comp (by fun_prop)).aestronglyMeasurable C (.of_forall fun g => hC _)
  have hint (c d : ℝ) : Integrable (fun g => g * w (c + d * g)) γ := hid.integrable_mul (hm c d)
  have h0 := tendsto_integral_abs_comp_add_mul_sub_gaussianReal hu hv hb hw hC
  rw [← hγ] at h0
  have h1 : Tendsto (fun i => √(2 * C * ∫ g, |w (u i + v i * g) - w (a + b * g)| ∂γ)) l
      (𝓝 0) := by
    simpa using (h0.const_mul (2 * C)).sqrt
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) h1
  have hd : MemLp (fun g => w (u i + v i * g) - w (a + b * g)) 2 γ := (hm _ _).sub (hm a b)
  rw [Real.norm_eq_abs, ← integral_sub (hint _ _) (hint a b)]
  simp_rw [← mul_sub]
  have hg : ∫ g, g ^ 2 ∂γ ≤ 1 ^ 2 := by simp [hγ, integral_sq_gaussianReal_zero_one]
  refine (abs_integral_mul_le_of_integral_sq_le hid hd zero_le_one (Real.sqrt_nonneg _) hg
    ?_).trans_eq (one_mul _)
  rw [Real.sq_sqrt (mul_nonneg (by positivity) (integral_nonneg fun _ => abs_nonneg _)),
    ← integral_const_mul]
  refine integral_mono hd.integrable_sq (((hd.integrable one_le_two).abs).const_mul _) fun g => ?_
  have h2 : |w (u i + v i * g) - w (a + b * g)| ≤ 2 * C :=
    (abs_sub _ _).trans (by linarith [hC (u i + v i * g), hC (a + b * g)])
  simpa only [← sq, sq_abs] using
    mul_le_mul_of_nonneg_right h2 (abs_nonneg (w (u i + v i * g) - w (a + b * g)))

end ProbabilityTheory
