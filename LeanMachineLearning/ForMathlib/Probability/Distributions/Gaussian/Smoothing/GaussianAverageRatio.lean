/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LipschitzIntegrable
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.GaussianAffineDerivative
import Mathlib.Analysis.Calculus.MeanValue

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Quotients of Gaussian averages of the derivatives of a weight

Let `f 0 > 0` be a bounded weight on `ℝ` with the derivatives `f 1, …, f n`, each at most a constant
times `f 0`. For a standard Gaussian variable `ξ` let
`a j s y = 𝔼 f j (y + s ξ) / 𝔼 f 0 (y + s ξ)`. The quotients `a j` are the derivatives of the
smoothed weight divided by the smoothed weight, in the point `y`. This file bounds them and
differentiates them in the point `y` and in the standard deviation `s`, which can be zero.

## Main definitions

* `ProbabilityTheory.IsLogBoundedDerivSeq`: the hypotheses on the sequence `f`.
* `ProbabilityTheory.gaussianAverageRatio`: the quotient `a j s y`.

## Main results

* `ProbabilityTheory.IsLogBoundedDerivSeq.hasDerivAt_ratio`: `∂_y a j = a (j + 1) - a j * a 1`.
* `ProbabilityTheory.IsLogBoundedDerivSeq.hasDerivAt_ratio_std`:
  `∂_s a j = s (a (j + 2) - a j * a 2)`.
* `ProbabilityTheory.IsLogBoundedDerivSeq.hasDerivAt_log`,
  `ProbabilityTheory.IsLogBoundedDerivSeq.hasDerivAt_log_std`: the logarithm of the smoothed weight.
* `ProbabilityTheory.IsLogBoundedDerivSeq.continuous_ratio`: joint continuity.
-/

public section

open MeasureTheory Set

namespace ProbabilityTheory

/-- The functions `f 0, …, f n` are successive derivatives, `f 0` takes values in `(0, B]`, and
every `f j` is at most `C f 0` in absolute value. -/
structure IsLogBoundedDerivSeq (n : ℕ) (f : ℕ → ℝ → ℝ) (B C : ℝ) : Prop where
  /-- Each function is the derivative of the preceding one. -/
  hasDerivAt : ∀ j < n, ∀ x, HasDerivAt (f j) (f (j + 1) x) x
  /-- The weight is positive. -/
  pos : ∀ x, 0 < f 0 x
  /-- The weight is bounded. -/
  le : ∀ x, f 0 x ≤ B
  /-- The derivatives are bounded relative to the weight. -/
  abs_le : ∀ j ≤ n, ∀ x, |f j x| ≤ C * f 0 x

/-- The quotient of the Gaussian averages of `f j` and `f 0` at the point `y`, with the standard
deviation `s`. -/
noncomputable def gaussianAverageRatio (f : ℕ → ℝ → ℝ) (j : ℕ) (s y : ℝ) : ℝ :=
  (∫ ξ, f j (y + s * ξ) ∂gaussianReal 0 1) / ∫ ξ, f 0 (y + s * ξ) ∂gaussianReal 0 1

theorem gaussianAverageRatio_def (f : ℕ → ℝ → ℝ) (j : ℕ) (s y : ℝ) :
    gaussianAverageRatio f j s y =
      (∫ ξ, f j (y + s * ξ) ∂gaussianReal 0 1) / ∫ ξ, f 0 (y + s * ξ) ∂gaussianReal 0 1 :=
  (rfl)

namespace IsLogBoundedDerivSeq

variable {n : ℕ} {f : ℕ → ℝ → ℝ} {B C : ℝ}

theorem bound_nonneg (h : IsLogBoundedDerivSeq n f B C) : 0 ≤ C :=
  nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (h.abs_le 0 n.zero_le 0)) (h.pos 0)

theorem abs_le_mul (h : IsLogBoundedDerivSeq n f B C) {j : ℕ} (hj : j ≤ n) (x : ℝ) :
    |f j x| ≤ C * B :=
  (h.abs_le j hj x).trans (mul_le_mul_of_nonneg_left (h.le x) h.bound_nonneg)

protected theorem continuous (h : IsLogBoundedDerivSeq n f B C) {j : ℕ} (hj : j < n) :
    Continuous (f j) :=
  continuous_iff_continuousAt.2 fun x => (h.hasDerivAt j hj x).continuousAt

/-- The weight is integrable against every Gaussian law. -/
theorem integrable [NeZero n] (h : IsLogBoundedDerivSeq n f B C) (s y : ℝ) :
    Integrable (fun ξ => f 0 (y + s * ξ)) (gaussianReal 0 1) :=
  Integrable.of_bound ((h.continuous n.pos_of_neZero).comp (by fun_prop)).aestronglyMeasurable
    (C * B) (ae_of_all _ fun _ => h.abs_le_mul n.zero_le _)

theorem integral_pos [NeZero n] (h : IsLogBoundedDerivSeq n f B C) (s y : ℝ) :
    0 < ∫ ξ, f 0 (y + s * ξ) ∂gaussianReal 0 1 := by
  rw [integral_pos_iff_support_of_nonneg (fun _ => (h.pos _).le) (h.integrable s y),
    show Function.support (fun ξ => f 0 (y + s * ξ)) = univ from
      eq_univ_of_forall fun ξ => (h.pos _).ne', measure_univ]
  exact one_pos

theorem abs_ratio_le [NeZero n] (h : IsLogBoundedDerivSeq n f B C) {j : ℕ} (hj : j ≤ n)
    (s y : ℝ) : |gaussianAverageRatio f j s y| ≤ C := by
  rw [gaussianAverageRatio_def, abs_div, abs_of_pos (h.integral_pos s y),
    div_le_iff₀ (h.integral_pos s y), ← integral_const_mul]
  exact norm_integral_le_of_norm_le (f := fun ξ => f j (y + s * ξ)) ((h.integrable s y).const_mul C)
    (ae_of_all _ fun ξ => (Real.norm_eq_abs _).trans_le (h.abs_le j hj _))

/-- The derivative of a Gaussian average in the point. -/
theorem hasDerivAt_integral (h : IsLogBoundedDerivSeq n f B C) {j : ℕ} (hj : j < n) (s y : ℝ) :
    HasDerivAt (fun y => ∫ ξ, f j (y + s * ξ) ∂gaussianReal 0 1)
      (∫ ξ, f (j + 1) (y + s * ξ) ∂gaussianReal 0 1) y := by
  simpa using hasDerivAt_integral_comp_add_mul_gaussianReal_smul (m₀ := 0) (v₀ := 1)
    (h.hasDerivAt j hj) (C := C * B) (k := 0) (fun x => by simpa using h.abs_le_mul hj x)
    (m := fun y => y) (σ := fun _ => s) (m' := fun _ => 1) (σ' := fun _ => 0) (t := y)
    (.of_forall fun x => hasDerivAt_id x) (.of_forall fun x => hasDerivAt_const x s)
    continuousAt_const continuousAt_const

/-- The derivative of a Gaussian average in the standard deviation. -/
theorem hasDerivAt_integral_std (h : IsLogBoundedDerivSeq n f B C) {j : ℕ} (hj : j + 2 ≤ n)
    (s y : ℝ) : HasDerivAt (fun s => ∫ ξ, f j (y + s * ξ) ∂gaussianReal 0 1)
      (s * ∫ ξ, f (j + 2) (y + s * ξ) ∂gaussianReal 0 1) s := by
  simpa only [add_comm y] using hasDerivAt_integral_comp_affine_gaussianReal_of_bounded
    (h.hasDerivAt j (by omega)) (h.hasDerivAt (j + 1) hj) (h.abs_le_mul hj) y s

/-- The derivative of the logarithm of the smoothed weight in the point is `a 1`. -/
theorem hasDerivAt_log [NeZero n] (h : IsLogBoundedDerivSeq n f B C) (s y : ℝ) :
    HasDerivAt (fun y => Real.log (∫ ξ, f 0 (y + s * ξ) ∂gaussianReal 0 1))
      (gaussianAverageRatio f 1 s y) y :=
  (h.hasDerivAt_integral n.pos_of_neZero s y).log (h.integral_pos s y).ne'

/-- The derivative of the logarithm of the smoothed weight in the standard deviation is `s a 2`. -/
theorem hasDerivAt_log_std [NeZero n] (h : IsLogBoundedDerivSeq n f B C) (hn : 2 ≤ n) (s y : ℝ) :
    HasDerivAt (fun s => Real.log (∫ ξ, f 0 (y + s * ξ) ∂gaussianReal 0 1))
      (s * gaussianAverageRatio f 2 s y) s := by
  rw [gaussianAverageRatio_def, ← mul_div_assoc]
  exact (h.hasDerivAt_integral_std (j := 0) hn s y).log (h.integral_pos s y).ne'

/-- The derivative of the quotients in the point. -/
theorem hasDerivAt_ratio [NeZero n] (h : IsLogBoundedDerivSeq n f B C) {j : ℕ} (hj : j < n)
    (s y : ℝ) : HasDerivAt (gaussianAverageRatio f j s)
      (gaussianAverageRatio f (j + 1) s y -
        gaussianAverageRatio f j s y * gaussianAverageRatio f 1 s y) y := by
  have hne := (h.integral_pos s y).ne'
  refine ((h.hasDerivAt_integral hj s y).div (h.hasDerivAt_integral n.pos_of_neZero s y)
    hne).congr_deriv ?_
  simp only [gaussianAverageRatio_def, zero_add]
  field_simp

/-- The derivative of the quotients in the standard deviation. -/
theorem hasDerivAt_ratio_std [NeZero n] (h : IsLogBoundedDerivSeq n f B C) {j : ℕ}
    (hj : j + 2 ≤ n) (s y : ℝ) : HasDerivAt (fun s => gaussianAverageRatio f j s y)
      (s * (gaussianAverageRatio f (j + 2) s y -
        gaussianAverageRatio f j s y * gaussianAverageRatio f 2 s y)) s := by
  have hne := (h.integral_pos s y).ne'
  refine ((h.hasDerivAt_integral_std hj s y).div
    (h.hasDerivAt_integral_std (j := 0) (by omega) s y) hne).congr_deriv ?_
  simp only [gaussianAverageRatio_def, zero_add]
  field_simp

/-- The quotients are jointly continuous in the standard deviation and in the point. -/
theorem continuous_ratio [NeZero n] (h : IsLogBoundedDerivSeq n f B C) {j : ℕ} (hj : j < n) :
    Continuous fun p : ℝ × ℝ => gaussianAverageRatio f j p.1 p.2 := by
  have hc (i : ℕ) (hi : i < n) :
      Continuous fun p : ℝ × ℝ => ∫ ξ, f i (p.2 + p.1 * ξ) ∂gaussianReal 0 1 := by
    have h' := continuous_integral_comp_add_smul_of_norm_le_pow (𝕜 := ℝ) (k := 0)
      (μ := gaussianReal 0 1) (X := id)
      (by simpa using memLp_id_gaussianReal (μ := 0) (v := 1) 0) (f := f i)
      (h.continuous hi) (C := C * B) fun x => by simpa using h.abs_le_mul hi.le x
    refine (h'.comp continuous_swap).congr fun p => ?_
    simp [mul_comm]
  simp only [gaussianAverageRatio_def]
  exact (hc j hj).div (hc 0 n.pos_of_neZero) fun p => (h.integral_pos p.1 p.2).ne'

/-- The quotients at a scaled Gaussian variable are integrable. -/
theorem integrable_ratio [NeZero n] (h : IsLogBoundedDerivSeq n f B C) {j : ℕ} (hj : j < n)
    (s t : ℝ) : Integrable (fun z => gaussianAverageRatio f j s (t * z)) (gaussianReal 0 1) :=
  Integrable.of_bound ((h.continuous_ratio hj).comp
    (by fun_prop : Continuous fun z : ℝ => (s, t * z))).aestronglyMeasurable C
    (ae_of_all _ fun _ => h.abs_ratio_le hj.le _ _)

theorem integrable_ratio_sq [NeZero n] (h : IsLogBoundedDerivSeq n f B C) {j : ℕ} (hj : j < n)
    (s t : ℝ) : Integrable (fun z => gaussianAverageRatio f j s (t * z) ^ 2) (gaussianReal 0 1) :=
  Integrable.of_bound ((h.integrable_ratio hj s t).aestronglyMeasurable.pow 2) (C ^ 2)
    (ae_of_all _ fun z => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h.abs_ratio_le hj.le _ _) 2)

/-- The logarithm of the smoothed weight is a Lipschitz function of the point. -/
theorem lipschitzWith_log [NeZero n] (h : IsLogBoundedDerivSeq n f B C) (s : ℝ) :
    LipschitzWith C.toNNReal fun y => Real.log (∫ ξ, f 0 (y + s * ξ) ∂gaussianReal 0 1) :=
  lipschitzWith_of_nnNorm_deriv_le (fun y => (h.hasDerivAt_log s y).differentiableAt) fun y => by
    rw [(h.hasDerivAt_log s y).deriv, ← NNReal.coe_le_coe, coe_nnNorm]
    exact (h.abs_ratio_le (Nat.one_le_iff_ne_zero.2 (NeZero.ne n)) _ _).trans
      (Real.le_coe_toNNReal C)

/-- The logarithm of the smoothed weight at a Gaussian point is integrable. -/
theorem integrable_log [NeZero n] (h : IsLogBoundedDerivSeq n f B C) (s t : ℝ) :
    Integrable (fun z => Real.log (∫ ξ, f 0 (t * z + s * ξ) ∂gaussianReal 0 1))
      (gaussianReal 0 1) :=
  (h.lipschitzWith_log s).integrable_comp
    (((memLp_id_gaussianReal 1).integrable le_rfl).const_mul t)

end IsLogBoundedDerivSeq

end ProbabilityTheory
