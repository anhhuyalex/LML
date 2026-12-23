/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianAffineDerivative
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianMomentBound

/-!
# Gaussian averages as functions of the mean and the standard deviation

For a standard Gaussian variable `z`, the average `𝔼 f (t z + a)` is a smooth function of the
standard deviation `t` and the mean `a`, with partial derivatives `t 𝔼 f'' (t z + a)` and
`𝔼 f' (t z + a)`. This file turns these derivatives into quantitative estimates. They are used to
show that the maps of replica-symmetric equations are contractions.

## Main results

* `ProbabilityTheory.norm_integral_comp_mul_add_gaussianReal_sub_le`: a Lipschitz estimate in
  `(t, a)`, from bounds of the two partial derivatives on the segment between the two points.
* `ProbabilityTheory.norm_integral_comp_mul_add_gaussianReal_sub_sub_smul_le`: the distance from
  `𝔼 f (t z + a)` to the first-order expansion of `f` at a point `b` is at most
  `C / 2 * (t ^ 2 + (a - b) ^ 2)` if `‖f''‖ ≤ C`.
-/

@[expose] public section

open MeasureTheory Set

namespace ProbabilityTheory

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f f' f'' : ℝ → F}

/-- **Lipschitz estimate for a Gaussian average in the mean and the standard deviation.** If on
the segment from `(t, a)` to `(t', a')` the partial derivatives `𝔼 f' (τ z + b)` and
`τ 𝔼 f'' (τ z + b)` have norm at most `A` and `B`, then
`‖𝔼 f (t' z + a') - 𝔼 f (t z + a)‖ ≤ A |a' - a| + B |t' - t|`. -/
theorem norm_integral_comp_mul_add_gaussianReal_sub_le (hf : ∀ y, HasDerivAt f (f' y) y)
    (hf' : ∀ y, HasDerivAt f' (f'' y) y) {C : ℝ} {k : ℕ} (hC : ∀ y, ‖f'' y‖ ≤ C * (1 + |y|) ^ k)
    {t a t' a' A B : ℝ}
    (hA : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖∫ z, f' ((t + s * (t' - t)) * z + (a + s * (a' - a))) ∂gaussianReal 0 1‖ ≤ A)
    (hB : ∀ s ∈ Icc (0 : ℝ) 1, ‖(t + s * (t' - t)) •
      ∫ z, f'' ((t + s * (t' - t)) * z + (a + s * (a' - a))) ∂gaussianReal 0 1‖ ≤ B) :
    ‖∫ z, f (t' * z + a') ∂gaussianReal 0 1 - ∫ z, f (t * z + a) ∂gaussianReal 0 1‖ ≤
      A * |a' - a| + B * |t' - t| := by
  have hlin (x y s : ℝ) : HasDerivAt (fun s => x + s * (y - x)) (y - x) s := by
    simpa using ((hasDerivAt_id s).mul_const (y - x)).const_add x
  have hd (s : ℝ) := hasDerivAt_integral_comp_mul_add_gaussianReal_curve hf hf' hC
    (.of_forall (hlin a a')) (.of_forall (hlin t t')) (t := s) continuousAt_const
    continuousAt_const
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (C := A * |a' - a| + B * |t' - t|) (fun s _ => (hd s).hasDerivWithinAt) fun s hs => by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hA s (Ico_subset_Icc_self hs)) (abs_nonneg _)
      · rw [mul_comm (t + _), mul_smul, norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hB s (Ico_subset_Icc_self hs)) (abs_nonneg _)
  simpa using h

/-- Taylor's formula of order two with a bounded second derivative, at a point of the line. -/
private theorem norm_sub_sub_smul_le_half_mul_sq (hf : ∀ y, HasDerivAt f (f' y) y)
    (hf' : ∀ y, HasDerivAt f' (f'' y) y) {C : ℝ} (hC : ∀ y, ‖f'' y‖ ≤ C) (x b : ℝ) :
    ‖f x - f b - (x - b) • f' b‖ ≤ C / 2 * (x - b) ^ 2 := by
  have hlin (s : ℝ) : HasDerivAt (fun s => b + s * (x - b)) (x - b) s := by
    simpa using ((hasDerivAt_id s).mul_const (x - b)).const_add b
  have h1 (s : ℝ) := (hf (b + s * (x - b))).scomp s (hlin s)
  have h2 (s : ℝ) : HasDerivAt (fun s => (x - b) • f' (b + s * (x - b)))
      ((x - b) • (x - b) • f'' (b + s * (x - b))) s :=
    ((hf' (b + s * (x - b))).scomp s (hlin s)).const_smul (x - b)
  have h := norm_sub_sub_deriv_zero_le_half_of_Ioo (C := C * (x - b) ^ 2)
    (fun s _ => (h1 s).continuousAt.continuousWithinAt)
    (fun s _ => (h2 s).continuousAt.continuousWithinAt) (fun s _ => h1 s) fun s _ =>
      ⟨_, h2 s, by
        rw [smul_smul, norm_smul, ← sq, Real.norm_of_nonneg (sq_nonneg _), mul_comm]
        exact mul_le_mul_of_nonneg_right (hC _) (sq_nonneg _)⟩
  simp only [Function.comp_apply, one_mul, zero_mul, add_zero, add_sub_cancel] at h
  linarith

/-- The second moment of `t z + a` about `b`, for a standard Gaussian variable `z`. -/
theorem integral_mul_add_sub_sq_gaussianReal (t a b : ℝ) :
    ∫ z, (t * z + a - b) ^ 2 ∂gaussianReal 0 1 = t ^ 2 + (a - b) ^ 2 := by
  have hm : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hsq : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) := hm.integrable_sq
  have hid : Integrable (fun z : ℝ => z) (gaussianReal 0 1) := hm.integrable (by norm_num)
  have hvar : ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa using integral_pow_add_two_gaussianReal 0
  have h1 : Integrable (fun z : ℝ => t ^ 2 * z ^ 2) (gaussianReal 0 1) := hsq.const_mul _
  have h2 : Integrable (fun z : ℝ => 2 * t * (a - b) * z) (gaussianReal 0 1) := hid.const_mul _
  have h12 : Integrable (fun z : ℝ => t ^ 2 * z ^ 2 + 2 * t * (a - b) * z) (gaussianReal 0 1) :=
    h1.add h2
  calc ∫ z, (t * z + a - b) ^ 2 ∂gaussianReal 0 1
      = ∫ z, (t ^ 2 * z ^ 2 + 2 * t * (a - b) * z + (a - b) ^ 2) ∂gaussianReal 0 1 := by
        congr 1; funext z; ring
    _ = _ := by
        rw [integral_add h12 (integrable_const _), integral_add h1 h2, integral_const_mul,
          integral_const_mul, hvar, integral_id_gaussianReal]
        simp

/-- **First-order expansion of a Gaussian average.** If `‖f''‖ ≤ C`, then `𝔼 f (t z + a)` is
within `C / 2 * (t ^ 2 + (a - b) ^ 2)` of `f b + (a - b) f' b`, for every real `b`. -/
theorem norm_integral_comp_mul_add_gaussianReal_sub_sub_smul_le [CompleteSpace F]
    (hf : ∀ y, HasDerivAt f (f' y) y) (hf' : ∀ y, HasDerivAt f' (f'' y) y) {C : ℝ}
    (hC : ∀ y, ‖f'' y‖ ≤ C) (t a b : ℝ) :
    ‖∫ z, f (t * z + a) ∂gaussianReal 0 1 - f b - (a - b) • f' b‖ ≤
      C / 2 * (t ^ 2 + (a - b) ^ 2) := by
  have hid : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hfi : Integrable (fun z => f (t * z + a)) (gaussianReal 0 1) := by
    have hC' := norm_le_mul_one_add_abs_pow_of_hasDerivAt hf' (C := C) (k := 0) (by simpa using hC)
    have hm : StronglyMeasurable f :=
      (continuous_iff_continuousAt.2 fun y => (hf y).continuousAt).stronglyMeasurable
    simpa [add_comm] using integrable_add_mul_smul_comp_add_mul_gaussianReal (m₀ := 0) (v₀ := 1)
      hm (norm_le_mul_one_add_abs_pow_of_hasDerivAt hf hC') a t 1 0
  have hta : Integrable (fun z => t * z + a) (gaussianReal 0 1) :=
    (hid.const_mul t).add (integrable_const a)
  have hli : Integrable (fun z => (t * z + a - b) • f' b) (gaussianReal 0 1) :=
    (hta.sub (integrable_const b)).smul_const _
  have hfb : Integrable (fun z => f (t * z + a) - f b) (gaussianReal 0 1) :=
    hfi.sub (integrable_const _)
  have hl : ∫ z, (t * z + a - b) • f' b ∂gaussianReal 0 1 = (a - b) • f' b := by
    rw [integral_smul_const]
    congr 1
    rw [integral_sub hta (integrable_const b),
      integral_add (hid.const_mul t) (integrable_const a), integral_const_mul,
      integral_id_gaussianReal]
    simp
  have hsq : Integrable (fun z => C / 2 * (t * z + a - b) ^ 2) (gaussianReal 0 1) := by
    have hm : MemLp (fun z : ℝ => t * z + a - b) 2 (gaussianReal 0 1) :=
      (((memLp_id_gaussianReal 2).const_mul t).add (memLp_const a)).sub (memLp_const b)
    exact hm.integrable_sq.const_mul _
  calc ‖∫ z, f (t * z + a) ∂gaussianReal 0 1 - f b - (a - b) • f' b‖
      = ‖∫ z, (f (t * z + a) - f b - (t * z + a - b) • f' b) ∂gaussianReal 0 1‖ := by
        rw [integral_sub hfb hli,
          integral_sub hfi (integrable_const _), hl]
        simp
    _ ≤ ∫ z, C / 2 * (t * z + a - b) ^ 2 ∂gaussianReal 0 1 :=
        norm_integral_le_of_norm_le hsq
          (ae_of_all _ fun z => norm_sub_sub_smul_le_half_mul_sq hf hf' hC _ _)
    _ = _ := by rw [integral_const_mul, integral_mul_add_sub_sq_gaussianReal]

end ProbabilityTheory
