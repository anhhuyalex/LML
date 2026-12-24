/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.AffineAverageLipschitz

/-!
# The derivative of a Gaussian average in its mean and standard deviation

For `f : ℝ → ℝ` with a bounded continuous derivative, `(a, t) ↦ 𝔼 f (t z + a)`, `z` standard
Gaussian, has the Fréchet derivative `(u, v) ↦ u 𝔼 f' (t z + a) + v 𝔼 [z f' (t z + a)]`.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

/-- A function with bounded derivative is integrable along a Gaussian: `z ↦ f (t z + a)`. -/
theorem integrable_comp_mul_add_gaussianReal_of_hasDerivAt {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) {C : ℝ} (hC : ∀ x, |f' x| ≤ C) (t a : ℝ) :
    Integrable (fun z => f (t * z + a)) (gaussianReal 0 1) := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have hid : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by simp)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine (((hid.norm.const_mul |t|).add (integrable_const |a|)).const_mul C |>.add
    (integrable_const |f 0|)).mono' (by fun_prop) (ae_of_all _ fun z => ?_)
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ) (f := f)
    (fun x _ => (hf x).hasDerivWithinAt) (fun x _ => hC x) convex_univ (Set.mem_univ 0)
    (Set.mem_univ (t * z + a))
  rw [sub_zero] at h1
  have h2 : ‖t * z + a‖ ≤ |t| * ‖z‖ + |a| :=
    (norm_add_le _ _).trans_eq (by rw [norm_mul, Real.norm_eq_abs t, Real.norm_eq_abs a])
  have h3 := norm_sub_norm_le (f (t * z + a)) (f 0)
  have h4 := mul_le_mul_of_nonneg_left h2 hC0
  simp only [Pi.add_apply]
  rw [Real.norm_eq_abs (f 0)] at h3
  linarith

/-- **Joint differentiability of `(a, t) ↦ 𝔼 f (t z + a)`** for `f` with bounded continuous
derivative. -/
theorem hasFDerivAt_integral_comp_mul_add_gaussianReal {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f') {C : ℝ} (hC : ∀ x, |f' x| ≤ C)
    (p : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => ∫ z, f (p.2 * z + p.1) ∂gaussianReal 0 1)
      ((∫ z, f' (p.2 * z + p.1) ∂gaussianReal 0 1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (∫ z, z * f' (p.2 * z + p.1) ∂gaussianReal 0 1) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have hid : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by simp)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hi1 : Integrable (fun z => f' (p.2 * z + p.1)) (gaussianReal 0 1) :=
    (integrable_const C).mono' (by fun_prop) (ae_of_all _ fun z => hC _)
  have hi2 : Integrable (fun z => z * f' (p.2 * z + p.1)) (gaussianReal 0 1) := by
    refine (hid.norm.mul_const C).mono' (by fun_prop) (ae_of_all _ fun z => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  have hfi := integrable_comp_mul_add_gaussianReal_of_hasDerivAt hf hC p.2 p.1
  have hderiv (z : ℝ) (x : ℝ × ℝ) : HasFDerivAt (fun p : ℝ × ℝ => f (p.2 * z + p.1))
      (f' (x.2 * z + x.1) • (z • ContinuousLinearMap.snd ℝ ℝ ℝ + ContinuousLinearMap.fst ℝ ℝ ℝ))
      x := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.2 * z + p.1)
        (z • ContinuousLinearMap.snd ℝ ℝ ℝ + ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
      (hasFDerivAt_snd.mul_const z).add hasFDerivAt_fst
    exact (hf _).comp_hasFDerivAt x h1
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := gaussianReal 0 1)
    (F := fun (p : ℝ × ℝ) z => f (p.2 * z + p.1))
    (F' := fun (x : ℝ × ℝ) z => f' (x.2 * z + x.1) •
      (z • ContinuousLinearMap.snd ℝ ℝ ℝ + ContinuousLinearMap.fst ℝ ℝ ℝ))
    (x₀ := p) (bound := fun z => C * (‖z‖ + 1)) Filter.univ_mem
    (Filter.Eventually.of_forall fun x => by fun_prop) hfi (by fun_prop)
    (ae_of_all _ fun z x _ => ?_) ((hid.norm.add (integrable_const 1)).const_mul C)
    (ae_of_all _ fun z x _ => hderiv z x)
  · refine key.congr_fderiv ?_
    have h1 : (fun z => f' (p.2 * z + p.1) •
        (z • ContinuousLinearMap.snd ℝ ℝ ℝ + ContinuousLinearMap.fst ℝ ℝ ℝ)) = fun z =>
        (z * f' (p.2 * z + p.1)) • ContinuousLinearMap.snd ℝ ℝ ℝ +
          f' (p.2 * z + p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
      funext z
      rw [smul_add, smul_smul, mul_comm z]
    rw [h1, integral_add (hi2.smul_const _) (hi1.smul_const _), integral_smul_const,
      integral_smul_const, add_comm]
  · have h1 : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simpa using norm_fst_le x
    have h2 : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simpa using norm_snd_le x
    rw [norm_smul]
    refine mul_le_mul (hC _) ((norm_add_le _ _).trans (add_le_add ?_ h1)) (norm_nonneg _) hC0
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) h2

end ProbabilityTheory
