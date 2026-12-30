/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.AffineAverageLipschitz
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LipschitzIntegrable
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The derivative of a Gaussian average in its mean and standard deviation

For `f : ℝ → ℝ` with a bounded continuous derivative, `(a, t) ↦ 𝔼 f (t z + a)`, `z` standard
Gaussian, has the Fréchet derivative `(u, v) ↦ u 𝔼 f' (t z + a) + v 𝔼 [z f' (t z + a)]`.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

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
  have hfi : Integrable (fun z => f (p.2 * z + p.1)) (gaussianReal 0 1) :=
    (Differentiable.lipschitzWith_of_abs_deriv_le (fun x => (hf x).differentiableAt) fun x =>
      (hf x).deriv ▸ hC x).integrable_comp ((hid.const_mul _).add (integrable_const _))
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
        f' (p.2 * z + p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (z * f' (p.2 * z + p.1)) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      funext z
      rw [smul_add, smul_smul, mul_comm z, add_comm]
    rw [h1, integral_add (hi1.smul_const _) (hi2.smul_const _), integral_smul_const,
      integral_smul_const]
  · have h1 : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simpa using norm_fst_le x
    have h2 : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simpa using norm_snd_le x
    rw [norm_smul]
    refine mul_le_mul (hC _) ((norm_add_le _ _).trans (add_le_add ?_ h1)) (norm_nonneg _) hC0
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) h2

end ProbabilityTheory
