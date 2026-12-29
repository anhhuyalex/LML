/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianPoincare
import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Fluctuations of a quadratic form of Lipschitz features of a Gaussian vector

For a `K`-Lipschitz map `f` of a standard Gaussian vector `x` and a continuous bilinear form `B`,
`Var (B (f x) (f x)) ≤ 4 ‖B‖² K² 𝔼 ‖f x‖²`. This is what the leave-one-out step for a matrix with
nonlinear features `f x = σ (W x)` needs. It follows from the Gaussian Poincaré inequality, since
the derivative of the quadratic form at `x` has norm at most `2 ‖B‖ K ‖f x‖`.

## Main results

* `ProbabilityTheory.variance_bilinear_self_comp_stdGaussian_le`: the variance bound.

## References

No particular source: an application of the Gaussian Poincaré inequality. S. Mei and
A. Montanari, arXiv:1908.05355, use bounds of this kind for features of data on the sphere.
-/

public section

open MeasureTheory
open scoped NNReal Topology

namespace ProbabilityTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem abs_bilinear_self_sub_le (B : F →L[ℝ] F →L[ℝ] ℝ) (y z : F) :
    |B y y - B z z| ≤ ‖B‖ * (‖y‖ + ‖z‖) * ‖y - z‖ := by
  have h : B y y - B z z = B (y - z) y + B z (y - z) := by
    simp only [map_sub, _root_.sub_apply]
    ring
  rw [h]
  refine (abs_add_le _ _).trans ?_
  have h1 := B.le_opNorm₂ (y - z) y
  have h2 := B.le_opNorm₂ z (y - z)
  rw [Real.norm_eq_abs] at h1 h2
  linear_combination h1 + h2

/-- On the ball of radius `r` around `x`, the quadratic form of a Lipschitz map is Lipschitz with
a constant governed by the value of the map at `x`. -/
private theorem lipschitzOnWith_bilinear_self_comp {f : E → F} {K : ℝ≥0} (hf : LipschitzWith K f)
    (B : F →L[ℝ] F →L[ℝ] ℝ) (x : E) (r : ℝ≥0) :
    LipschitzOnWith (‖B‖₊ * (2 * (‖f x‖₊ + K * r)) * K) (fun y => B (f y) (f y))
      (Metric.ball x r) := by
  refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
  have hnorm (w : E) (hw : w ∈ Metric.ball x (r : ℝ)) : ‖f w‖ ≤ ‖f x‖ + K * r := by
    refine (norm_le_norm_add_norm_sub' (f w) (f x)).trans (add_le_add le_rfl ?_)
    rw [← dist_eq_norm]
    exact (hf.dist_le_mul w x).trans
      (mul_le_mul_of_nonneg_left (Metric.mem_ball.1 hw).le K.coe_nonneg)
  have hfd : ‖f y - f z‖ ≤ K * dist y z := by
    rw [← dist_eq_norm]
    exact hf.dist_le_mul y z
  have h2 : ‖f y‖ + ‖f z‖ ≤ 2 * (‖f x‖ + K * r) := by
    linarith [hnorm y hy, hnorm z hz]
  rw [Real.dist_eq]
  push_cast
  calc |B (f y) (f y) - B (f z) (f z)| ≤ ‖B‖ * (‖f y‖ + ‖f z‖) * ‖f y - f z‖ :=
        abs_bilinear_self_sub_le B _ _
    _ ≤ ‖B‖ * (2 * (‖f x‖ + K * r)) * (K * dist y z) := by gcongr
    _ = _ := by ring

variable [NormedSpace ℝ E]

private theorem norm_fderiv_bilinear_self_comp_le {f : E → F} {K : ℝ≥0} (hf : LipschitzWith K f)
    (B : F →L[ℝ] F →L[ℝ] ℝ) (x : E) :
    ‖fderiv ℝ (fun y => B (f y) (f y)) x‖ ≤ 2 * ‖B‖ * K * ‖f x‖ := by
  have h (r : ℝ) (hr : 0 < r) :
      ‖fderiv ℝ (fun y => B (f y) (f y)) x‖ ≤ ‖B‖ * (2 * (‖f x‖ + K * r)) * K := by
    have := norm_fderiv_le_of_lipschitzOn ℝ (Metric.ball_mem_nhds x hr)
      (lipschitzOnWith_bilinear_self_comp hf B x ⟨r, hr.le⟩)
    exact this
  have hlim : Filter.Tendsto (fun r : ℝ => ‖B‖ * (2 * (‖f x‖ + K * r)) * K) (𝓝[>] 0)
      (𝓝 (2 * ‖B‖ * K * ‖f x‖)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ ?_)
    ring
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall h)

/-- **Fluctuations of a quadratic form of Lipschitz features.** For a `K`-Lipschitz map `f` and a
continuous bilinear form `B`, under the standard Gaussian,
`Var (B (f x) (f x)) ≤ 4 ‖B‖² K² 𝔼 ‖f x‖²`. -/
theorem variance_bilinear_self_comp_stdGaussian_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {f : E → F} {K : ℝ≥0} (hf : LipschitzWith K f)
    (B : F →L[ℝ] F →L[ℝ] ℝ) :
    MemLp (fun x => B (f x) (f x)) 2 (stdGaussian E) ∧
      Var[fun x => B (f x) (f x); stdGaussian E] ≤
        4 * ‖B‖ ^ 2 * K ^ 2 * ∫ x, ‖f x‖ ^ 2 ∂stdGaussian E := by
  have hf2 : Integrable (fun x => ‖f x‖ ^ 2) (stdGaussian E) := by
    have hg : LipschitzWith K fun x => ‖f x‖ := by
      simpa only [one_mul, Function.comp_def] using lipschitzWith_one_norm.comp hf
    have hmem : MemLp (fun x => ‖f x‖) 2 (stdGaussian E) := by
      refine MemLp.mono' (g := fun x => ‖f 0‖ + K * ‖x‖)
        ((memLp_const _).add ((IsGaussian.memLp_two_id.norm).const_mul _))
        hg.continuous.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [norm_norm]
      refine (norm_le_norm_add_norm_sub' (f x) (f 0)).trans (add_le_add le_rfl ?_)
      simpa using hf.norm_sub_le x 0
    exact hmem.integrable_sq
  have hsq (x : E) : ‖fderiv ℝ (fun y => B (f y) (f y)) x‖ ^ 2 ≤
      4 * ‖B‖ ^ 2 * K ^ 2 * ‖f x‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_bilinear_self_comp_le hf B x) 2).trans_eq
      (by ring)
  have hi : Integrable (fun x => ‖fderiv ℝ (fun y => B (f y) (f y)) x‖ ^ 2) (stdGaussian E) :=
    (hf2.const_mul _).mono' ((measurable_fderiv ℝ _).norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hsq x)
  have hloc : LocallyLipschitz fun y => B (f y) (f y) := fun x =>
    ⟨_, _, Metric.ball_mem_nhds x one_pos, lipschitzOnWith_bilinear_self_comp hf B x 1⟩
  obtain ⟨hmem, hvar⟩ := memLp_and_variance_le_integral_norm_fderiv_sq_stdGaussian hloc hi
  refine ⟨hmem, hvar.trans ?_⟩
  rw [← integral_const_mul]
  exact integral_mono hi (hf2.const_mul _) hsq

end ProbabilityTheory
