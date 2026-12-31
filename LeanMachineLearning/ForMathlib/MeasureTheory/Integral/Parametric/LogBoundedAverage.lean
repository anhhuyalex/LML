/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AEStronglyMeasurableDeriv
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.JensenLog
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.ContDiffParametric
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.LogBoundedMixture
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.LogBoundedDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Averages of functions with logarithmically bounded derivatives

If the first two derivatives of every function `f a > 0` are at most `C * f a`, with the same `C`
for all `a`, then the average of the functions over `a` has the same property. The derivatives can
be taken under the integral, because `f a` changes at most by the factor `exp C` on a ball of
radius one.

## Main results

* `HasLogBoundedDerivs.integral`
* `HasLogBoundedDerivs.integral_real`: the case of functions on `ℝ`, where the measurability of the
  derivatives is automatic.

## References

No source found. The mixtures `∫ h (ℓ ξ p) dP(ξ)` of one function, where the linear maps `ℓ ξ` are
not bounded, are treated in `MeasureTheory.contDiff_two_integral_comp_clm`.
-/

public section

open MeasureTheory Real Filter Topology

/-- **An average of functions with a common logarithmic bound of the derivatives** satisfies the
same bound. -/
theorem HasLogBoundedDerivs.integral {F X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace X] {P : Measure X} [NeZero P] {f : X → F → ℝ} {C : ℝ}
    (hf : ∀ a, HasLogBoundedDerivs (f a) C) (hi : ∀ u, Integrable (fun a => f a u) P)
    (hm1 : ∀ u, AEStronglyMeasurable (fun a => fderiv ℝ (f a) u) P)
    (hm2 : ∀ u, AEStronglyMeasurable (fun a => fderiv ℝ (fderiv ℝ (f a)) u) P) :
    HasLogBoundedDerivs (fun u => ∫ a, f a u ∂P) C := by
  obtain ⟨a₀⟩ : Nonempty X := P.nonempty_of_neZero
  have hC := (hf a₀).nonneg
  have hdom (u₀ : F) : ∃ s ∈ 𝓝 u₀, ∃ b : X → ℝ, Integrable b P ∧ ∀ a, ∀ u ∈ s,
      C * f a u ≤ b a := by
    refine ⟨Metric.ball u₀ 1, Metric.ball_mem_nhds _ one_pos, fun a => C * (f a u₀ * exp C),
      ((hi u₀).mul_const _).const_mul _, fun a u hu => mul_le_mul_of_nonneg_left ?_ hC⟩
    refine (apply_le_mul_exp_of_norm_fderiv_le (hf a).differentiable (hf a).pos
      (hf a).norm_fderiv_le u₀ u).trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) ((hf a).pos _).le)
    exact mul_le_of_le_one_right hC (mem_ball_iff_norm.1 hu).le
  obtain ⟨h1, h2, h3⟩ := contDiff_two_integral_of_dominated (𝕜 := ℝ) (G := fun u a => f a u) hi
    (.of_forall fun a => (hf a).contDiff) hm1 hm2
    (fun u₀ => (hdom u₀).imp fun s hs => ⟨hs.1, hs.2.imp fun b h => ⟨h.1,
      .of_forall fun a u hu => ((hf a).norm_fderiv_le u).trans (h.2 a u hu)⟩⟩)
    fun u₀ => (hdom u₀).imp fun s hs => ⟨hs.1, hs.2.imp fun b h => ⟨h.1,
      .of_forall fun a u hu => ((hf a).norm_fderiv_fderiv_le u).trans (h.2 a u hu)⟩⟩
  refine ⟨h1, fun u => integral_pos_of_ae_pos (.of_forall fun a => (hf a).pos u) (hi u),
    fun u => ?_, fun u => ?_⟩
  · rw [h2, ← integral_const_mul]
    exact norm_integral_le_of_norm_le ((hi u).const_mul C)
      (.of_forall fun a => (hf a).norm_fderiv_le u)
  · rw [h3, ← integral_const_mul]
    exact norm_integral_le_of_norm_le ((hi u).const_mul C)
      (.of_forall fun a => (hf a).norm_fderiv_fderiv_le u)

/-- The derivative in a real parameter is measurable in the other variable. -/
private theorem aestronglyMeasurable_fderiv_real {X E : Type*} [MeasurableSpace X] {P : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : X → ℝ → E} (hg : ∀ a, Differentiable ℝ (g a))
    (hm : ∀ u, AEStronglyMeasurable (fun a => g a u) P) (u : ℝ) :
    AEStronglyMeasurable (fun a => fderiv ℝ (g a) u) P := by
  have h1 : AEStronglyMeasurable (fun a => deriv (g a) u) P :=
    aestronglyMeasurable_of_hasDerivAt_param (.of_forall fun a => (hg a u).hasDerivAt) hm
  simp only [← toSpanSingleton_deriv]
  exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ)).continuous.comp_aestronglyMeasurable h1

/-- An average of functions on `ℝ` with a common logarithmic bound of the derivatives. Here the
derivatives are automatically measurable in the other variable. -/
theorem HasLogBoundedDerivs.integral_real {X : Type*}
    [MeasurableSpace X] {P : Measure X} [NeZero P] {f : X → ℝ → ℝ} {C : ℝ}
    (hf : ∀ a, HasLogBoundedDerivs (f a) C) (hi : ∀ u, Integrable (fun a => f a u) P) :
    HasLogBoundedDerivs (fun u => ∫ a, f a u ∂P) C := by
  have hm1 := aestronglyMeasurable_fderiv_real (fun a => (hf a).differentiable)
    fun u => (hi u).aestronglyMeasurable
  exact .integral hf hi hm1
    (aestronglyMeasurable_fderiv_real (fun a => (hf a).differentiable_fderiv) hm1)
