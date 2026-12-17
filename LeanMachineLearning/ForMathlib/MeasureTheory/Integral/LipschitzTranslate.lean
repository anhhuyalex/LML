/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The mean over the translates of a Lipschitz function

Let `μ` be a finite measure on a normed space and `φ` a Lipschitz map to a normed space. This file
studies `m ↦ ∫ φ (x + m) dμ`. The function `φ` does not have to be differentiable everywhere, as in
the example `φ = |·|`.

* `LipschitzWith.lipschitzWith_integral_comp_add`: this function is Lipschitz.
* `LipschitzWith.hasFDerivAt_integral_comp_add`: it is differentiable at `m` if `φ` is
  differentiable at `x + m` for almost every `x`.
* `LipschitzWith.hasDerivAt_integral_comp_add`: the same for functions on the line.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal

/-- **The mean over the translates of a Lipschitz function is Lipschitz** in the translation. If `φ`
is integrable, then all its translates are. -/
theorem LipschitzWith.lipschitzWith_integral_comp_add {E F : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [SecondCountableTopologyEither E F] {μ : Measure E} [IsFiniteMeasure μ] {φ : E → F} {C : ℝ≥0}
    (hφ : LipschitzWith C φ) (hi : Integrable φ μ) :
    (∀ m, Integrable (fun x => φ (x + m)) μ) ∧
      LipschitzWith (C * measureUnivNNReal μ) fun m => ∫ x, φ (x + m) ∂μ := by
  have h1 : ∀ m m' x, ‖φ (x + m) - φ (x + m')‖ ≤ C * dist m m' := fun m m' x => by
    simpa [dist_eq_norm] using hφ.dist_le_mul (x + m) (x + m')
  have h2 : ∀ m, Integrable (fun x => φ (x + m)) μ := fun m => by
    have h : Integrable (fun x => φ (x + m) - φ (x + 0)) μ :=
      .of_bound (((hφ.continuous.comp (by fun_prop)).sub
        (hφ.continuous.comp (by fun_prop))).aestronglyMeasurable) _ (ae_of_all _ (h1 m 0))
    simpa [Pi.add_def] using h.add hi
  refine ⟨h2, .of_dist_le_mul fun m m' => ?_⟩
  rw [dist_eq_norm, ← integral_sub (h2 m) (h2 m')]
  refine (norm_integral_le_of_norm_le_const (ae_of_all _ (h1 m m'))).trans_eq ?_
  rw [NNReal.coe_mul, show (measureUnivNNReal μ : ℝ) = μ.real univ from rfl]
  ring

/-- **Differentiation in the translation.** Let `φ` be Lipschitz, and let `φ` be differentiable at
`x + m` for almost every `x`. Then `m ↦ ∫ φ (x + m) dμ` is differentiable at `m`, and the derivative
is the mean of the derivatives. -/
theorem LipschitzWith.hasFDerivAt_integral_comp_add {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [SecondCountableTopologyEither E F] {μ : Measure E} [IsFiniteMeasure μ] {φ : E → F} {C : ℝ≥0}
    (hφ : LipschitzWith C φ) {m : E} {φ' : E → E →L[ℝ] F} (hi : Integrable (fun x => φ (x + m)) μ)
    (hφ' : AEStronglyMeasurable φ' μ) (hd : ∀ᵐ x ∂μ, HasFDerivAt φ (φ' x) (x + m)) :
    Integrable φ' μ ∧
      HasFDerivAt (fun m => ∫ x, φ (x + m) ∂μ) (∫ x, φ' x ∂μ) m := by
  refine hasFDerivAt_integral_of_dominated_loc_of_lip (F := fun m x => φ (x + m))
    (bound := fun _ => (C : ℝ)) univ_mem (.of_forall fun y =>
      (hφ.continuous.comp (by fun_prop)).aestronglyMeasurable)
    hi hφ' (ae_of_all _ fun x => ?_) (integrable_const _) (hd.mono fun x hx => ?_)
  · rw [Real.nnabs_of_nonneg (NNReal.coe_nonneg C), Real.toNNReal_coe]
    simpa [Function.comp_def] using (hφ.comp (isometry_add_left x).lipschitzWith).lipschitzOnWith
      (s := univ)
  · simpa [Function.comp_def] using hx.comp m ((hasFDerivAt_id m).const_add x)

/-- **Differentiation in the translation on the line.** Let `φ` be Lipschitz, and let `φ` have the
derivative `φ' x` at `x + m` for almost every `x`. Then the derivative of `m ↦ ∫ φ (x + m) dμ` at
`m` is `∫ φ' dμ`. -/
theorem LipschitzWith.hasDerivAt_integral_comp_add {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure ℝ} [IsFiniteMeasure μ] {φ φ' : ℝ → F} {C : ℝ≥0}
    (hφ : LipschitzWith C φ) {m : ℝ} (hi : Integrable (fun x => φ (x + m)) μ)
    (hφ' : AEStronglyMeasurable φ' μ) (hd : ∀ᵐ x ∂μ, HasDerivAt φ (φ' x) (x + m)) :
    Integrable φ' μ ∧ HasDerivAt (fun m => ∫ x, φ (x + m) ∂μ) (∫ x, φ' x ∂μ) m := by
  have h := hφ.hasFDerivAt_integral_comp_add hi
    ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := F)).continuous.comp_aestronglyMeasurable
      hφ') (hd.mono fun x hx => hx.hasFDerivAt)
  have hi' : Integrable φ' μ := by
    simpa using h.1.apply_continuousLinearMap (1 : ℝ)
  refine ⟨hi', h.2.hasDerivAt.congr_deriv ?_⟩
  rw [ContinuousLinearMap.integral_apply h.1]
  simp
