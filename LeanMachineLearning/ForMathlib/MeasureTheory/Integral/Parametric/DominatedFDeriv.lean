/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.ContDiffParametric
import TauCeti.Analysis.Calculus.FDeriv.Measurable

/-!
# Integrals of functions with a common integrable bound on their derivatives

Let `Φ a : E → F` be functions indexed by a measure space, whose derivatives satisfy
`‖D(Φ a) x‖ ≤ w a` for every `x`, with `w` integrable. Then `x ↦ ∫ Φ a x dμ(a)` is differentiable,
its derivative is `∫ D(Φ a) x dμ(a)` and is at most `∫ w dμ`, and it is of class `C¹` if every `Φ a`
is. The measurability of `a ↦ D(Φ a) x` is automatic on a finite-dimensional space `E`, so, unlike
in `MeasureTheory.contDiff_one_integral_of_dominated`, it is not a hypothesis. The scalar field is
`ℝ` or `ℂ`.

## Main results

* `MeasureTheory.hasFDerivAt_integral_of_norm_fderiv_le`: the derivative of the integral.
* `MeasureTheory.norm_fderiv_integral_le_integral`: the bound on the derivative.
* `MeasureTheory.integrable_fderiv_apply_and_fderiv_integral_apply`: directional derivatives.
* `MeasureTheory.contDiff_one_integral_of_norm_fderiv_le`: continuous differentiability.
-/

public section

open Filter

namespace MeasureTheory

variable {α E F : Type*} (𝕜 : Type*) [RCLike 𝕜] [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedSpace 𝕜 F] {Φ : α → E → F} {w : α → ℝ}

omit [NormedSpace ℝ F] in
/-- The derivatives `D(Φ a) x` are integrable in `a`. -/
theorem integrable_fderiv_of_norm_fderiv_le (hi : ∀ x, Integrable (fun a ↦ Φ a x) μ)
    (hd : ∀ᵐ a ∂μ, Differentiable 𝕜 (Φ a)) (hw : Integrable w μ)
    (hb : ∀ᵐ a ∂μ, ∀ x, ‖fderiv 𝕜 (Φ a) x‖ ≤ w a) (x : E) :
    Integrable (fun a ↦ fderiv 𝕜 (Φ a) x) μ :=
  hw.mono' (TauCeti.aestronglyMeasurable_fderiv_of_ae_differentiableAt
    (.of_forall fun y ↦ (hi y).aestronglyMeasurable) (hd.mono fun _ h ↦ h x))
    (hb.mono fun _ h ↦ h x)

/-- **Differentiation under the integral** for functions with a common integrable bound on their
derivatives. -/
theorem hasFDerivAt_integral_of_norm_fderiv_le (hi : ∀ x, Integrable (fun a ↦ Φ a x) μ)
    (hd : ∀ᵐ a ∂μ, Differentiable 𝕜 (Φ a)) (hw : Integrable w μ)
    (hb : ∀ᵐ a ∂μ, ∀ x, ‖fderiv 𝕜 (Φ a) x‖ ≤ w a) (x : E) :
    HasFDerivAt (fun x ↦ ∫ a, Φ a x ∂μ) (∫ a, fderiv 𝕜 (Φ a) x ∂μ) x :=
  hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ)
    (F' := fun x a ↦ fderiv 𝕜 (Φ a) x) univ_mem
    (.of_forall fun y ↦ (hi y).aestronglyMeasurable) (hi x)
    (integrable_fderiv_of_norm_fderiv_le 𝕜 hi hd hw hb x).aestronglyMeasurable
    (hb.mono fun _ h y _ ↦ h y) hw (hd.mono fun _ h y _ ↦ (h y).hasFDerivAt)

/-- The derivative of the integral is at most the integral of the common bound. -/
theorem norm_fderiv_integral_le_integral (hi : ∀ x, Integrable (fun a ↦ Φ a x) μ)
    (hd : ∀ᵐ a ∂μ, Differentiable 𝕜 (Φ a)) (hw : Integrable w μ)
    (hb : ∀ᵐ a ∂μ, ∀ x, ‖fderiv 𝕜 (Φ a) x‖ ≤ w a) (x : E) :
    ‖fderiv 𝕜 (fun x ↦ ∫ a, Φ a x ∂μ) x‖ ≤ ∫ a, w a ∂μ := by
  rw [(hasFDerivAt_integral_of_norm_fderiv_le 𝕜 hi hd hw hb x).fderiv]
  exact norm_integral_le_of_norm_le hw (hb.mono fun _ h ↦ h x)

/-- Directional derivatives of the integral are integrals of directional derivatives. -/
theorem integrable_fderiv_apply_and_fderiv_integral_apply
    (hi : ∀ x, Integrable (fun a ↦ Φ a x) μ)
    (hd : ∀ᵐ a ∂μ, Differentiable 𝕜 (Φ a)) (hw : Integrable w μ)
    (hb : ∀ᵐ a ∂μ, ∀ x, ‖fderiv 𝕜 (Φ a) x‖ ≤ w a) (x v : E) :
    Integrable (fun a ↦ fderiv 𝕜 (Φ a) x v) μ ∧
      fderiv 𝕜 (fun x ↦ ∫ a, Φ a x ∂μ) x v = ∫ a, fderiv 𝕜 (Φ a) x v ∂μ := by
  have h := integrable_fderiv_of_norm_fderiv_le 𝕜 hi hd hw hb x
  refine ⟨h.apply_continuousLinearMap v, ?_⟩
  rw [(hasFDerivAt_integral_of_norm_fderiv_le 𝕜 hi hd hw hb x).fderiv,
    ContinuousLinearMap.integral_apply h]

/-- **The integral of `C¹` functions with a common integrable bound on their derivatives is
`C¹`.** -/
theorem contDiff_one_integral_of_norm_fderiv_le (hi : ∀ x, Integrable (fun a ↦ Φ a x) μ)
    (hd : ∀ᵐ a ∂μ, ContDiff 𝕜 1 (Φ a)) (hw : Integrable w μ)
    (hb : ∀ᵐ a ∂μ, ∀ x, ‖fderiv 𝕜 (Φ a) x‖ ≤ w a) :
    ContDiff 𝕜 1 (fun x ↦ ∫ a, Φ a x ∂μ) :=
  (contDiff_one_integral_of_dominated (G := fun x a ↦ Φ a x) hi hd
    (fun x ↦ (integrable_fderiv_of_norm_fderiv_le 𝕜 hi
      (hd.mono fun _ h ↦ h.differentiable (by simp)) hw hb x).aestronglyMeasurable)
    fun _ ↦ ⟨Set.univ, univ_mem, w, hw, hb.mono fun _ h x _ ↦ h x⟩).1

end MeasureTheory
