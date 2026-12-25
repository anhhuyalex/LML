/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Functions which factor through a continuous linear map

A function `f` of `g` which depends only on `T g`, for a continuous linear map `T`, has its gradient
in the orthogonal complement of `ker T`, so its gradient flow never leaves the translate
`w₀ + (ker T)ᗮ`. On such a translate `T` is injective.

## Main results

* `gradient_mem_orthogonal_ker`: the gradient of a function which factors through `T` is orthogonal
  to the kernel of `T`.
* `ContinuousLinearMap.isCompact_setOf_sub_mem_orthogonal_ker`: in finite dimensions, the points of
  `w₀ + (ker T)ᗮ` which `T` sends into a compact set form a compact set.
* `isMinOn_preimage_of_isMinOn_sub_mem_orthogonal_ker`: minimizing over that slice is enough.
-/

public section

open InnerProductSpace
open scoped Gradient RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- If `f g` depends only on `T g`, then every gradient of `f` is orthogonal to `ker T`. No
differentiability is needed, the gradient being `0` where `f` is not differentiable. -/
theorem gradient_mem_orthogonal_ker [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F)
    {f : E → ℝ} (hf : ∀ g g', T g = T g' → f g = f g') (g : E) : ∇ f g ∈ T.kerᗮ := by
  by_cases hd : DifferentiableAt ℝ f g
  · refine (Submodule.mem_orthogonal' _ _).2 fun v hv => ?_
    have hconst : (fun t : ℝ => f (g + t • v)) = fun _ => f g := funext fun t => by
      refine hf _ _ ?_
      simp [show T v = 0 from hv]
    have h : HasLineDerivAt ℝ f (fderiv ℝ f g v) g v := hd.hasFDerivAt.hasLineDerivAt v
    unfold HasLineDerivAt at h
    rw [hconst] at h
    rw [gradient, toDual_symm_apply]
    exact h.unique (hasDerivAt_const _ _)
  · rw [gradient_eq_zero_of_not_differentiableAt hd]
    exact zero_mem _

omit [CompleteSpace E] in
/-- The points `g` of the translate `w₀ + (ker T)ᗮ` with `T g` in a compact set form a compact
set, when the domain of `T` is finite-dimensional. -/
theorem ContinuousLinearMap.isCompact_setOf_sub_mem_orthogonal_ker [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ E] (T : E →L[ℝ] F) {Q : Set F} (hQ : IsCompact Q)
    (w₀ : E) : IsCompact {g | T g ∈ Q ∧ g - w₀ ∈ T.kerᗮ} := by
  set S : T.kerᗮ →ₗ[ℝ] F := T.toLinearMap ∘ₗ T.kerᗮ.subtype with hS
  have hker : LinearMap.ker S = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun x hx => Subtype.ext ?_
    have hx' : (x : E) ∈ T.ker := hx
    exact inner_self_eq_zero.1 (x.property _ hx')
  have hpre : IsCompact (S ⁻¹' ((fun y => y - T w₀) '' Q)) :=
    (LinearMap.isClosedEmbedding_of_injective hker).isCompact_preimage
      (hQ.image (continuous_sub_right _))
  convert hpre.image (f := fun x : T.kerᗮ => w₀ + (x : E)) (by fun_prop) using 1
  ext g
  constructor
  · rintro ⟨hg, hgw⟩
    exact ⟨⟨g - w₀, hgw⟩, ⟨T g, hg, by simp [hS]⟩, by simp⟩
  · rintro ⟨x, ⟨y, hy, hxy⟩, rfl⟩
    have : T (w₀ + (x : E)) = y := by
      have h : y - T w₀ = T (x : E) := hxy
      rw [map_add, ← h, add_sub_cancel]
    exact ⟨this ▸ hy, by simp⟩

/-- Let `f g` depend only on `T g`. A minimizer of `f` over the sublevel set of `w₀` in the slice
`w₀ + (ker T)ᗮ` of `T ⁻¹' P` minimizes `f` over all of `T ⁻¹' P`. -/
theorem isMinOn_preimage_of_isMinOn_sub_mem_orthogonal_ker [NormedAddCommGroup F]
    [NormedSpace ℝ F] (T : E →L[ℝ] F) {f : E → ℝ} (hf : ∀ g g', T g = T g' → f g = f g')
    {P : Set F} {w₀ z : E} (hz : f z ≤ f w₀)
    (hmin : IsMinOn f {g | T g ∈ P ∧ g - w₀ ∈ T.kerᗮ ∧ f g ≤ f w₀} z) :
    IsMinOn f (T ⁻¹' P) z := fun g hg => by
  have : IsClosed (T.ker : Set E) := T.isClosed_ker
  have : CompleteSpace T.ker := this.completeSpace_coe
  obtain ⟨g', hg', heq⟩ : ∃ g', g' - w₀ ∈ T.kerᗮ ∧ T g' = T g := by
    refine ⟨w₀ + T.kerᗮ.starProjection (g - w₀), ?_, ?_⟩
    · rw [add_sub_cancel_left]
      exact Submodule.starProjection_apply_mem _ _
    have h := Submodule.sub_starProjection_mem_orthogonal (K := T.kerᗮ) (g - w₀)
    rw [Submodule.orthogonal_orthogonal] at h
    have h0 : T (g - w₀ - T.kerᗮ.starProjection (g - w₀)) = 0 := h
    rw [map_sub, map_sub, sub_eq_zero] at h0
    rw [map_add, ← h0, add_sub_cancel]
  have hfg : f g' = f g := hf _ _ heq
  change f z ≤ f g
  rcases le_or_gt (f g') (f w₀) with h | h
  · have hg'P : T g' ∈ P := heq ▸ hg
    exact hfg ▸ hmin ⟨hg'P, hg', h⟩
  · exact hz.trans (hfg ▸ h.le)
