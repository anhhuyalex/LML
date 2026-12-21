/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.GramIsometry
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Basic

/-!
# Embedding a separable Hilbert space along an orthonormal sequence

A separable Hilbert space has a countable Hilbert basis.  Hence it embeds isometrically into every
Hilbert space `F` that contains an infinite orthonormal sequence.

As a consequence, families `h i` in a separable Hilbert space `E` and `x i` in such a space `F` with
the same Gram matrix are related by a linear isometry of the whole space `E` into `F`, once the
vectors `x i` are moved by one fixed linear isometry `J` of `F` into itself.  Without `J` this is
false: if the `x i` span `F` and the closed span of the `h i` is not `E`, no isometry of `E` into
`F` sends every `h i` to `x i`.  The isometry `J` makes room for the orthogonal complement.

## Main declarations

* `Orthonormal.countable_of_separableSpace`: an orthonormal family in a separable space is
  countable.
* `Orthonormal.exists_linearIsometry_of_separableSpace`: the isometric embedding.
* `Orthonormal.exists_linearIsometry_forall_inner_eq`: equal Gram matrices give an isometry of the
  whole space, after a fixed isometry of the target.
-/

@[expose] public section

open TopologicalSpace
open scoped InnerProductSpace

variable {𝕜 E F ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]


/-- **A separable Hilbert space embeds isometrically into every Hilbert space with an infinite
orthonormal sequence**: map a countable Hilbert basis into the sequence. -/
theorem Orthonormal.exists_linearIsometry_of_separableSpace [CompleteSpace E] [SeparableSpace E]
    [CompleteSpace F] {v : ℕ → F} (hv : Orthonormal 𝕜 v) : Nonempty (E →ₗᵢ[𝕜] F) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis 𝕜 E
  have := b.orthonormal.countable_of_separableSpace
  obtain ⟨f, hf⟩ := exists_injective_nat w
  exact ⟨(hv.comp f hf).orthogonalFamily.linearIsometry.comp b.repr.toLinearIsometry⟩

/-- **Equal Gram matrices give an isometry of the whole space, after one fixed isometry of the
target.**  Let `E` and `F` be separable Hilbert spaces and let `F` contain an infinite orthonormal
sequence.  There is a linear isometry `J` of `F` into itself such that, whenever families `h i` in
`E` and `x i` in `F` have the same inner products, some linear isometry `U : E → F` satisfies
`U (h i) = J (x i)` for all `i`. -/
theorem Orthonormal.exists_linearIsometry_forall_inner_eq [CompleteSpace E] [SeparableSpace E]
    [CompleteSpace F] [SeparableSpace F] {v : ℕ → F} (hv : Orthonormal 𝕜 v) :
    ∃ J : F →ₗᵢ[𝕜] F, ∀ (h : ι → E) (x : ι → F), (∀ i j, ⟪x i, x j⟫_𝕜 = ⟪h i, h j⟫_𝕜) →
      ∃ U : E →ₗᵢ[𝕜] F, ∀ i, U (h i) = J (x i) := by
  have : SeparableSpace (WithLp 2 (E × F)) :=
    (WithLp.homeomorphProd 2 E F).symm.surjective.denseRange.separableSpace
      (WithLp.homeomorphProd 2 E F).symm.continuous
  obtain ⟨T⟩ := hv.exists_linearIsometry_of_separableSpace (E := WithLp 2 (E × F))
  let j : F →ₗᵢ[𝕜] WithLp 2 (E × F) :=
    ⟨(WithLp.linearEquiv 2 𝕜 (E × F)).symm.toLinearMap ∘ₗ LinearMap.inr 𝕜 E F,
      fun y => WithLp.norm_toLp_snd 2 E F y⟩
  refine ⟨T.comp j, fun h x hxh => ?_⟩
  obtain ⟨U, hU⟩ := exists_linearIsometry_of_inner_eq hxh
  exact ⟨T.comp U, fun i => congrArg T (hU i)⟩
