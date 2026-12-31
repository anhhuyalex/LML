/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Subspace

/-!
# Inner products of series along an orthogonal family

Mathlib has the statement `lp.hasSum_inner` for the Hilbert sum and
`HilbertBasis.hasSum_inner_mul_inner` for a Hilbert basis. This file has it for convergent series
along any orthogonal family; the space need not be complete.

## Main results

* `OrthogonalFamily.hasSum_inner`: if `∑ V i (f i) = x` and `∑ V i (g i) = y`, then
  `∑ ⟪f i, g i⟫ = ⟪x, y⟫`.
-/

public section

open scoped InnerProductSpace

/-- **The inner product of two series along an orthogonal family** is the sum of the inner products
of the terms. -/
theorem OrthogonalFamily.hasSum_inner {𝕜 E ι : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {G : ι → Type*} [∀ i, SeminormedAddCommGroup (G i)]
    [∀ i, InnerProductSpace 𝕜 (G i)] {V : ∀ i, G i →ₗᵢ[𝕜] E} (hV : OrthogonalFamily 𝕜 G V)
    {f g : ∀ i, G i} {x y : E} (hf : HasSum (fun i => V i (f i)) x)
    (hg : HasSum (fun i => V i (g i)) y) : HasSum (fun i => ⟪f i, g i⟫_𝕜) ⟪x, y⟫_𝕜 := by
  classical
  have h (i : ι) : ⟪V i (f i), y⟫_𝕜 = ⟪f i, g i⟫_𝕜 := by
    refine (hg.mapL (innerSL 𝕜 (V i (f i)))).unique ((hasSum_ite_eq i _).congr_fun fun j => ?_)
    rw [innerSL_apply_apply]
    split_ifs with hij
    · subst hij
      exact (V j).inner_map_map _ _
    · exact hV (Ne.symm hij) _ _
  have h2 := (hf.mapL (innerSL 𝕜 y)).map (starRingEnd 𝕜) RCLike.continuous_conj
  simpa only [Function.comp_def, innerSL_apply_apply, inner_conj_symm, h] using h2

end
