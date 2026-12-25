/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Scalar matrices acting on tuples of vectors

A square matrix over `𝕜` acts on `n → F`, for a normed space `F`, by
`(M x) i = ∑ j, M i j • x j`. This is an algebra homomorphism into the bounded operators, so that
it carries the matrix exponential to the exponential of the operator.

## Main definitions

* `Matrix.piCLMAlgHom`: the action as an algebra homomorphism into `(n → F) →L[𝕜] n → F`.
-/

public section

namespace Matrix

variable {𝕜 n F : Type*} [NontriviallyNormedField 𝕜] [Fintype n] [DecidableEq n]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The action of a square scalar matrix on tuples of vectors. -/
noncomputable def piCLMAlgHom : Matrix n n 𝕜 →ₐ[𝕜] ((n → F) →L[𝕜] (n → F)) :=
  AlgHom.ofLinearMap
    { toFun := fun M => ContinuousLinearMap.pi fun i => ∑ j, M i j • ContinuousLinearMap.proj j
      map_add' := fun M N => by
        ext x i
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c M => by
        ext x i
        simp [mul_smul, Finset.smul_sum] }
    (by
      ext x i
      simp [Matrix.one_apply, ite_smul])
    fun M N => by
      ext x i
      simpa [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul] using
        Finset.sum_comm

@[simp]
theorem piCLMAlgHom_apply (M : Matrix n n 𝕜) (x : n → F) (i : n) :
    piCLMAlgHom (𝕜 := 𝕜) (F := F) M x i = ∑ j, M i j • x j := by
  simp [piCLMAlgHom]

end Matrix
