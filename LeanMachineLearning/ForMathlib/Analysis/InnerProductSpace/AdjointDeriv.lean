/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# The derivative of the adjoint of a family of operators

* `HasDerivAt.adjoint`: if `A` has the derivative `A'` at `t`, then `s ↦ (A s)†` has the derivative
  `A'†` at `t`.
-/

public section

open ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The adjoint of a differentiable family of operators has the adjoint of the derivative as its
derivative. -/
theorem HasDerivAt.adjoint {A : ℝ → E →L[ℝ] F} {A' : E →L[ℝ] F} {t : ℝ} (hA : HasDerivAt A A' t) :
    HasDerivAt (fun s => ContinuousLinearMap.adjoint (A s)) (ContinuousLinearMap.adjoint A') t :=
  ((ContinuousLinearMap.adjoint :
    (E →L[ℝ] F) ≃ₗᵢ⋆[ℝ] _).toContinuousLinearEquiv.toContinuousLinearMap
    |>.hasFDerivAt).comp_hasDerivAt t hA
