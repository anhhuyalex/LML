/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Gradient of a constant multiple

Mathlib has `HasFDerivAt.const_mul` and `fderiv_const_smul` (which need differentiability), but no
statement for `gradient`. The lemma below needs no differentiability hypothesis: for `c ≠ 0` a
function and its multiple by `c` are differentiable at the same points, and off those points both
gradients vanish.
-/

@[expose] public section

open scoped Gradient

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
