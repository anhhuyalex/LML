/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.MatrixOps
public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.MatrixInverse
public import LeanMachineLearning.Optimization.NTK.Foundations.MatrixUtil

/-!
# Measurability of the orthogonal-complement projector

The general measurability lemmas for matrix expressions are in
`ForMathlib/MeasureTheory/MeasurableSpace/MatrixOps`.
-/

@[expose]
public section

open MeasureTheory Matrix

namespace NTK

section orthogonal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `1 - P` is measurable when the projector-valued map `P` is. -/
lemma measurable_orthogonalComplement {n : Type*} [DecidableEq n] {P : Ω → Matrix n n ℝ}
    (hP : Measurable P) : Measurable fun a => (1 - P a) := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  simp only [Matrix.sub_apply]
  exact measurable_const.sub (hP.eval_matrix (i := i) (j := j))

end orthogonal

end NTK

end
