/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Group.Arithmetic
public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct

/-!
# Measurability of matrix expressions

Products, transposes, traces and matrix-vector products of measurable matrix- and vector-valued
maps are measurable, over any type with measurable addition and multiplication. Tau Ceti's
`TauCeti.measurable_matrix_mul` is the statement for the multiplication map on pairs.
-/

@[expose] public section

open Matrix

variable {Z R m n p : Type*} [MeasurableSpace Z] [MeasurableSpace R]

/-- A matrix built entrywise from a measurable family of rows is measurable. -/
@[fun_prop]
theorem Measurable.matrix_of {f : Z → m → n → R} (hf : Measurable f) :
    Measurable fun z => (Matrix.of (f z) : Matrix m n R) :=
  Measurable.of_eval_matrix _ fun i k => (measurable_pi_apply k).comp
    ((measurable_pi_apply i).comp hf)

/-- The transpose of a measurable matrix-valued map is measurable. -/
@[fun_prop]
theorem Measurable.matrix_transpose {A : Z → Matrix m n R} (hA : Measurable A) :
    Measurable fun z => (A z)ᵀ :=
  Measurable.of_eval_matrix _ fun i j => hA.eval_matrix (i := j) (j := i)

section Semiring

variable [AddCommMonoid R] [MeasurableAdd₂ R]

/-- The trace of a measurable square-matrix-valued map is measurable. -/
@[fun_prop]
theorem Measurable.matrix_trace [Fintype n] {A : Z → Matrix n n R} (hA : Measurable A) :
    Measurable fun z => (A z).trace :=
  Finset.measurable_sum _ fun i _ => hA.eval_matrix (i := i) (j := i)

variable [Mul R] [MeasurableMul₂ R]

/-- The product of measurable matrix-valued maps is measurable. -/
@[fun_prop]
theorem Measurable.matrix_mul [Fintype n] {A : Z → Matrix m n R} {B : Z → Matrix n p R}
    (hA : Measurable A) (hB : Measurable B) : Measurable fun z => A z * B z := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ => hA.eval_matrix.mul hB.eval_matrix

/-- Right multiplication of an array of rows by a fixed matrix, `W ↦ W Q`, is measurable. -/
@[fun_prop]
theorem Matrix.measurable_array_mul_const [Fintype n] (Q : Matrix n p R) :
    Measurable fun W : m → n → R => fun i k => (Matrix.of W * Q) i k :=
  Measurable.matrix_mul (Measurable.matrix_of measurable_id) measurable_const

end Semiring

/-- The matrix-vector product of measurable maps is measurable. -/
@[fun_prop]
theorem Measurable.matrix_mulVec [NonUnitalNonAssocSemiring R] [MeasurableAdd₂ R]
    [MeasurableMul₂ R] [Fintype n] {A : Z → Matrix m n R} {v : Z → n → R} (hA : Measurable A)
    (hv : Measurable v) : Measurable fun z => A z *ᵥ v z :=
  Measurable.of_eval fun _ => Finset.measurable_sum _ fun k _ =>
    hA.eval_matrix.mul ((measurable_pi_apply k).comp hv)
