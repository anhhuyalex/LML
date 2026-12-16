/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Topology.Instances.Matrix

/-!
# Measurability of the matrix inverse

Over a second-countable topological field with a measurable inversion, the nonsingular inverse of a
square matrix is a measurable function of the matrix. It is `det⁻¹ • adjugate`, so singular
matrices are sent to `0`.
-/

@[expose]
public section

namespace Matrix

/-- The matrix inverse is measurable (it is `det⁻¹ • adjugate`, with the convention `0⁻¹ = 0`). -/
@[fun_prop]
theorem measurable_nonsing_inv {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Field 𝕜]
    [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [SecondCountableTopology 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] [MeasurableInv 𝕜] : Measurable fun A : Matrix n n 𝕜 => A⁻¹ := by
  have h : (fun A : Matrix n n 𝕜 => A⁻¹) = fun A => (A.det)⁻¹ • A.adjugate := by
    funext A; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [h]
  have hdet : Measurable fun A : Matrix n n 𝕜 => (A.det)⁻¹ :=
    (continuous_id.matrix_det).measurable.inv
  have hadj : Measurable fun A : Matrix n n 𝕜 => A.adjugate :=
    (continuous_id.matrix_adjugate).measurable
  exact Measurable.of_eval_matrix _ fun i j => hdet.mul hadj.eval_matrix

end Matrix

end
