/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.ResolventBounds
public import TauCeti.Analysis.Matrix.MeasurableSpace
public import TauCeti.Analysis.Matrix.Resolvent.NormalizedTrace
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Measurability and integrability of resolvent traces of random Hermitian matrices

Tau Ceti proves that the normalised resolvent trace of a *continuous* family of Hermitian matrices
is integrable (`Continuous.integrable_normalizedResolventTrace`). These are the versions for a.e.
measurable families, as needed when the matrix entries are only random variables.

## Main results

* `AEMeasurable.normalizedResolventTrace`: the normalised resolvent trace of an a.e. measurable
  family of matrices is a.e. measurable.
* `AEMeasurable.integrable_normalizedResolventTrace`: for Hermitian matrices and a nonreal
  spectral parameter, it is integrable against every finite measure.

## References

These are routine consequences of the resolvent bound `‖(A - z)⁻¹‖ ≤ 1 / |Im z|`; they are not
stated in a source.
-/

public section

open MeasureTheory Matrix

variable {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n] {μ : Measure Ω}
  {H : Ω → Matrix n n ℂ}

/-- The normalised resolvent trace of a measurable family of matrices is measurable. -/
theorem Measurable.normalizedResolventTrace (hH : Measurable H) (z : ℂ) :
    Measurable fun ω => (H ω).normalizedResolventTrace z := by
  have h : Measurable fun A : Matrix n n ℂ => A.normalizedResolventTrace z := by
    simp only [Matrix.normalizedResolventTrace_def, Matrix.trace]
    refine measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)
    refine (TauCeti.measurable_matrix_inv.comp
      (Measurable.of_eval_matrix _ fun a b => ?_)).eval_matrix
    simp only [Matrix.sub_apply]
    exact Measurable.sub_const measurable_id.eval_matrix _
  exact h.comp hH

/-- The normalised resolvent trace of an a.e. measurable family of matrices is a.e. measurable. -/
theorem AEMeasurable.normalizedResolventTrace (hH : AEMeasurable H μ) (z : ℂ) :
    AEMeasurable (fun ω => (H ω).normalizedResolventTrace z) μ :=
  (measurable_id.normalizedResolventTrace z).comp_aemeasurable hH

/-- The normalised resolvent trace of an a.e. measurable family of Hermitian matrices, at a
nonreal spectral parameter, is integrable against every finite measure. -/
theorem AEMeasurable.integrable_normalizedResolventTrace [IsFiniteMeasure μ]
    (hH : AEMeasurable H μ) (hHh : ∀ ω, (H ω).IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun ω => (H ω).normalizedResolventTrace z) μ :=
  Integrable.of_bound (hH.normalizedResolventTrace z).aestronglyMeasurable |z.im|⁻¹
    (.of_forall fun ω => by
      rw [Matrix.normalizedResolventTrace_def]
      exact (hHh ω).norm_inv_card_mul_trace_inv_le hz)
