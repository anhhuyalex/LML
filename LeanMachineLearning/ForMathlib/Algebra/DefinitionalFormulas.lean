/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.Covariance

/-!
# Defining formulas of three Mathlib definitions, for rewriting

Proofs rewrite with a named lemma instead of unfolding the definition:

* `discrim_def`: `discrim a b c = b ^ 2 - 4 * a * c`;
* `dotProduct_eq_sum`: `v ⬝ᵥ w = ∑ i, v i * w i`;
* `MeasureTheory.Measure.bind_def`: `m.bind f = (m.map f).join`;
* `ProbabilityTheory.mgf_def` and `ProbabilityTheory.covariance_def`.
-/

@[expose] public section

/-- The defining formula of `discrim`, for rewriting. -/
theorem discrim_def {R : Type*} [Ring R] (a b c : R) : discrim a b c = b ^ 2 - 4 * a * c := rfl

/-- The defining formula of `dotProduct`, for rewriting. -/
theorem dotProduct_eq_sum {m α : Type*} [Fintype m] [Mul α] [AddCommMonoid α] (v w : m → α) :
    v ⬝ᵥ w = ∑ i, v i * w i := rfl

/-- The defining formula of `Measure.bind`, for rewriting. -/
theorem MeasureTheory.Measure.bind_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (m : Measure α) (f : α → Measure β) : m.bind f = (m.map f).join := rfl

/-- The defining formula of `mgf`, for rewriting. -/
theorem ProbabilityTheory.mgf_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ)
    (μ : MeasureTheory.Measure Ω) (t : ℝ) :
    ProbabilityTheory.mgf X μ t = ∫ ω, Real.exp (t * X ω) ∂μ := rfl

/-- The defining formula of `covariance`, for rewriting. -/
theorem ProbabilityTheory.covariance_def {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ)
    (μ : MeasureTheory.Measure Ω) :
    ProbabilityTheory.covariance X Y μ =
      ∫ ω, (X ω - ∫ ω', X ω' ∂μ) * (Y ω - ∫ ω', Y ω' ∂μ) ∂μ := rfl
