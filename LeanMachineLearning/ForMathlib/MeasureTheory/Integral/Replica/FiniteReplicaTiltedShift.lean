/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
public import TauCeti.MeasureTheory.Measure.Tilted
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Probability.Moments.Variance

/-!
# A constant shift of the energy does not change the Gibbs measure

`μ.tilted (fun a => f a + c) = μ.tilted f` (`Measure.tilted_add_const` of Tau Ceti), so the replica
averages of both are equal. This is
the reason why an additive Gaussian that does not depend on the configuration (such as the
diagonal part of the SK Hamiltonian) drops out of every Gibbs average.
-/

@[expose] public section

open Finset

namespace MeasureTheory

variable {α R : Type*} [MeasurableSpace α]

/-- **Constant shifts cancel in replica averages** of the tilts of an arbitrary measure. -/
theorem integral_pi_tilted_add_const [Fintype R] (μ : Measure α) (f : α → ℝ) (c : ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Ψ : (R → α) → E) :
    ∫ σ, Ψ σ ∂(Measure.pi fun _ : R => μ.tilted fun a => f a + c) =
      ∫ σ, Ψ σ ∂(Measure.pi fun _ : R => μ.tilted f) := by
  rw [Measure.tilted_add_const]

/-- **Constant shifts cancel in replica Gibbs averages.** The counting-measure case of
`integral_pi_tilted_add_const`. -/
theorem integral_pi_count_tilted_add_const [Fintype R] (f : α → ℝ) (c : ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Ψ : (R → α) → E) :
    ∫ σ, Ψ σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun a => f a + c) =
      ∫ σ, Ψ σ ∂(Measure.pi fun _ : R => Measure.count.tilted f) :=
  integral_pi_tilted_add_const Measure.count f c Ψ

end MeasureTheory
