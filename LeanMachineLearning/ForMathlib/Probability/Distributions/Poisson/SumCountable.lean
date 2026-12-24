/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Probability.Distributions.Poisson.Basic
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Moments
public import TauCeti.Probability.Distributions.Poisson.CountableSum -- shake: keep
public import TauCeti.Probability.Distributions.Poisson.Sum

/-!
# Sums of Poisson random variables

A Poisson variable of rate zero is almost surely zero. The law of a finite independent sum is
`ProbabilityTheory.iIndepFun.hasLaw_sum_poissonMeasure` in Tau Ceti, and if the rates are summable,
then almost surely only finitely many variables are nonzero
(`TauCeti.Probability.ae_finite_support_of_hasLaw_poissonMeasure`). The law of a countable sum is
computed in `CountableSumLaw.lean`.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A Poisson random variable of rate zero is almost surely zero. -/
theorem HasLaw.ae_eq_zero_of_poisson_zero {X : Ω → ℕ}
    (hX : HasLaw X Po(0) P) : ∀ᵐ ω ∂P, X ω = 0 := by
  rw [TauCeti.Probability.poissonMeasure_zero] at hX
  have h : ∀ᵐ n ∂P.map X, n = 0 := by rw [hX.map_eq, ae_dirac_eq]; rfl
  exact ae_of_ae_map hX.aemeasurable h

end ProbabilityTheory
