/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Probability.Distributions.Poisson.Basic
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.TsumNonneg
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Moments
public import LeanMachineLearning.ForMathlib.Topology.Algebra.InfiniteSum.NatCast
public import TauCeti.Probability.Distributions.Poisson.Sum

/-!
# Sums of Poisson random variables

Poisson variables with summable rates are almost surely summable. The law of a finite independent
sum is `ProbabilityTheory.iIndepFun.hasLaw_sum_poissonMeasure` in Tau Ceti; the law of a countable
sum is computed in `CountableSumLaw.lean`.
-/

@[expose] public section

open MeasureTheory Real Filter Topology
open scoped NNReal ENNReal Nat

namespace ProbabilityTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A countable family of Poisson variables with summable rates is almost surely summable.
Independence is not needed for this conclusion. -/
theorem ae_summable_natCast_of_hasLaw_poissonMeasure [Countable ι] {X : ι → Ω → ℕ}
    {r : ι → ℝ≥0} (hLaw : ∀ i, HasLaw (X i) Po(r i) P) (hr : Summable r) :
    ∀ᵐ ω ∂P, Summable fun i => (X i ω : ℝ) := by
  have hcast : Measurable fun n : ℕ => (n : ℝ) := measurable_of_countable _
  have hint : ∀ i, Integrable (fun ω => (X i ω : ℝ)) P := fun i =>
    (hLaw i).integrable_comp (integrable_natCast_poissonMeasure (r i))
  have hmean : ∀ i, ∫ ω, (X i ω : ℝ) ∂P = r i := fun i => by
    calc
      ∫ ω, (X i ω : ℝ) ∂P = ∫ n, (n : ℝ) ∂Po(r i) :=
        (hLaw i).integral_comp hcast.aestronglyMeasurable
      _ = r i := TauCeti.Probability.integral_natCast_poissonMeasure (r i)
  refine (ae_summable_and_integrable_tsum_of_nonneg (fun _ _ => Nat.cast_nonneg _) hint ?_).1
  rw [show (fun i => ∫ ω, (X i ω : ℝ) ∂P) = fun i => (r i : ℝ) by ext i; exact hmean i]
  exact_mod_cast hr

/-- A Poisson random variable of rate zero is almost surely zero. -/
theorem HasLaw.ae_eq_zero_of_poisson_zero {X : Ω → ℕ}
    (hX : HasLaw X Po(0) P) : ∀ᵐ ω ∂P, X ω = 0 := by
  rw [TauCeti.Probability.poissonMeasure_zero] at hX
  have h : ∀ᵐ n ∂P.map X, n = 0 := by rw [hX.map_eq, ae_dirac_eq]; rfl
  exact ae_of_ae_map hX.aemeasurable h

end ProbabilityTheory
