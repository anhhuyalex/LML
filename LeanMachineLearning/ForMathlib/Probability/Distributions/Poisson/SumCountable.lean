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

/-!
# Sums of Poisson random variables

This file extends the binary Poisson convolution theorem in Mathlib to finite independent
families. The law of a countable sum is computed in `CountableSumLaw.lean`.
-/

@[expose] public section

open MeasureTheory Real Filter Topology
open scoped NNReal ENNReal Nat

namespace ProbabilityTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The mean of a Poisson random variable with rate `r` is `r` (a restatement of
`ProbabilityTheory.integral_id_poissonMeasure`). -/
theorem integral_natCast_poissonMeasure (r : ℝ≥0) :
    ∫ n : ℕ, (n : ℝ) ∂Po(r) = r :=
  integral_id_poissonMeasure r

/-- The natural-number embedding is integrable under every Poisson law (a restatement of
`ProbabilityTheory.integrable_id_poissonMeasure`). -/
theorem integrable_natCast_poissonMeasure (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ)) Po(r) :=
  integrable_id_poissonMeasure r

/-- The mean of a Poisson law with rate `r`, as an extended nonnegative integral. -/
theorem lintegral_natCast_poissonMeasure (r : ℝ≥0) :
    ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂Po(r) = r := by
  change ∫⁻ n : ℕ, ((n : ℝ≥0) : ℝ≥0∞) ∂Po(r) = _
  rw [lintegral_coe_eq_integral _ (by simpa using integrable_natCast_poissonMeasure r)]
  rw [show (∫ n : ℕ, ((n : ℝ≥0) : ℝ) ∂Po(r)) = ∫ n : ℕ, (n : ℝ) ∂Po(r) from rfl,
    integral_natCast_poissonMeasure]
  simp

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
      _ = r i := integral_natCast_poissonMeasure (r i)
  refine (ae_summable_and_integrable_tsum_of_nonneg (fun _ _ => Nat.cast_nonneg _) hint ?_).1
  rw [show (fun i => ∫ ω, (X i ω : ℝ) ∂P) = fun i => (r i : ℝ) by ext i; exact hmean i]
  exact_mod_cast hr

/-- The Poisson law of rate zero is the point mass at zero. -/
theorem poissonMeasure_zero : Po(0) = Measure.dirac 0 := by
  refine Measure.ext_of_singleton fun n => ?_
  rcases n with _ | n <;> simp [poissonMeasure_singleton, zero_pow]

/-- A Poisson random variable of rate zero is almost surely zero. -/
theorem HasLaw.ae_eq_zero_of_poisson_zero {X : Ω → ℕ}
    (hX : HasLaw X Po(0) P) : ∀ᵐ ω ∂P, X ω = 0 := by
  rw [poissonMeasure_zero] at hX
  have h : ∀ᵐ n ∂P.map X, n = 0 := by rw [hX.map_eq, ae_dirac_eq]; rfl
  exact ae_of_ae_map hX.aemeasurable h

/-- A finite sum of mutually independent Poisson random variables is Poisson, with rate equal
to the sum of the rates. -/
theorem iIndepFun.hasLaw_sum_poissonMeasure {X : ι → Ω → ℕ} {r : ι → ℝ≥0}
    (hX : iIndepFun X P) (hLaw : ∀ i, HasLaw (X i) Po(r i) P) (s : Finset ι) :
    HasLaw (fun ω => ∑ i ∈ s, X i ω) Po(∑ i ∈ s, r i) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
      simpa only [Finset.sum_empty, poissonMeasure_zero] using
        hasLaw_dirac_of_ae_eq (P := P) (X := fun _ : Ω => 0) (x := 0) (Filter.EventuallyEq.refl _ _)
  | @insert i s hi hs =>
      have hsum : HasLaw (fun ω => ∑ j ∈ s, X j ω) Po(∑ j ∈ s, r j) P := hs
      have hindep : IndepFun (X i) (fun ω => ∑ j ∈ s, X j ω) P := by
        convert (hX.indepFun_finsetSum_of_notMem₀
          (fun j => (hLaw j).aemeasurable) hi).symm using 1
        ext ω
        simp [Finset.sum_apply]
      have hadd := hindep.hasLaw_add_poissonMeasure (hLaw i) hsum
      rw [Finset.sum_insert hi]
      exact hadd.congr (ae_of_all P fun ω => by
        change (∑ j ∈ insert i s, X j ω) = X i ω + ∑ j ∈ s, X j ω
        rw [Finset.sum_insert hi])

/-- The sum of a finite mutually independent family of Poisson random variables is Poisson. -/
theorem iIndepFun.hasLaw_fun_sum_poissonMeasure [Fintype ι] {X : ι → Ω → ℕ}
    {r : ι → ℝ≥0} (hX : iIndepFun X P) (hLaw : ∀ i, HasLaw (X i) Po(r i) P) :
    HasLaw (fun ω => ∑ i, X i ω) Po(∑ i, r i) P := by
  simpa using hX.hasLaw_sum_poissonMeasure hLaw Finset.univ

end ProbabilityTheory
