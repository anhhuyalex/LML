/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.SumCountable
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# The expected weight of the extra clauses of a coupled Poisson number

Let `r ~ Po(γ)` and `r'' ~ Po(δ)` be independent and let the clause parameters `t j` be i.i.d. of
law `ν`, independent of `(r, r'')` and of any further randomness `ρ`. For a weight `a` of the
clause parameters the weight `∑_{k < r''} a (t (r + k))` of the clauses `r, …, r + r'' - 1` added
when passing from `r` to `r + r''` clauses has expectation `δ ∫ a dν`
(`MeasureTheory.lintegral_sum_range_poissonClauses`). This is the Wald identity behind Talagrand's
comparison of the operators `T_γ` and `T_{γ + δ}` (Section 6.3, (6.61) and Exercise 6.3.6).

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 6.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace MeasureTheory

variable {T W : Type*} [MeasurableSpace T] [MeasurableSpace W]

/-- **Expected weight of the extra clauses.** -/
theorem lintegral_sum_range_poissonClauses {a : T → ℝ≥0∞} (ha : Measurable a)
    (ν : Measure T) [IsProbabilityMeasure ν] (ρ : Measure W) [IsProbabilityMeasure ρ]
    (γ δ : ℝ≥0) :
    ∫⁻ ω, ∑ k ∈ Finset.range ω.1.2, a (ω.2.1 (ω.1.1 + k))
      ∂(((poissonMeasure γ).prod (poissonMeasure δ)).prod
        ((Measure.infinitePi fun _ : ℕ => ν).prod ρ)) = δ * ∫⁻ t, a t ∂ν := by
  set R := (Measure.infinitePi fun _ : ℕ => ν).prod ρ with hR
  set G : (ℕ × ℕ) × ((ℕ → T) × W) → ℝ≥0∞ := fun ω =>
    ∑ k ∈ Finset.range ω.1.2, a (ω.2.1 (ω.1.1 + k)) with hG
  have hGm : Measurable G := measurable_from_prod_countable_right fun n => by
    change Measurable fun y : (ℕ → T) × W => ∑ k ∈ Finset.range n.2, a (y.1 (n.1 + k))
    exact Finset.measurable_sum _ fun k _ =>
      ha.comp ((measurable_pi_apply (n.1 + k)).comp measurable_fst)
  have hterm : ∀ (n k : ℕ), ∫⁻ u, a (u.1 (n + k)) ∂R = ∫⁻ t, a t ∂ν := fun n k => by
    rw [hR, ← (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) (n + k)).lintegral_comp ha]
    exact (measurePreserving_fst (μ := Measure.infinitePi fun _ : ℕ => ν) (ν := ρ)).lintegral_comp
      (f := fun t : ℕ → T => a (t (n + k))) (ha.comp (measurable_pi_apply _))
  have hinner : ∀ n : ℕ × ℕ, ∫⁻ u, G (n, u) ∂R = n.2 * ∫⁻ t, a t ∂ν := fun n => by
    simp only [hG]
    rw [lintegral_finsetSum (f := fun (k : ℕ) (u : (ℕ → T) × W) => a (u.1 (n.1 + k)))
      (Finset.range n.2) fun k _ => ha.comp ((measurable_pi_apply (n.1 + k)).comp
        measurable_fst)]
    simp only [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [lintegral_prod _ hGm.aemeasurable]
  simp only [hinner]
  rw [lintegral_mul_const _ (by fun_prop)]
  congr 1
  rw [← TauCeti.Probability.lintegral_natCast_poissonMeasure δ]
  exact (measurePreserving_snd (μ := poissonMeasure γ) (ν := poissonMeasure δ)).lintegral_comp
    (f := fun n : ℕ => (n : ℝ≥0∞)) (by fun_prop)

end MeasureTheory
