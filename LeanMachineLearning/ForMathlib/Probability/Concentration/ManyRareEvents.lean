/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Concentration.ProductChernoff
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Many independent rare events rarely happen together

Let `n` independent events have probability at most `exp (-2 / ρ)` each. Then the number of the
events that happen is larger than `ρ n` with probability at most `exp (-n)`. The proof is the
exponential Chebyshev inequality at the parameter `2 / ρ`.

## Main results

* `ProbabilityTheory.measureReal_mul_card_lt_card_filter_le`: the bound.

## References

* S. Boucheron, G. Lugosi, P. Massart, *Concentration Inequalities*, Section 2.2.
-/

public section

open MeasureTheory Set

namespace ProbabilityTheory

/-- **Many rare events rarely happen together.** If each of `n` independent events has probability
at most `exp (-2 / ρ)`, then more than `ρ n` of them happen with probability at most `exp (-n)`. -/
theorem measureReal_mul_card_lt_card_filter_le {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)] {A : ∀ i, Set (X i)}
    [∀ i, DecidablePred (· ∈ A i)] (hA : ∀ i, MeasurableSet (A i)) {ρ : ℝ} (hρ : 0 < ρ)
    (hp : ∀ i, (μ i).real (A i) ≤ Real.exp (-(2 / ρ))) :
    (Measure.pi μ).real {w | ρ * Fintype.card ι < (Finset.univ.filter fun i => w i ∈ A i).card} ≤
      Real.exp (-Fintype.card ι) := by
  set c : ℝ := 2 / ρ with hc
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hf (i : ι) : Integrable (fun x => Real.exp ((A i).indicator (fun _ => c) x)) (μ i) :=
    .of_bound ((measurable_const.indicator (hA i)).exp.aestronglyMeasurable) (Real.exp c)
      (.of_forall fun x => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.2 (indicator_le_self' (fun _ _ => by positivity) x))
  have h1 (i : ι) : ∫ x, Real.exp ((A i).indicator (fun _ => c) x) ∂μ i ≤ Real.exp 1 := by
    have e (x : X i) : Real.exp ((A i).indicator (fun _ => c) x) ≤
        1 + (A i).indicator (fun _ => Real.exp c) x := by
      by_cases hx : x ∈ A i <;> simp [hx]
    refine (integral_mono (hf i) ((integrable_const 1).add ((integrable_const _).indicator (hA i)))
      e).trans ?_
    rw [integral_add' (integrable_const _) ((integrable_const _).indicator (hA i)),
      integral_indicator_const _ (hA i), integral_const, probReal_univ, one_smul, smul_eq_mul]
    have h2 := mul_le_mul_of_nonneg_right (hp i) (Real.exp_pos c).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have e (w : ∀ i, X i) : ∑ i, (A i).indicator (fun _ => c) (w i) =
      (Finset.univ.filter fun i => w i ∈ A i).card * c := by
    simp only [indicator_apply, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero]
  refine (measureReal_mono fun w hw => ?_).trans ((measureReal_le_sum_le_exp_neg_mul_pow
    (I := Finset.univ) (fun i _ => hf i) (fun i _ => h1 i) (2 * n)).trans_eq ?_)
  · rw [mem_ofPred_eq, e]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_of_lt hw) (by positivity))
    rw [hc]
    field_simp
  · rw [Finset.card_univ, ← Real.exp_natCast_mul, ← Real.exp_add, hn]
    ring_nf

end ProbabilityTheory
