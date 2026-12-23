/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Pi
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
  have h2 : ∫ w, ∏ i, Real.exp ((A i).indicator (fun _ => c) (w i)) ∂Measure.pi μ ≤
      Real.exp n := by
    rw [integral_fintype_prod_eq_prod fun i x => Real.exp ((A i).indicator (fun _ => c) x)]
    refine (Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun x => (Real.exp_pos _).le)
      fun i _ => h1 i).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, ← Real.exp_natCast_mul, mul_one]
  have h3 := (mul_meas_ge_le_integral_of_nonneg (.of_forall fun w => Finset.prod_nonneg fun i _ =>
    (Real.exp_pos _).le) (Integrable.fintype_prod_dep hf) (Real.exp (2 * n))).trans h2
  have h4 : Real.exp (-n) = Real.exp n / Real.exp (2 * n) := by rw [← Real.exp_sub]; ring_nf
  rw [h4, le_div_iff₀' (Real.exp_pos _)]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun w hw => ?_)
    (Real.exp_pos _).le) h3
  rw [mem_ofPred_eq] at hw ⊢
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.2 ?_
  have e : ∑ i, (A i).indicator (fun _ => c) (w i) =
      (Finset.univ.filter fun i => w i ∈ A i).card * c := by
    simp only [indicator_apply, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero]
  rw [e]
  have h5 := mul_le_mul_of_nonneg_right hw.le (by positivity : 0 ≤ c)
  refine le_trans (le_of_eq ?_) h5
  rw [hc]
  field_simp

end ProbabilityTheory
