/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Pi

/-!
# The exponential Chebyshev inequality for independent coordinates

Let `w` be a random element of a finite product of probability spaces, and let the exponential
moments of the functions `f i` be at most `q`. Then `∑ i ∈ I, f i (w i) ≥ t` with probability at
most `exp (-t) q ^ |I|`. A negative multiple of a function gives the bound for the lower tail.

## Main results

* `ProbabilityTheory.measureReal_le_sum_le_exp_neg_mul_pow`: the bound.

## References

* S. Boucheron, G. Lugosi, P. Massart, *Concentration Inequalities*, Section 2.2.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

/-- **The exponential Chebyshev inequality for a sum over independent coordinates.** -/
theorem measureReal_le_sum_le_exp_neg_mul_pow {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {f : ∀ i, X i → ℝ} {I : Finset ι} {q : ℝ}
    (hf : ∀ i ∈ I, Integrable (fun x => Real.exp (f i x)) (μ i))
    (hq : ∀ i ∈ I, ∫ x, Real.exp (f i x) ∂μ i ≤ q) (t : ℝ) :
    (Measure.pi μ).real {w | t ≤ ∑ i ∈ I, f i (w i)} ≤ Real.exp (-t) * q ^ I.card := by
  classical
  set F : ∀ i, X i → ℝ := fun i x => if i ∈ I then Real.exp (f i x) else 1 with hF
  have hF0 (i : ι) (x : X i) : 0 ≤ F i x := by
    simp only [hF]; split_ifs <;> positivity
  have hFi (i : ι) : Integrable (F i) (μ i) := by
    by_cases hi : i ∈ I
    · simpa only [hF, hi, ite_true] using hf i hi
    · simp only [hF, hi, ite_false, integrable_const]
  have hprod (w : ∀ i, X i) : ∏ i, F i (w i) = Real.exp (∑ i ∈ I, f i (w i)) := by
    simp only [hF, Finset.prod_ite_mem, Finset.univ_inter, Real.exp_sum]
  have h1 : ∫ w, ∏ i, F i (w i) ∂Measure.pi μ ≤ q ^ I.card := by
    rw [integral_fintype_prod_eq_prod, ← Finset.prod_const, ← Finset.prod_subset I.subset_univ
      fun i _ hi => by simp [hF, hi]]
    exact Finset.prod_le_prod₀ (fun i _ => integral_nonneg (hF0 i)) fun i hi => by
      simpa only [hF, hi, ite_true] using hq i hi
  have h2 := (mul_meas_ge_le_integral_of_nonneg (.of_forall fun w => Finset.prod_nonneg fun i _ =>
    hF0 i (w i)) (Integrable.fintype_prod_dep hFi) (Real.exp t)).trans h1
  rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀' (Real.exp_pos t)]
  simpa only [hprod, Real.exp_le_exp] using h2

end ProbabilityTheory
