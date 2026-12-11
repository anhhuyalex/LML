/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Integrals of a weight under a relative perturbation

If two integrable weights satisfy `|A x - A' x| ≤ q * A x` for all `x` (the second weight is a
relative perturbation of the first), then their integrals, and the integrals of their products
with any observable `s` with `|s| ≤ 1`, differ by at most `q ∫ A`:

* `abs_integral_mul_sub_integral_mul_le_of_abs_sub_le`: `|∫ s A - ∫ s A'| ≤ q ∫ A`;
* `abs_integral_sub_integral_le_of_abs_sub_le`: `|∫ A - ∫ A'| ≤ q ∫ A`.

For the Gibbs integrals of Talagrand's Proposition 6.2.7, `A = exp (∑_j W_j)` and a change of one
spin changes the weight by the factor `exp (±2 S_j)`.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {η : Measure X}

/-- **A relative perturbation of the weight moves the weighted integral by at most `q ∫ A`.** -/
theorem abs_integral_mul_sub_integral_mul_le_of_abs_sub_le {s A A' : X → ℝ}
    (hs : AEStronglyMeasurable s η) (hs1 : ∀ x, |s x| ≤ 1) (hA : Integrable A η)
    (hA' : Integrable A' η) {q : ℝ}
    (hq : ∀ x, |A x - A' x| ≤ q * A x) :
    |∫ x, s x * A x ∂η - ∫ x, s x * A' x ∂η| ≤ q * ∫ x, A x ∂η := by
  have h1 : Integrable (fun x => s x * A x) η :=
    hA.bdd_mul hs (ae_of_all _ fun x => by simpa using hs1 x)
  have h2 : Integrable (fun x => s x * A' x) η :=
    hA'.bdd_mul hs (ae_of_all _ fun x => by simpa using hs1 x)
  rw [← integral_sub h1 h2, ← integral_const_mul]
  refine (Real.norm_eq_abs _ ▸ norm_integral_le_of_norm_le (hA.const_mul q)
    (ae_of_all _ fun x => ?_))
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
  exact (mul_le_mul_of_nonneg_right (hs1 x) (abs_nonneg _)).trans
    (by rw [one_mul]; exact hq x)

/-- **A relative perturbation of the weight moves its integral by at most `q ∫ A`.** -/
theorem abs_integral_sub_integral_le_of_abs_sub_le {A A' : X → ℝ} (hA : Integrable A η)
    (hA' : Integrable A' η) {q : ℝ} (hq : ∀ x, |A x - A' x| ≤ q * A x) :
    |∫ x, A x ∂η - ∫ x, A' x ∂η| ≤ q * ∫ x, A x ∂η := by
  rw [← integral_sub hA hA', ← integral_const_mul]
  exact Real.norm_eq_abs _ ▸ norm_integral_le_of_norm_le (hA.const_mul q)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hq x)

end MeasureTheory
