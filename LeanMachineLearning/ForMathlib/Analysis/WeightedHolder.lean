/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.MeanInequalities

/-!
# Hölder's inequality with geometric interpolation, for finite weighted sums

For nonnegative weights `w`, nonnegative functions `f, g` and `l ∈ [0, 1]`,
`∑ w f^l g^(1-l) ≤ (∑ w f)^l (∑ w g)^(1-l)`.
This is Hölder's inequality with the conjugate exponents `1 / l` and `1 / (1 - l)`, written so that
it needs no case analysis on the endpoints. It is the finite counterpart of
`ProbabilityTheory.mgf_add_le_rpow_mul_rpow`, and follows from Mathlib's Hölder inequality
`Real.inner_le_Lp_mul_Lq_of_nonneg` for the functions `(w f)^l` and `(w g)^(1-l)`.

* `Finset.sum_mul_rpow_mul_rpow_le`: the inequality over a finset.
* `Finset.sum_mul_exp_add_le`: the form with exponentials, `∑ w e^(l f + (1-l) g)`.
-/

@[expose] public section

namespace Finset

variable {α : Type*}

/-- **Hölder's inequality with geometric interpolation** for weighted sums over a finset. -/
theorem sum_mul_rpow_mul_rpow_le (s : Finset α) (w f g : α → ℝ) (hw : ∀ a ∈ s, 0 ≤ w a)
    (hf : ∀ a ∈ s, 0 ≤ f a) (hg : ∀ a ∈ s, 0 ≤ g a) {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    ∑ a ∈ s, w a * (f a ^ l * g a ^ (1 - l)) ≤
      (∑ a ∈ s, w a * f a) ^ l * (∑ a ∈ s, w a * g a) ^ (1 - l) := by
  rcases h0.eq_or_lt with rfl | hl0
  · simp
  rcases h1.eq_or_lt with rfl | hl1
  · simp
  have hl1' : 0 < 1 - l := sub_pos.2 hl1
  have hw' : ∀ a ∈ s, w a = w a ^ l * w a ^ (1 - l) := fun a ha => by
    rw [← Real.rpow_add' (hw a ha) (by simp), add_sub_cancel, Real.rpow_one]
  have key := Real.inner_le_Lp_mul_Lq_of_nonneg s (Real.HolderConjugate.inv_one_sub_inv hl0 hl1)
    (f := fun a => (w a * f a) ^ l) (g := fun a => (w a * g a) ^ (1 - l))
    (fun a ha => Real.rpow_nonneg (mul_nonneg (hw a ha) (hf a ha)) _)
    (fun a ha => Real.rpow_nonneg (mul_nonneg (hw a ha) (hg a ha)) _)
  simp only [one_div, inv_inv] at key
  rw [sum_congr rfl fun a ha => Real.rpow_rpow_inv (mul_nonneg (hw a ha) (hf a ha)) hl0.ne',
    sum_congr rfl fun a ha => Real.rpow_rpow_inv (mul_nonneg (hw a ha) (hg a ha)) hl1'.ne'] at key
  refine (sum_congr rfl fun a ha => ?_).trans_le key
  rw [Real.mul_rpow (hw a ha) (hf a ha), Real.mul_rpow (hw a ha) (hg a ha),
    mul_mul_mul_comm, ← hw' a ha]

/-- **Hölder's inequality for exponentials**: with nonnegative weights `w`,
`∑ w e^(l f + (1-l) g) ≤ (∑ w e^f)^l (∑ w e^g)^(1-l)` for `l ∈ [0, 1]`. -/
theorem sum_mul_exp_add_le (s : Finset α) (w f g : α → ℝ) (hw : ∀ a ∈ s, 0 ≤ w a)
    {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    ∑ a ∈ s, w a * Real.exp (l * f a + (1 - l) * g a) ≤
      (∑ a ∈ s, w a * Real.exp (f a)) ^ l * (∑ a ∈ s, w a * Real.exp (g a)) ^ (1 - l) := by
  have := sum_mul_rpow_mul_rpow_le s w (fun a => Real.exp (f a)) (fun a => Real.exp (g a)) hw
    (fun a _ => (Real.exp_pos _).le) (fun a _ => (Real.exp_pos _).le) h0 h1
  refine le_of_eq_of_le (Finset.sum_congr rfl fun a _ => ?_) this
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, mul_comm (f a), mul_comm (g a)]

end Finset
