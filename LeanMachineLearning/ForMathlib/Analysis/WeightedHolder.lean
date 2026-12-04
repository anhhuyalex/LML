/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.MeanInequalities

/-!
# Hölder's inequality with geometric interpolation, for finite weighted sums

For nonnegative weights `w`, nonnegative functions `f, g` with positive weighted sums and
`l ∈ [0, 1]`,
`∑ w f^l g^(1-l) ≤ (∑ w f)^l (∑ w g)^(1-l)`.
This is Hölder's inequality with the conjugate exponents `1 / l` and `1 / (1 - l)`, written so that
it needs no case analysis on the endpoints. It is the finite counterpart of
`ProbabilityTheory.mgf_add_le_rpow_mul_rpow`, and is proved from the weighted AM-GM inequality
`Real.geom_mean_le_arith_mean2_weighted`.

* `Finset.sum_mul_rpow_mul_rpow_le`: the inequality over a finset.
* `Finset.sum_mul_exp_add_le`: the form with exponentials, `∑ w e^(l f + (1-l) g)`.
-/

@[expose] public section

namespace Finset

variable {α : Type*}

/-- **Hölder's inequality with geometric interpolation** for weighted sums over a finset. -/
theorem sum_mul_rpow_mul_rpow_le (s : Finset α) (w f g : α → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a) (hI₁ : 0 < ∑ a ∈ s, w a * f a)
    (hI₂ : 0 < ∑ a ∈ s, w a * g a) {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    ∑ a ∈ s, w a * (f a ^ l * g a ^ (1 - l)) ≤
      (∑ a ∈ s, w a * f a) ^ l * (∑ a ∈ s, w a * g a) ^ (1 - l) := by
  set I₁ := ∑ a ∈ s, w a * f a with hI₁def
  set I₂ := ∑ a ∈ s, w a * g a with hI₂def
  have key : ∀ a ∈ s, w a * (f a ^ l * g a ^ (1 - l)) ≤
      I₁ ^ l * I₂ ^ (1 - l) * (l * (w a * f a / I₁) + (1 - l) * (w a * g a / I₂)) := by
    intro a _
    have hamgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := l) (w₂ := 1 - l)
      (p₁ := f a / I₁) (p₂ := g a / I₂) h0 (by linarith) (div_nonneg (hf a) hI₁.le)
      (div_nonneg (hg a) hI₂.le) (by ring)
    have e2 : f a ^ l * g a ^ (1 - l) =
        I₁ ^ l * I₂ ^ (1 - l) * ((f a / I₁) ^ l * (g a / I₂) ^ (1 - l)) := by
      rw [Real.div_rpow (hf a) hI₁.le, Real.div_rpow (hg a) hI₂.le]
      have h1' : I₁ ^ l ≠ 0 := (Real.rpow_pos_of_pos hI₁ _).ne'
      have h2' : I₂ ^ (1 - l) ≠ 0 := (Real.rpow_pos_of_pos hI₂ _).ne'
      field_simp
    rw [e2]
    have hwa := hw a
    calc w a * (I₁ ^ l * I₂ ^ (1 - l) * ((f a / I₁) ^ l * (g a / I₂) ^ (1 - l)))
        = I₁ ^ l * I₂ ^ (1 - l) * (w a * ((f a / I₁) ^ l * (g a / I₂) ^ (1 - l))) := by ring
      _ ≤ I₁ ^ l * I₂ ^ (1 - l) * (w a * (l * (f a / I₁) + (1 - l) * (g a / I₂))) := by
          have : 0 ≤ I₁ ^ l * I₂ ^ (1 - l) := by positivity
          gcongr
      _ = _ := by ring
  calc ∑ a ∈ s, w a * (f a ^ l * g a ^ (1 - l))
      ≤ ∑ a ∈ s, I₁ ^ l * I₂ ^ (1 - l) * (l * (w a * f a / I₁) + (1 - l) * (w a * g a / I₂)) :=
        Finset.sum_le_sum key
    _ = I₁ ^ l * I₂ ^ (1 - l) * (l * ((∑ a ∈ s, w a * f a) / I₁) +
        (1 - l) * ((∑ a ∈ s, w a * g a) / I₂)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_div, Finset.sum_div]
    _ = I₁ ^ l * I₂ ^ (1 - l) := by
        rw [← hI₁def, ← hI₂def, div_self hI₁.ne', div_self hI₂.ne']; ring

/-- **Hölder's inequality for exponentials**: with nonnegative weights `w`,
`∑ w e^(l f + (1-l) g) ≤ (∑ w e^f)^l (∑ w e^g)^(1-l)` for `l ∈ [0, 1]`. -/
theorem sum_mul_exp_add_le (s : Finset α) (w f g : α → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hI₁ : 0 < ∑ a ∈ s, w a * Real.exp (f a)) (hI₂ : 0 < ∑ a ∈ s, w a * Real.exp (g a))
    {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    ∑ a ∈ s, w a * Real.exp (l * f a + (1 - l) * g a) ≤
      (∑ a ∈ s, w a * Real.exp (f a)) ^ l * (∑ a ∈ s, w a * Real.exp (g a)) ^ (1 - l) := by
  have := sum_mul_rpow_mul_rpow_le s w (fun a => Real.exp (f a)) (fun a => Real.exp (g a)) hw
    (fun a => (Real.exp_pos _).le) (fun a => (Real.exp_pos _).le) hI₁ hI₂ h0 h1
  refine le_of_eq_of_le (Finset.sum_congr rfl fun a _ => ?_) this
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, mul_comm (f a), mul_comm (g a)]

end Finset
