/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogCoshSqrt

/-!
# Upper bounds for the Hopfield log weight

Talagrand, Section 4.3. For rows `η i` in a real inner product space, a field `h ≥ 0`, a root
`m = tanh (β m + h)` and `ψ z = ∑ i, log cosh (β ⟪η i, z⟫ + h) - (β N / 2) ‖z‖ ^ 2`,
`N = card ι`:

* `SpinGlasses.sum_log_cosh_sub_le_of_root`: **Lemma 4.3.7**, (4.80).
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace SpinGlasses

/-- **Lemma 4.3.7 (4.80).** Let `β ≥ 1`, `h ≥ 0` and `m > 0` with `m = tanh (β m + h)`. For any
finite family of rows `η i` in a real inner product space and any `z`,
`∑ i, log cosh (β ⟪η i, z⟫ + h) - β N ‖z‖² / 2 ≤ N b + β/2 (∑ i, ⟪η i, z⟫² - N ‖z‖²)
  - β/512 ∑ i, min 1 ((⟪η i, z⟫² - m²)²)`, with `b = log cosh (β m + h) - β m² / 2`. -/
theorem sum_log_cosh_sub_le_of_root {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (η : ι → E) {β h m : ℝ} (hβ : 1 ≤ β) (hh : 0 ≤ h) (hm : 0 < m)
    (hroot : Real.tanh (β * m + h) = m) (z : E) :
    ∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h)) - β * Fintype.card ι / 2 * ‖z‖ ^ 2 ≤
      Fintype.card ι * (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2) +
        β / 2 * (∑ i, ⟪η i, z⟫ ^ 2 - Fintype.card ι * ‖z‖ ^ 2) -
          β / 512 * ∑ i, min 1 ((⟪η i, z⟫ ^ 2 - m ^ 2) ^ 2) := by
  have hrow : ∀ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h)) ≤
      Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2 + β * ⟪η i, z⟫ ^ 2 / 2 -
        β / 512 * min 1 ((⟪η i, z⟫ ^ 2 - m ^ 2) ^ 2) := fun i =>
    (Real.log_cosh_mul_add_le_log_cosh_mul_sqrt_sq_add (by linarith) hh _).trans
      (Real.log_cosh_mul_sqrt_add_le_of_root hβ hh hm hroot (sq_nonneg _))
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hrow i
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div] at hsum
  nlinarith [hsum]

end SpinGlasses
