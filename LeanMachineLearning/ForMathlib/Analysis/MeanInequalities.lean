/-
Copyright (c) 2025 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.MeanInequalities

/-!
# The inequality of the arithmetic and the geometric mean for lists

* `List.prod_le_sum_div_length_pow` : a product of `n` nonnegative reals is at most the `n`-th power
  of their mean.
-/

public section

/-- The inequality of the arithmetic and the geometric mean without roots, for a list of nonnegative
real numbers. -/
theorem List.prod_le_sum_div_length_pow {l : List ℝ} (hl : ∀ x ∈ l, 0 ≤ x) :
    l.prod ≤ (l.sum / l.length) ^ l.length := by
  rcases eq_or_ne l [] with rfl | hne
  · simp
  have hl0 : l.length ≠ 0 := by simpa using hne
  have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ : Fin l.length => (1 : ℝ)) l.get
    (by simp) (by simpa using List.length_pos_iff.2 hne) fun i _ => hl _ (l.get_mem i)
  simp only [Real.rpow_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  rw [← List.prod_ofFn, ← List.sum_ofFn, List.ofFn_get] at h
  have h0 := List.prod_nonneg hl
  calc l.prod = (l.prod ^ (l.length : ℝ)⁻¹) ^ l.length :=
        (Real.rpow_inv_natCast_pow h0 hl0).symm
    _ ≤ _ := by gcongr
