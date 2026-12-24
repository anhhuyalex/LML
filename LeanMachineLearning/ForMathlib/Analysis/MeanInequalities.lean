/-
Copyright (c) 2025 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.MeanInequalities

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
  have h := Real.prod_le_sum_div_card_pow Finset.univ l.get fun i _ => hl _ (l.get_mem i)
  rwa [← List.prod_ofFn, ← List.sum_ofFn, List.ofFn_get, Finset.card_univ, Fintype.card_fin] at h
