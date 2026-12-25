/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Analysis.Normed.Group.Constructions

/-!
# Powers of the sup norm on a finite product

## Main results

* `Pi.norm_pow_le_sum_norm_pow`
-/

public section

/-- A positive power of the sup norm of a finite family is at most the sum of the powers of the
norms of its entries. -/
lemma Pi.norm_pow_le_sum_norm_pow {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, SeminormedAddGroup (E i)] (f : ∀ i, E i) {p : ℕ} (hp : p ≠ 0) :
    ‖f‖ ^ p ≤ ∑ i, ‖f i‖ ^ p := by
  have key : ‖f‖₊ ^ p ≤ ∑ i, ‖f i‖₊ ^ p := by
    rcases (Finset.univ : Finset ι).eq_empty_or_nonempty with h | h
    · simp [Pi.nnNorm_def, h, zero_pow hp]
    · obtain ⟨i, hi, hs⟩ := Finset.exists_mem_eq_sup _ h fun i => ‖f i‖₊
      rw [Pi.nnNorm_def, hs]
      exact Finset.single_le_sum (f := fun i => ‖f i‖₊ ^ p) (fun _ _ => zero_le) hi
  simpa only [NNReal.coe_pow, NNReal.coe_sum, coe_nnNorm] using NNReal.coe_le_coe.2 key
