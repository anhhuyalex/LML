/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Summability of natural-number families through their real casts

A family of natural numbers whose real casts are summable has only finitely many nonzero terms,
so it is summable in `ℕ` (with the discrete topology).
-/

@[expose] public section

/-- A natural-number family, over any index type, that is summable in `ℝ` is summable in `ℕ`:
all but finitely many of its terms vanish. -/
theorem Summable.of_natCast {ι : Type*} {f : ι → ℕ} (hf : Summable fun i => (f i : ℝ)) :
    Summable f := by
  apply summable_of_hasFiniteSupport
  have h := hf.tendsto_cofinite_zero.eventually (Metric.ball_mem_nhds (0 : ℝ) one_pos)
  refine (Filter.eventually_cofinite.1 h).subset fun i hi => ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, not_lt]
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast Nat.one_le_iff_ne_zero.2 hi
