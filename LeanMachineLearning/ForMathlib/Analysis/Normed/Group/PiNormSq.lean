/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The sup norm on a finite product is at most the `ℓ²` norm

On `ι → E` with `ι` finite, the sup norm satisfies `‖f‖² ≤ ∑ᵢ ‖f i‖²`. Its `ℓ¹` companion,
`∑ᵢ ‖f i‖ ≤ card ι • ‖f‖`, is Mathlib's `Pi.sum_norm_apply_le_norm`.

## Main declarations

* `Pi.norm_sq_le_sum_norm_sq`: `‖f‖ ^ 2 ≤ ∑ i, ‖f i‖ ^ 2`.
-/

@[expose] public section

namespace Pi

/-- The square of the sup norm on a finite product is at most the sum of the squared norms of the
coordinates. -/
theorem norm_sq_le_sum_norm_sq {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (f : ι → E) : ‖f‖ ^ 2 ≤ ∑ i, ‖f i‖ ^ 2 := by
  have h0 : 0 ≤ ∑ i, ‖f i‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have h : ‖f‖ ≤ √(∑ i, ‖f i‖ ^ 2) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
      (le_abs_self _).trans (Real.abs_le_sqrt (Finset.single_le_sum
        (f := fun i => ‖f i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)))
  calc ‖f‖ ^ 2 ≤ √(∑ i, ‖f i‖ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := Real.sq_sqrt h0

end Pi
