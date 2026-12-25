/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Basic.Real.ConjExponents

/-!
# Symmetric Hölder exponents

The Hölder triples `(2p, 2p, p)`, in particular `(4, 4, 2)`: a product of two `L⁴` functions is in
`L²`.

## Main results

* `ENNReal.holderTriple_two_mul` : `(2p, 2p, p)` is a Hölder triple.
* `ENNReal.instHolderTripleFourFourTwo` : the instance for `(4, 4, 2)`.
-/

@[expose] public section

open scoped ENNReal

/-- Symmetric Hölder exponents `(2 * p, 2 * p, p)` for any `p : ℝ≥0∞`. -/
theorem ENNReal.holderTriple_two_mul (p : ℝ≥0∞) :
    ENNReal.HolderTriple (2 * p) (2 * p) p := ⟨by
  rw [ENNReal.mul_inv (by simp) (by simp), ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]⟩

/-- Hölder exponents `1/4 + 1/4 = 1/2`: bounds the `L²` norm of a product of two `L⁴`
functions. -/
instance ENNReal.instHolderTripleFourFourTwo : ENNReal.HolderTriple 4 4 2 := by
  simpa only [show (2 : ℝ≥0∞) * 2 = 4 by norm_num] using ENNReal.holderTriple_two_mul 2

end
