/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Basic.Real.ConjExponents
public import TauCeti.Data.ENNReal.Holder

/-!
# Symmetric Hölder exponents

The Hölder triples `(2p, 2p, p)`. The instance for `(4, 4, 2)` is Tau Ceti's
`ENNReal.HolderTriple.instFourFourTwo`, which this file re-exports.

## Main results

* `ENNReal.holderTriple_two_mul` : `(2p, 2p, p)` is a Hölder triple.
-/

@[expose] public section

open scoped ENNReal

/-- Symmetric Hölder exponents `(2 * p, 2 * p, p)` for any `p : ℝ≥0∞`. -/
theorem ENNReal.holderTriple_two_mul (p : ℝ≥0∞) :
    ENNReal.HolderTriple (2 * p) (2 * p) p := ⟨by
  rw [ENNReal.mul_inv (by simp) (by simp), ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]⟩

end
