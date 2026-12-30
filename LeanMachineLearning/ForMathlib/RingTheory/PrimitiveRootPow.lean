/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Differences of powers of a primitive root of unity

In a field, two powers of a primitive `n`th root of unity whose exponents differ modulo `n` have an
invertible difference.

## Main results

* `IsPrimitiveRoot.isUnit_pow_sub_pow`
-/

public section

/-- Powers of a primitive `n`th root of unity with exponents different modulo `n` have an
invertible difference. -/
theorem IsPrimitiveRoot.isUnit_pow_sub_pow {K : Type*} [Field K] {ζ : K} {n a b : ℕ}
    (hζ : IsPrimitiveRoot ζ n) (hn : n ≠ 0) (h : (a : ZMod n) ≠ b) : IsUnit (ζ ^ a - ζ ^ b) := by
  have hζ0 := hζ.ne_zero hn
  refine isUnit_iff_ne_zero.2 (sub_ne_zero.2 fun hpow ↦ h ?_)
  rw [ZMod.natCast_eq_natCast_iff, hζ.eq_orderOf, ← Units.val_mk0 hζ0, orderOf_units]
  exact pow_eq_pow_iff_modEq.1 (Units.ext (by simpa using hpow))
