/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Root multiplicity under composition with a polynomial having a simple value

## Main results

* `Polynomial.rootMultiplicity_comp_of_rootMultiplicity_eq_one`: if `q - q a` has a simple root at
  `a`, then `p.comp q` has at `a` the multiplicity that `p` has at `q a`.
-/

public section

namespace Polynomial

variable {R : Type*} [CommRing R] [IsDomain R]

theorem rootMultiplicity_comp_of_rootMultiplicity_eq_one {p q : R[X]} {a : R}
    (hq : (q - C (q.eval a)).rootMultiplicity a = 1) :
    (p.comp q).rootMultiplicity a = p.rootMultiplicity (q.eval a) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  set b := q.eval a with hb
  obtain ⟨s, hs, hsa⟩ := (q - C b).exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    (fun h ↦ by rw [h, rootMultiplicity_zero] at hq; exact zero_ne_one hq) a
  rw [hq, pow_one] at hs
  obtain ⟨t, ht, htb⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp b
  set m := p.rootMultiplicity b
  have h1 : (s ^ m * t.comp q).eval a ≠ 0 := by
    rw [eval_mul, eval_pow, eval_comp, ← hb]
    exact mul_ne_zero (pow_ne_zero _ fun h ↦ hsa (dvd_iff_isRoot.2 h))
      fun h ↦ htb (dvd_iff_isRoot.2 h)
  have h2 : p.comp q = (X - C a) ^ m * (s ^ m * t.comp q) := by
    conv_lhs => rw [ht]
    rw [mul_comp, pow_comp, sub_comp, X_comp, C_comp, hs, mul_pow, mul_assoc]
  have h3 : (X - C a) ^ m * (s ^ m * t.comp q) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero a)) fun h ↦ h1 (by rw [h, eval_zero])
  rw [h2, rootMultiplicity_mul h3, rootMultiplicity_X_sub_C_pow,
    rootMultiplicity_eq_zero h1, add_zero]

end Polynomial
