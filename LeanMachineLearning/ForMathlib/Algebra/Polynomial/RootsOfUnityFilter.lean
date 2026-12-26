/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Extracting a coefficient of a polynomial by averaging over roots of unity

If `ζ` is a primitive `q`-th root of unity and `P` has degree less than `q`, then the average of
`ζ^(-jk) P (ζ^j y)` over `j < q` is the monomial of degree `k` of `P`, evaluated at `y`.

## Main results

* `Polynomial.sum_pow_mul_eval_pow_mul`: the roots-of-unity filter.

## References

* H. S. Wilf, *generatingfunctionology*, 3rd ed. (2006), Section 2.4.
-/

public section

open Finset

namespace Polynomial

variable {R : Type*} [CommRing R] [IsDomain R] {ζ : R} {q : ℕ}

/-- **The roots-of-unity filter.** The factor `ζ ^ (j * (q - k))` is `ζ ^ (-(j * k))`. -/
theorem sum_pow_mul_eval_pow_mul (hζ : IsPrimitiveRoot ζ q) {P : R[X]} (hP : P.natDegree < q)
    {k : ℕ} (hk : k < q) (y : R) :
    ∑ j ∈ range q, ζ ^ (j * (q - k)) * P.eval (ζ ^ j * y) = q * P.coeff k * y ^ k := by
  have hsum (m : ℕ) (hm : m < q) :
      ∑ j ∈ range q, (ζ ^ (q - k + m)) ^ j = if m = k then (q : R) else 0 := by
    split_ifs with h
    · subst h
      simp [Nat.sub_add_cancel hk.le, hζ.pow_eq_one]
    have hne : ζ ^ (q - k + m) ≠ 1 := fun h1 ↦ h <| by
      obtain ⟨c, hc⟩ := (hζ.pow_eq_one_iff_dvd _).1 h1
      have hc1 : c = 1 := by
        have h0 : 0 < c := Nat.pos_of_ne_zero fun h0 ↦ by
          rw [h0, mul_zero] at hc
          omega
        have h2 : c < 2 := Nat.lt_of_mul_lt_mul_left (a := q) (by omega)
        omega
      rw [hc1, mul_one] at hc
      omega
    have := geom_sum_mul (ζ ^ (q - k + m)) q
    rw [← pow_mul, mul_comm _ q, pow_mul, hζ.pow_eq_one, one_pow, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hne)
  have hterm (m : ℕ) (hm : m ∈ range q) :
      ∑ j ∈ range q, ζ ^ (j * (q - k)) * (P.coeff m * (ζ ^ j * y) ^ m) =
        if m = k then q * P.coeff k * y ^ k else 0 := by
    have h1 (j : ℕ) : ζ ^ (j * (q - k)) * (P.coeff m * (ζ ^ j * y) ^ m) =
        P.coeff m * y ^ m * (ζ ^ (q - k + m)) ^ j := by
      rw [mul_pow, ← pow_mul ζ j m, ← pow_mul ζ (q - k + m), add_mul, pow_add, mul_comm j (q - k),
        mul_comm m j]
      ring
    simp_rw [h1, ← mul_sum, hsum m (mem_range.1 hm)]
    split_ifs with h
    · rw [h]
      ring
    · exact mul_zero _
  simp_rw [eval_eq_sum_range' hP, mul_sum]
  rw [sum_comm, sum_congr rfl hterm, sum_ite_eq' (range q), ite_eq_left (mem_range.2 hk)]

end Polynomial
