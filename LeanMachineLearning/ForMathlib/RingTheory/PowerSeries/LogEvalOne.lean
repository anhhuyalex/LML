/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.MvPowerSeries.Order

/-!
# Removing a grading from a logarithm

Let `P` be a polynomial in `t` over a multivariate power series ring, whose coefficients have no
constant term. The logarithm of `P 1` can be computed coefficientwise from the logarithm of
`1 + P t` as a power series in `t`: the coefficient of a monomial is a finite sum over the powers
of `t`. This is used to pass from a cluster expansion graded by the size of the clusters to the
logarithm of a partition function. It is in no particular source.

## Main results

* `MvPowerSeries.coeff_log_subst_eval_one`
-/

public section

open Finset PowerSeries

namespace MvPowerSeries

variable {σ R : Type*} [CommRing R]

/-- The coefficients of the `k`-th power of a polynomial whose coefficients have no constant term
have order at least `k`. -/
lemma le_order_coeff_pow {P : Polynomial (MvPowerSeries σ R)}
    (hP : ∀ m, constantCoeff (P.coeff m) = 0) (k m : ℕ) :
    (k : ℕ∞) ≤ ((P ^ k).coeff m).order := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    refine le_order fun d hd ↦ ?_
    rw [pow_succ, Polynomial.coeff_mul, map_sum]
    refine sum_eq_zero fun x _ ↦ coeff_of_lt_order (lt_of_lt_of_le hd ?_)
    push_cast
    refine le_trans (add_le_add (ih x.1) ?_) le_order_mul
    exact Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 (order_ne_zero_iff_constCoeff_eq_zero.2 (hP _)))

/-- **The grading of a logarithm can be summed coefficientwise.** For a polynomial `P` over a power
series ring, with `P 0 = 0` and no constant terms in its coefficients, the coefficient of `x ^ e`
in `log (1 + P 1)` is the sum over `m ≤ M` of the coefficients of `x ^ e t ^ m` in `log (1 + P t)`,
for every `M` at least `natDegree P * |e|`. -/
theorem coeff_log_subst_eval_one [Algebra ℚ R] {P : Polynomial (MvPowerSeries σ R)}
    (h0 : P.coeff 0 = 0) (hP : ∀ m, constantCoeff (P.coeff m) = 0) (e : σ →₀ ℕ) {M : ℕ}
    (hM : e.degree * P.natDegree ≤ M) :
    coeff e ((PowerSeries.log R).subst (P.eval 1)) =
      ∑ m ∈ range (M + 1), coeff e (PowerSeries.coeff m
        ((PowerSeries.log (MvPowerSeries σ R)).subst (P : (MvPowerSeries σ R)⟦X⟧))) := by
  have ha0 : constantCoeff (P.eval 1) = 0 := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def, map_sum]
    exact sum_eq_zero fun m _ ↦ by simp [hP m]
  have hQ : PowerSeries.HasSubst (P : (MvPowerSeries σ R)⟦X⟧) :=
    .of_constantCoeff_zero'
      (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, h0])
  have hlog (k : ℕ) : PowerSeries.coeff k (PowerSeries.log (MvPowerSeries σ R)) =
      C (PowerSeries.coeff k (PowerSeries.log R)) := by
    rw [← PowerSeries.map_log (C : R →+* MvPowerSeries σ R), PowerSeries.coeff_map]
  have hzero (k m : ℕ) (hk : e.degree < k) : coeff e ((P ^ k).coeff m) = 0 :=
    coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.2 hk) (le_order_coeff_pow hP k m))
  have hleft : coeff e ((PowerSeries.log R).subst (P.eval 1)) =
      ∑ k ∈ range (e.degree + 1), PowerSeries.coeff k (PowerSeries.log R) *
        coeff e (P.eval 1 ^ k) := by
    rw [PowerSeries.coeff_subst (.of_constantCoeff_zero ha0)]
    refine finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_
    refine mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (not_lt.1 fun h ↦ hk ?_)))
    beta_reduce
    rw [coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.2 h) ?_), smul_zero]
    simpa using le_order_pow_of_constantCoeff_eq_zero k ha0
  have hright (m : ℕ) : coeff e (PowerSeries.coeff m
      ((PowerSeries.log (MvPowerSeries σ R)).subst (P : (MvPowerSeries σ R)⟦X⟧))) =
      ∑ k ∈ range (e.degree + 1), PowerSeries.coeff k (PowerSeries.log R) *
        coeff e ((P ^ k).coeff m) := by
    have hterm (k : ℕ) : coeff e (PowerSeries.coeff k (PowerSeries.log (MvPowerSeries σ R)) •
        PowerSeries.coeff m ((P : (MvPowerSeries σ R)⟦X⟧) ^ k)) =
        PowerSeries.coeff k (PowerSeries.log R) * coeff e ((P ^ k).coeff m) := by
      rw [hlog, smul_eq_mul, coeff_C_mul, ← Polynomial.coe_pow, Polynomial.coeff_coe]
    rw [PowerSeries.coeff_subst' hQ, map_finsum _ (PowerSeries.coeff_subst_finite' hQ _ _),
      finsum_congr hterm]
    refine finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_
    refine mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (not_lt.1 fun h ↦ hk ?_)))
    beta_reduce
    rw [hzero k m h, mul_zero]
  rw [hleft, sum_congr rfl fun m _ ↦ hright m, sum_comm]
  refine sum_congr rfl fun k hk ↦ ?_
  have hdeg : (P ^ k).natDegree < M + 1 := Nat.lt_succ_of_le <| Polynomial.natDegree_pow_le.trans <|
    (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (mem_range.1 hk))).trans hM
  rw [← mul_sum, ← map_sum, ← Polynomial.eval_pow, Polynomial.eval_eq_sum_range' hdeg]
  simp

end MvPowerSeries
