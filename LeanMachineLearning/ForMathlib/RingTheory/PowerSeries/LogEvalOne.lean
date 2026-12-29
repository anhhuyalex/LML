/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.PowerSeries.Inverse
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
* `MvPowerSeries.coeff_log_subst_sum_sub_one`: the coefficients of the logarithm of a sum over
  the subsets of a finite type, from the logarithm of the sum graded by size.
* `PowerSeries.natCast_mul_coeff_logOf_of_mul_eq_X_mul_derivative`: if `G F = X F'` then `G n` is
  `n` times the `n`-th coefficient of `log F`.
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

namespace PowerSeries

variable {A : Type*} [CommRing A] {F G : A⟦X⟧}

/-- The `n`-th coefficient of the logarithmic derivative `t F' / F` is `n` times that of the
logarithm of `F`. -/
theorem natCast_mul_coeff_logOf_of_mul_eq_X_mul_derivative [Algebra ℚ A] (hF0 : constantCoeff F = 1)
    (h : G * F = X * d⁄dX F) (n : ℕ) : (n : A) * coeff n (logOf F) = coeff n G := by
  have hsub : HasSubst (F - 1) := .of_constantCoeff_zero' (by rw [map_sub, hF0, map_one, sub_self])
  have h1 : (d⁄dX (log A)).subst (F - 1) * F = 1 := by
    have h2 := congrArg (subst (F - 1)) (derivative_log_mul_one_add_X (A := A))
    rw [subst_mul hsub, subst_add hsub, subst_X hsub, ← coe_substAlgHom hsub, map_one,
      add_sub_cancel] at h2
    rwa [coe_substAlgHom hsub] at h2
  have h3 : d⁄dX (logOf F) * F = d⁄dX F := by
    rw [logOf_eq, derivative_subst hsub, mul_right_comm, h1, one_mul, map_sub,
      Derivation.map_one_eq_zero, sub_zero]
  have hF : IsUnit F := isUnit_iff_constantCoeff.2 (hF0 ▸ isUnit_one)
  have h4 : G = X * d⁄dX (logOf F) := hF.mul_left_injective (by
    simp only [h, mul_assoc, h3])
  rw [h4]
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, coeff_derivative, mul_comm, Nat.cast_succ]

end PowerSeries

namespace MvPowerSeries

variable {σ R B V : Type*} [CommRing R] [Algebra ℚ R] [CommRing B] [Algebra ℚ B] [Fintype V]

private lemma sum_eq_apply_empty_add {C : Type*} [AddCommMonoid C] (f : Finset V → C) :
    ∑ T, f T = f ∅ + ∑ T : Finset V with T.Nonempty, f T := by
  classical
  rw [← sum_filter_not_add_sum_filter univ Finset.Nonempty f]
  simp only [not_nonempty_iff_eq_empty, filter_eq', mem_univ, ite_true, sum_singleton]

/-- **The logarithm of a partition function from its grading by size.** Let `w ∅ = 1` and let the
image under `ψ` of every other weight have no constant term. Then the coefficient of `x ^ e` in the
logarithm of `ψ (∑ T, w T)` is that in the sum over `m ≤ M` of the images of the coefficients of
`log (∑ T, w T t ^ |T|)`, for every `M` at least `|e| * card V`. -/
theorem coeff_log_subst_sum_sub_one (w : Finset V → B) (hw : w ∅ = 1)
    (ψ : B →+* MvPowerSeries σ R) (hψ : ∀ T : Finset V, T.Nonempty → constantCoeff (ψ (w T)) = 0)
    (e : σ →₀ ℕ) {M : ℕ} (hM : e.degree * Fintype.card V ≤ M) :
    coeff e ((PowerSeries.log R).subst (ψ (∑ T, w T) - 1)) =
      ∑ m ∈ range (M + 1), coeff e (ψ (PowerSeries.coeff m
        (logOf (∑ T : Finset V, PowerSeries.monomial T.card (w T))))) := by
  classical
  set P : Polynomial (MvPowerSeries σ R) :=
    ∑ T : Finset V with T.Nonempty, Polynomial.monomial T.card (ψ (w T)) with hP
  have heval : P.eval 1 = ψ (∑ T, w T) - 1 := by
    rw [sum_eq_apply_empty_add w, map_add, hw, map_one, add_sub_cancel_left, map_sum, hP,
      Polynomial.eval_finsetSum]
    simp
  have h0 : P.coeff 0 = 0 := by
    rw [hP, Polynomial.finsetSum_coeff]
    exact sum_eq_zero fun T hT ↦ Polynomial.coeff_monomial_of_ne _
      (card_pos.2 (mem_filter.1 hT).2).ne
  have hc (m : ℕ) : constantCoeff (P.coeff m) = 0 := by
    rw [hP, Polynomial.finsetSum_coeff, map_sum]
    refine sum_eq_zero fun T hT ↦ ?_
    rcases eq_or_ne T.card m with rfl | h
    · rw [Polynomial.coeff_monomial_same]
      exact hψ T (mem_filter.1 hT).2
    · rw [Polynomial.coeff_monomial_of_ne _ h.symm, map_zero]
  have hdeg : P.natDegree ≤ Fintype.card V :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun T _ ↦
      (Polynomial.natDegree_monomial_le _).trans (card_le_univ T)
  set F : B⟦X⟧ := ∑ T : Finset V, PowerSeries.monomial T.card (w T) with hF
  have hF0 : PowerSeries.constantCoeff F = 1 := by
    rw [hF, sum_eq_apply_empty_add, map_add, map_sum, sum_eq_zero fun T hT ↦ ?_, add_zero]
    · simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hw]
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_monomial,
        ite_eq_right (card_pos.2 (mem_filter.1 hT).2).ne]
  have hPF : (P : (MvPowerSeries σ R)⟦X⟧) = PowerSeries.map ψ F - 1 := by
    have h1 : PowerSeries.map ψ (PowerSeries.monomial (∅ : Finset V).card (w ∅)) = 1 := by
      simp [hw]
    rw [hF, map_sum, sum_eq_apply_empty_add, h1, add_sub_cancel_left, hP,
      ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    refine sum_congr rfl fun T _ ↦ PowerSeries.ext fun n ↦ ?_
    rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe,
      Polynomial.coeff_monomial, PowerSeries.coeff_map, PowerSeries.coeff_monomial]
    simp only [eq_comm (a := n), apply_ite ψ, map_zero]
    rcases eq_or_ne T.card n with h | h <;> simp [h]
  have hmap : (PowerSeries.log (MvPowerSeries σ R)).subst (P : (MvPowerSeries σ R)⟦X⟧) =
      PowerSeries.map ψ (logOf F) := by
    have hsub : PowerSeries.HasSubst (F - 1) :=
      .of_constantCoeff_zero' (by rw [map_sub, hF0, map_one, sub_self])
    have h := PowerSeries.map_subst hsub (h := ψ) (PowerSeries.log B)
    rw [PowerSeries.map_log, map_sub, map_one] at h
    rw [hPF, logOf_eq]
    exact h.symm
  rw [← heval, coeff_log_subst_eval_one h0 hc e ((Nat.mul_le_mul_left _ hdeg).trans hM), hmap]
  simp only [PowerSeries.coeff_map]

end MvPowerSeries
