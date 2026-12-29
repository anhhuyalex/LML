/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Exchanging the variables of a power series with polynomial coefficients

A series `F ∈ R[y][[t]]` and a series `G ∈ R[t][[y]]` are transposes of each other if the
coefficient of `y^s t^m` of `F` is that of `G`. Transposes are closed under sums, products and the
derivative in `t`. Hence a polynomial relation between the derivatives of `F` with coefficients in
`R[y][t]` gives one between the derivatives of `G`. So if `G` satisfies no algebraic differential
equation in `t`, then the derivatives of `F` are algebraically independent over `R[y][t]`.

## Main results

* `PowerSeries.algebraicIndependent_iterate_derivative_of_transpose`: the transfer of differential
  transcendence.

This is the exchange of variables which the source leaves implicit between Lemmas G.2 and G.3 of
J. Li, Y. Li, Y. Qi, H.-Y. Sun, arXiv:2612.31314 (2026).
-/

public section

open Finset
open scoped Polynomial

namespace PowerSeries

variable {R : Type*} [CommRing R]

/-- Transposition of series with polynomial coefficients respects products. -/
private lemma coeff_coeff_mul_of_transpose {F F' G G' : (R[X])⟦X⟧}
    (h : ∀ s m, (coeff m F).coeff s = (coeff s G).coeff m)
    (h' : ∀ s m, (coeff m F').coeff s = (coeff s G').coeff m) (s m : ℕ) :
    (coeff m (F * F')).coeff s = (coeff s (G * G')).coeff m := by
  simp only [coeff_mul, Polynomial.finsetSum_coeff, Polynomial.coeff_mul]
  rw [sum_comm]
  exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by rw [h, h']

/-- A polynomial in `y` and `t`, read as a series in `t` or as a series in `y`, gives two
transposes, and the second has coefficients of bounded degree in `t`. -/
private lemma exists_transpose_polynomial (q : R[X][X]) :
    ∃ Q : (R[X])⟦X⟧, (∀ s m, (coeff m (q : (R[X])⟦X⟧)).coeff s = (coeff s Q).coeff m) ∧
      (∃ D, ∀ n, (coeff n Q).natDegree ≤ D) ∧ (Q = 0 → q = 0) := by
  set N := q.support.sup fun m ↦ (q.coeff m).natDegree with hN
  set Q : (R[X])⟦X⟧ := mk fun s ↦
    ∑ m ∈ range (q.natDegree + 1), Polynomial.monomial m ((q.coeff m).coeff s) with hQ
  have hcoeff (s m : ℕ) : (coeff s Q).coeff m = (q.coeff m).coeff s := by
    have h : ∑ k ∈ range (q.natDegree + 1), (Polynomial.monomial k ((q.coeff k).coeff s)).coeff m =
        if m ∈ range (q.natDegree + 1) then (q.coeff m).coeff s else 0 := by
      simp only [Polynomial.coeff_monomial, Finsupp.single_apply, sum_ite_eq]
    rw [hQ, coeff_mk, Polynomial.finsetSum_coeff, h]
    split_ifs with hm
    · rfl
    · rw [mem_range] at hm
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := q) (n := m) (by omega),
        Polynomial.coeff_zero]
  refine ⟨Q, fun s m ↦ by rw [Polynomial.coeff_coe, hcoeff], ⟨q.natDegree, fun n ↦ ?_⟩,
    fun h ↦ ?_⟩
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun m hm ↦ ?_
    rw [hcoeff, Polynomial.coeff_eq_zero_of_natDegree_lt hm, Polynomial.coeff_zero]
  · refine AddMonoidAlgebra.ext (Finsupp.ext fun m ↦
      AddMonoidAlgebra.ext (Finsupp.ext fun t ↦ ?_))
    change (q.coeff m).coeff t = ((0 : R[X][X]).coeff m).coeff t
    rw [← hcoeff, h, map_zero, Polynomial.coeff_zero, Polynomial.coeff_zero,
      Polynomial.coeff_zero]

/-- Evaluating a polynomial with coefficients in `R[y][t]` at a family of series, and the
polynomial with the transposed coefficients at the transposed series, gives transposes. -/
private lemma coeff_coeff_aeval_of_transpose {σ : Type*} {u v : σ → (R[X])⟦X⟧}
    (huv : ∀ j s m, (coeff m (u j)).coeff s = (coeff s (v j)).coeff m)
    (p : MvPolynomial σ R[X][X]) {Q : R[X][X] → (R[X])⟦X⟧}
    (hQ : ∀ (q : R[X][X]) (s m : ℕ), (coeff m (q : (R[X])⟦X⟧)).coeff s = (coeff s (Q q)).coeff m)
    (s m : ℕ) : (coeff m (MvPolynomial.aeval u p)).coeff s =
      (coeff s (MvPolynomial.aeval v
        (∑ e ∈ p.support, MvPolynomial.monomial e (Q (p.coeff e))))).coeff m := by
  classical
  rw [map_sum]
  conv_lhs => rw [p.as_sum, map_sum]
  simp only [map_sum, Polynomial.finsetSum_coeff]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, Algebra.algebraMap_self,
    RingHom.id_apply, algebraMap_apply', Algebra.algebraMap_self, PowerSeries.map_id, id_eq]
  refine coeff_coeff_mul_of_transpose (hQ _) ?_ s m
  have hone : ∀ s m, (coeff m (1 : (R[X])⟦X⟧)).coeff s = (coeff s (1 : (R[X])⟦X⟧)).coeff m := by
    intro s m
    simp only [coeff_one]
    split_ifs <;> simp_all [Polynomial.coeff_one]
  have hpow (j : σ) (k : ℕ) : ∀ s m,
      (coeff m (u j ^ k)).coeff s =
        (coeff s (v j ^ k)).coeff m := by
    induction k with
    | zero => simpa only [pow_zero] using hone
    | succ k ih =>
      simp only [pow_succ]
      exact coeff_coeff_mul_of_transpose ih (huv j)
  simp only [Finsupp.prod]
  induction e.support using Finset.induction_on with
  | empty => simpa only [prod_empty] using hone
  | insert j T hj ih =>
    simp only [prod_insert hj]
    exact coeff_coeff_mul_of_transpose (hpow j _) ih

/-- **Differential transcendence passes to the transpose.** Let `F ∈ R[y][[t]]` and
`G ∈ R[t][[y]]` have the same coefficients of `y^s t^m`. If no nonzero polynomial in
`G, ∂_t G, …`, with coefficients of bounded degree in `t`, vanishes, then `F` and its derivatives
in `t` of order less than `r` are algebraically independent over `R[y][t]`. -/
theorem algebraicIndependent_iterate_derivative_of_transpose {F G : (R[X])⟦X⟧}
    (h : ∀ s m, (coeff m F).coeff s = (coeff s G).coeff m) {r : ℕ}
    (hG : ∀ P : MvPolynomial (Fin r) (R[X])⟦X⟧, P ≠ 0 →
      (∃ D, ∀ e n, (coeff n (P.coeff e)).natDegree ≤ D) →
      MvPolynomial.aeval (fun j : Fin r ↦ (fun f : (R[X])⟦X⟧ ↦
        mk fun n ↦ Polynomial.derivative (coeff n f))^[(j : ℕ)] G) P ≠ 0) :
    AlgebraicIndependent R[X][X] fun j : Fin r ↦ (⇑(derivative (R := R[X])))^[j] F := by
  set δ : (R[X])⟦X⟧ → (R[X])⟦X⟧ := fun f ↦ mk fun n ↦ Polynomial.derivative (coeff n f) with hδ
  have hder (j s m : ℕ) : (coeff m ((⇑(derivative (R := R[X])))^[j] F)).coeff s =
      (coeff s (δ^[j] G)).coeff m := by
    induction j generalizing s m with
    | zero => exact h s m
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coeff_derivative, hδ,
        coeff_mk, Polynomial.coeff_derivative, ← Nat.cast_succ, Polynomial.coeff_mul_natCast, ih,
        Nat.cast_succ]
  choose Q hQ hQdeg hQ0 using exists_transpose_polynomial (R := R)
  refine algebraicIndependent_iff.2 fun p hp ↦ by_contra fun hp0 ↦ ?_
  set P : MvPolynomial (Fin r) (R[X])⟦X⟧ :=
    ∑ e ∈ p.support, MvPolynomial.monomial e (Q (p.coeff e)) with hP
  have hPc (e : Fin r →₀ ℕ) : P.coeff e = if e ∈ p.support then Q (p.coeff e) else 0 := by
    classical
    simp only [hP, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, sum_ite_eq]
  have hPne : P ≠ 0 := by
    obtain ⟨e, he⟩ := MvPolynomial.ne_zero_iff.1 hp0
    refine MvPolynomial.ne_zero_iff.2 ⟨e, fun h0 ↦ he (hQ0 _ ?_)⟩
    rwa [hPc, ite_eq_left (MvPolynomial.mem_support_iff.2 he)] at h0
  have hPdeg : ∃ D, ∀ e n, (coeff n (P.coeff e)).natDegree ≤ D := by
    choose D hD using fun e : Fin r →₀ ℕ ↦ hQdeg (p.coeff e)
    refine ⟨p.support.sup D, fun e n ↦ ?_⟩
    rw [hPc]
    split_ifs with he
    · exact (hD e n).trans (le_sup he)
    · simp
  refine hG P hPne hPdeg (PowerSeries.ext fun s ↦
    AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_))
  change (coeff s (MvPolynomial.aeval (fun j : Fin r ↦ δ^[j] G) P)).coeff m =
    (coeff s (0 : (R[X])⟦X⟧)).coeff m
  rw [hP, ← coeff_coeff_aeval_of_transpose
    (u := fun j : Fin r ↦ (⇑(derivative (R := R[X])))^[j] F)
    (v := fun j : Fin r ↦ δ^[j] G) (fun j ↦ hder j) p hQ, hp,
    map_zero, map_zero, Polynomial.coeff_zero, Polynomial.coeff_zero]

end PowerSeries
