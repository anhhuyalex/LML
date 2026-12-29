/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Domain

/-!
# Differential transcendence from the growth of degrees

Let `g = ∑ s, C s(t) y^s` be a power series in `y` whose coefficients are polynomials in `t`. If
`deg (C s) ≤ φ s` for a convex `φ` whose increments tend to infinity, and equality holds for
infinitely many `s`, then `g` satisfies no algebraic differential equation in `t`: no nonzero
polynomial in `g, ∂g, …, ∂ʳg`, with coefficients in `R[t][[y]]` of bounded degree in `t`,
vanishes.

The equation would give, through the coefficient of `y^{s + h}` of its first order expansion, one
fixed linear differential operator whose value on `C s` has degree about `φ (s - 1)`, but such an
operator lowers degrees only by a bounded amount.

## Main results

* `MvPolynomial.aeval_add_sub_sum_pderiv_mem`: Taylor's formula modulo the square of an ideal.
* `Polynomial.exists_forall_le_natDegree_sum_mul_iterate_derivative`: a nonzero linear differential
  operator with polynomial coefficients lowers large degrees by a bounded amount.
* `PowerSeries.aeval_mk_coeff_ne_zero_of_natDegree_growth`: the transcendence criterion for any
  coefficientwise operators which keep large degrees.
* `PowerSeries.aeval_iterate_derivative_ne_zero_of_natDegree_growth`: derivatives in `t`.
* `PowerSeries.aeval_mk_eval_mul_coeff_ne_zero_of_natDegree_growth`: multipliers `p j (s)`.
* `PowerSeries.aeval_iterate_X_mul_derivative_ne_zero_of_natDegree_growth`: the Euler derivative
  `y ∂/∂y`.
* `PowerSeries.aeval_iterate_derivative_self_ne_zero_of_natDegree_growth`: derivatives in `y`.
* `MvPolynomial.exists_aeval_pow_mul_eq`: weighted homogenisation.

## References

* The criterion is Lemma G.2 of J. Li, Y. Li, Y. Qi, H.-Y. Sun, *An exact solution to the
  three-dimensional Ising model: the arithmetic construction*, arXiv:2612.31314 (2026), which
  adapts an argument for another derivation from its reference [68]. Here `φ` need not vanish
  anywhere else than at `0`, and no growth along the set of equalities is assumed.
-/

public section

open Filter Finset

namespace MvPolynomial

/-- **Taylor's formula to first order.** If all `h i` lie in an ideal `I`, then
`P (x + h) - P x - ∑ i, ∂ᵢP x * h i` lies in `I ^ 2`. -/
theorem aeval_add_sub_sum_pderiv_mem {σ R A : Type*} [Fintype σ] [CommRing R] [CommRing A]
    [Algebra R A] (P : MvPolynomial σ R) {I : Ideal A} (x h : σ → A) (hh : ∀ i, h i ∈ I) :
    aeval (x + h) P - aeval x P - ∑ i, aeval x (pderiv i P) * h i ∈ I ^ 2 := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, add_mul, sum_add_distrib]
    convert add_mem hp hq using 1
    ring
  | mul_X p n hp =>
    have hsum : ∑ i, aeval x (pderiv i (p * X n)) * h i =
        x n * ∑ i, aeval x (pderiv i p) * h i + aeval x p * h n := by
      simp only [pderiv_mul, pderiv_X, map_add, map_mul, aeval_X, add_mul, sum_add_distrib,
        mul_sum]
      congr 1
      · exact sum_congr rfl fun i _ ↦ by ring
      · rw [sum_eq_single n (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi.symm]) (by simp)]
        simp
    have h1 : aeval (x + h) p - aeval x p ∈ I := by
      have h2 : ∑ i, aeval x (pderiv i p) * h i ∈ I :=
        sum_mem fun i _ ↦ I.mul_mem_left _ (hh i)
      simpa using add_mem (Ideal.pow_le_self two_ne_zero hp) h2
    have key : aeval (x + h) (p * X n) - aeval x (p * X n) -
        ∑ i, aeval x (pderiv i (p * X n)) * h i =
        x n * (aeval (x + h) p - aeval x p - ∑ i, aeval x (pderiv i p) * h i) +
          (aeval (x + h) p - aeval x p) * h n := by
      rw [hsum]
      simp only [map_mul, aeval_X, Pi.add_apply]
      ring
    rw [key]
    exact add_mem (Ideal.mul_mem_left _ _ hp) (by rw [pow_two]; exact Ideal.mul_mem_mul h1 (hh n))

/-- **Weighted homogenisation.** Replacing each variable `y j` of a polynomial `P` by
`a ^ w j * y j` costs only a power of `a`: there is `Q` with `Q (a ^ w * y) = a ^ N * P y`, whose
coefficients are those of `P` times powers of `a`. -/
theorem exists_aeval_pow_mul_eq {σ S : Type*} [Fintype σ] [CommSemiring S] (a : S) (w : σ → ℕ)
    (P : MvPolynomial σ S) : ∃ (N : ℕ) (Q : MvPolynomial σ S),
      (∀ y : σ → S, aeval (fun j ↦ a ^ w j * y j) Q = a ^ N * aeval y P) ∧
      ∀ d, Q.coeff d = a ^ (N - ∑ j, w j * d j) * P.coeff d := by
  classical
  set N := P.support.sup fun d ↦ ∑ j, w j * d j with hN
  set Q : MvPolynomial σ S :=
    ∑ d ∈ P.support, monomial d (a ^ (N - ∑ j, w j * d j) * P.coeff d) with hQ
  refine ⟨N, Q, fun y ↦ ?_, fun d ↦ ?_⟩
  · conv_rhs => rw [P.as_sum]
    rw [hQ, map_sum, map_sum, mul_sum]
    refine sum_congr rfl fun d hd ↦ ?_
    have hle : ∑ j, w j * d j ≤ N := le_sup (f := fun d : σ →₀ ℕ ↦ ∑ j, w j * d j) hd
    rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    simp only [mul_pow, prod_mul_distrib, ← pow_mul, prod_pow_eq_pow_sum, Algebra.algebraMap_self,
      RingHom.id_apply]
    conv_rhs => rw [← pow_sub_mul_pow a hle]
    ring
  · rw [hQ, coeff_sum]
    simp only [coeff_monomial]
    rw [sum_ite_eq]
    split_ifs with hd
    · rfl
    · rw [notMem_support_iff.1 hd, mul_zero]

end MvPolynomial

namespace Polynomial

/-- A nonzero combination of falling factorials of distinct degrees vanishes at finitely many
natural numbers only. -/
private lemma eventually_sum_mul_descFactorial_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {r : ℕ} {T : Finset (Fin (r + 1))} (hT : T.Nonempty) {c : Fin (r + 1) → R}
    (hc : ∀ j ∈ T, c j ≠ 0) :
    ∀ᶠ d : ℕ in atTop, (∑ j ∈ T, c j * (d.descFactorial (j : ℕ) : R)) ≠ 0 := by
  set q : R[X] := ∑ j ∈ T, C (c j) * descPochhammer R j with hq
  have hq0 : q ≠ 0 := by
    obtain ⟨j1, hj1, h1⟩ := T.exists_max_image (fun j ↦ (j : ℕ)) hT
    have hcj : q.coeff j1 = c j1 := by
      rw [hq, finsetSum_coeff, sum_eq_single j1]
      · have h2 := (monic_descPochhammer R (j1 : ℕ)).coeff_natDegree
        rw [descPochhammer_natDegree] at h2
        rw [coeff_C_mul, h2, mul_one]
      · intro j hj hne
        rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt, mul_zero]
        rw [descPochhammer_natDegree]
        exact lt_of_le_of_ne (h1 j hj) fun h ↦ hne (Fin.ext h)
      · exact fun h ↦ (h hj1).elim
    exact fun h ↦ hc j1 hj1 (by rw [← hcj, h, coeff_zero])
  have h : {d : ℕ | q.eval (d : R) = 0}.Finite :=
    (finite_setOfPred_isRoot hq0).preimage Nat.cast_injective.injOn
  have hev : ∀ᶠ d : ℕ in atTop, q.eval (d : R) ≠ 0 := by
    rw [← Nat.cofinite_eq_atTop]
    exact h.eventually_cofinite_notMem
  refine hev.mono fun d hd h0 ↦ hd ?_
  rw [hq, eval_finsetSum, ← h0]
  exact sum_congr rfl fun j _ ↦ by rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial]

/-- **A linear differential operator lowers large degrees by a bounded amount.** Let `A j` be
polynomials over a domain of characteristic zero, not all zero. There is `e` such that
`deg C + e ≤ deg (∑ j, A j * C⁽ʲ⁾)` for all `C` of large degree. -/
theorem exists_forall_le_natDegree_sum_mul_iterate_derivative {R : Type*} [CommRing R]
    [IsDomain R] [CharZero R] {r : ℕ} (A : Fin (r + 1) → R[X]) (hA : A ≠ 0) :
    ∃ e : ℤ, ∀ᶠ d : ℕ in atTop, ∀ C : R[X], C.natDegree = d → C ≠ 0 →
      (d : ℤ) + e ≤ (∑ j, A j * derivative^[j] C).natDegree := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hA
  set S := univ.filter fun j ↦ A j ≠ 0 with hS
  have hSne : S.Nonempty := ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩
  obtain ⟨j0, hj0, hmax⟩ := S.exists_max_image (fun j ↦ ((A j).natDegree : ℤ) - j) hSne
  set e : ℤ := ((A j0).natDegree : ℤ) - j0 with he
  set T := S.filter fun j ↦ ((A j).natDegree : ℤ) - j = e with hT
  have hroots : ∀ᶠ d : ℕ in atTop,
      (∑ j ∈ T, (A j).leadingCoeff * (d.descFactorial (j : ℕ) : R)) ≠ 0 :=
    eventually_sum_mul_descFactorial_ne_zero (T := T)
      ⟨j0, show j0 ∈ T from mem_filter.2 ⟨hj0, rfl⟩⟩ fun j hj ↦
      leadingCoeff_ne_zero.2 (mem_filter.1 (mem_filter.1 hj).1).2
  refine ⟨e, ?_⟩
  filter_upwards [hroots, eventually_ge_atTop (r + (-e).toNat)] with d hd hdr C hCd hC0
  set n := ((d : ℤ) + e).toNat with hn
  have hn' : (n : ℤ) = d + e := Int.toNat_of_nonneg (by omega)
  have hterm (j : Fin (r + 1)) : (A j * derivative^[j] C).coeff n =
      if j ∈ T then (A j).leadingCoeff * C.leadingCoeff * (d.descFactorial j : R) else 0 := by
    by_cases hj : A j = 0
    · simp [hj, hT, hS]
    have hjS : j ∈ S := mem_filter.2 ⟨mem_univ _, hj⟩
    have hjd : (j : ℕ) ≤ d := by have := j.isLt; omega
    have hDle : (derivative^[j] C).natDegree ≤ d - j :=
      hCd ▸ natDegree_iterate_derivative C j
    have hle := hmax j hjS
    split_ifs with hjT
    · have hje := (mem_filter.1 hjT).2
      have hnsum : n = (A j).natDegree + (d - j) := by omega
      rw [hnsum, coeff_mul_add_eq_of_natDegree_le le_rfl hDle, coeff_iterate_derivative,
        Nat.sub_add_cancel hjd, nsmul_eq_mul, coeff_natDegree, ← hCd, coeff_natDegree]
      ring
    · have hje : ((A j).natDegree : ℤ) - j < e :=
        lt_of_le_of_ne hle fun h ↦ hjT (mem_filter.2 ⟨hjS, h⟩)
      exact coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega))
  have hcoeff : (∑ j, A j * derivative^[j] C).coeff n =
      C.leadingCoeff * ∑ j ∈ T, (A j).leadingCoeff * (d.descFactorial (j : ℕ) : R) := by
    rw [finsetSum_coeff]
    simp only [hterm]
    rw [sum_ite_mem, univ_inter, mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  have hne : (∑ j, A j * derivative^[j] C).coeff n ≠ 0 :=
    hcoeff ▸ mul_ne_zero (leadingCoeff_ne_zero.2 hC0) hd
  rw [← hn']
  exact_mod_cast le_natDegree_of_ne_zero hne

end Polynomial

namespace MvPolynomial

/-- A partial derivative lowers the total degree of a polynomial that is not constant. -/
private lemma totalDegree_pderiv_lt {σ R : Type*} [CommSemiring R] {P : MvPolynomial σ R} (i : σ)
    (hP : 0 < P.totalDegree) : (pderiv i P).totalDegree < P.totalDegree := by
  classical
  rw [totalDegree, Finset.sup_lt_iff hP]
  intro m hm
  have h : m + Finsupp.single i 1 ∈ P.support := by
    rw [mem_support_iff] at hm ⊢
    exact fun h0 ↦ hm (by rw [coeff_pderiv, h0, zero_mul])
  have h1 := le_totalDegree h
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
    Finsupp.sum_single_index rfl] at h1
  exact h1

/-- In characteristic zero, a polynomial of positive total degree has a nonzero partial
derivative. -/
private lemma exists_pderiv_ne_zero {σ R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {P : MvPolynomial σ R} (hP : 0 < P.totalDegree) : ∃ i, pderiv i P ≠ 0 := by
  classical
  obtain ⟨m, hm, hpos⟩ := Finset.lt_sup_iff.1 hP
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra h
    push Not at h
    rw [show m = 0 from Finsupp.ext h, Finsupp.sum_zero_index] at hpos
    exact lt_irrefl _ hpos
  have hm' : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))
  refine ⟨i, fun h0 ↦ ?_⟩
  have h := congrArg (fun q : MvPolynomial σ R ↦ q.coeff (m - Finsupp.single i 1)) h0
  simp only [coeff_pderiv, hm'] at h
  exact (mul_eq_zero.1 h).elim (mem_support_iff.1 hm) (Nat.cast_add_one_ne_zero _)

end MvPolynomial

namespace PowerSeries

variable {R : Type*} [CommRing R]

/-- The series obtained from `g` by applying the additive map `L n` to its `n`-th coefficient. -/
local notation "𝔻[" L ", " g "]" => PowerSeries.mk fun n ↦ L n (PowerSeries.coeff n g)

/-- The derivative in `t` of a series whose coefficients are polynomials in `t`. -/
local notation "∂ₜ" => fun f : (Polynomial R)⟦X⟧ ↦
  PowerSeries.mk fun n ↦ Polynomial.derivative (PowerSeries.coeff n f)

private lemma coeff_iterate_derivative_coeff (f : (Polynomial R)⟦X⟧) (j n : ℕ) :
    coeff n (∂ₜ^[j] f) = Polynomial.derivative^[j] (coeff n f) := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => simp only [Function.iterate_succ_apply', coeff_mk, ih]

/-- Degrees of the coefficients of a product. -/
private lemma natDegree_coeff_mul_le {f g : (Polynomial R)⟦X⟧} {Φ Ψ Θ : ℕ → ℝ}
    (hf : ∀ n, ((coeff n f).natDegree : ℝ) ≤ Φ n) (hg : ∀ n, ((coeff n g).natDegree : ℝ) ≤ Ψ n)
    (h : ∀ a b, Φ a + Ψ b ≤ Θ (a + b)) (n : ℕ) : ((coeff n (f * g)).natDegree : ℝ) ≤ Θ n := by
  have hΘ : 0 ≤ Θ n := by
    have := (add_le_add ((Nat.cast_nonneg _).trans (hf 0)) ((Nat.cast_nonneg _).trans (hg n))).trans
      (h 0 n)
    simpa using this
  refine (Nat.le_floor_iff hΘ).1 ?_
  rw [coeff_mul]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun p hp ↦
    Polynomial.natDegree_mul_le.trans ((Nat.le_floor_iff hΘ).2 ?_)
  rw [Nat.cast_add, ← mem_antidiagonal.1 hp]
  exact (add_le_add (hf _) (hg _)).trans (h _ _)

/-- A function with nondecreasing increments has nondecreasing shifted differences. -/
private lemma sub_le_sub_of_monotone_increments {φ : ℕ → ℝ}
    (hφ : Monotone fun n ↦ φ (n + 1) - φ n) {a b : ℕ} (hab : a ≤ b) (k : ℕ) :
    φ (a + k) - φ a ≤ φ (b + k) - φ b := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := hφ (Nat.add_le_add_right hab k)
    simp only at h
    rw [← add_assoc, ← add_assoc]
    linarith

/-- A convex function `φ` with `φ 0 = 0` extends from `[0, m]` to a superadditive function, by
repeating it with period `m`. -/
private lemma superadditive_periodic {φ : ℕ → ℝ} (hφ0 : φ 0 = 0)
    (hφ : Monotone fun n ↦ φ (n + 1) - φ n) {m : ℕ} (hm : 0 < m) (a b : ℕ) :
    ((a / m : ℕ) * φ m + φ (a % m)) + ((b / m : ℕ) * φ m + φ (b % m)) ≤
      (((a + b) / m : ℕ) : ℝ) * φ m + φ ((a + b) % m) := by
  have ha := Nat.mod_lt a hm
  have hb := Nat.mod_lt b hm
  rw [Nat.add_div hm, Nat.add_mod]
  split_ifs with h
  · have e : (a % m + b % m) % m = a % m + b % m - m := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    have key := sub_le_sub_of_monotone_increments hφ
      (show a % m + b % m - m ≤ b % m by omega) (m - b % m)
    rw [show a % m + b % m - m + (m - b % m) = a % m by omega,
      show b % m + (m - b % m) = m by omega] at key
    rw [e]
    push_cast
    linarith
  · rw [Nat.mod_eq_of_lt (not_le.1 h), add_zero]
    have key := sub_le_sub_of_monotone_increments hφ (Nat.zero_le (b % m)) (a % m)
    rw [zero_add, hφ0, add_comm (b % m)] at key
    push_cast
    linarith

/-- Degrees of the coefficients of `P (J₀, …)`, for `Ψ` superadditive: if the coefficients of the
`J i` have degrees at most `Ψ` and those of `P` at most `D`, then the result is at most `D + Ψ`. -/
private lemma natDegree_coeff_aeval_le {σ : Type*} [Finite σ] {Ψ : ℕ → ℝ}
    (hΨnn : ∀ n, 0 ≤ Ψ n) (hΨmono : Monotone Ψ) (hsup : ∀ a b, Ψ a + Ψ b ≤ Ψ (a + b))
    {J : σ → (Polynomial R)⟦X⟧} (hJ : ∀ i n, ((coeff n (J i)).natDegree : ℝ) ≤ Ψ n)
    (P : MvPolynomial σ (Polynomial R)⟦X⟧) {D : ℕ}
    (hD : ∀ d n, (coeff n (P.coeff d)).natDegree ≤ D) (n : ℕ) :
    ((coeff n (MvPolynomial.aeval J P)).natDegree : ℝ) ≤ D + Ψ n := by
  classical
  cases nonempty_fintype σ
  have hmul (f f' : (Polynomial R)⟦X⟧) (hf : ∀ n, ((coeff n f).natDegree : ℝ) ≤ Ψ n)
      (hf' : ∀ n, ((coeff n f').natDegree : ℝ) ≤ Ψ n) (n : ℕ) :
      ((coeff n (f * f')).natDegree : ℝ) ≤ Ψ n := natDegree_coeff_mul_le hf hf' hsup n
  have hone (n : ℕ) : ((coeff n (1 : (Polynomial R)⟦X⟧)).natDegree : ℝ) ≤ Ψ n := by
    rw [coeff_one]
    split_ifs <;> simp [hΨnn]
  have hpow (i : σ) (k : ℕ) : ∀ n, ((coeff n (J i ^ k)).natDegree : ℝ) ≤ Ψ n := by
    induction k with
    | zero => simpa only [pow_zero] using hone
    | succ k ih => rw [pow_succ]; exact hmul _ _ ih (hJ i)
  have hprod (d : σ →₀ ℕ) : ∀ n, ((coeff n (∏ i, J i ^ d i)).natDegree : ℝ) ≤ Ψ n :=
    Finset.prod_induction _ (fun f : (Polynomial R)⟦X⟧ ↦ ∀ n, ((coeff n f).natDegree : ℝ) ≤ Ψ
      n) hmul hone
      fun i _ ↦ hpow i _
  have hn : (0 : ℝ) ≤ D + Ψ n := add_nonneg (Nat.cast_nonneg _) (hΨnn n)
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', map_sum]
  refine (Nat.le_floor_iff hn).1 (Polynomial.natDegree_sum_le_of_forall_le _ _ fun d _ ↦
    (Nat.le_floor_iff hn).2 ?_)
  rw [Algebra.algebraMap_self, RingHom.id_apply]
  exact natDegree_coeff_mul_le (Φ := fun _ ↦ (D : ℝ)) (Θ := fun n ↦ D + Ψ n)
    (fun k ↦ Nat.cast_le.2 (hD d k)) (hprod d)
    (fun a b ↦ add_le_add_right (hΨmono (Nat.le_add_left b a)) _) n

/-- If `deg (coeff s g) ≤ φ s` with `φ` convex, `φ 0 = 0`, and `P` has coefficients of degree at
most `D`, then substituting in `P` the images of the truncation of `g` below `y^{m+1}` under
coefficientwise maps which do not raise degrees gives coefficients of degree at most
`D + φ m + φ i` at `y^{m+i}`, for `i < m`. -/
private lemma natDegree_coeff_aeval_trunc_le {φ : ℕ → ℝ} (hφ0 : φ 0 = 0)
    (hφ : Monotone fun n ↦ φ (n + 1) - φ n) {g : (Polynomial R)⟦X⟧}
    (hg : ∀ s, ((coeff s g).natDegree : ℝ) ≤ φ s) {σ : Type*} [Finite σ]
    {L : σ → ℕ → Polynomial R →+ Polynomial R}
    (hL : ∀ j n C, (L j n C).natDegree ≤ C.natDegree)
    (P : MvPolynomial σ (Polynomial R)⟦X⟧) {D : ℕ}
    (hD : ∀ d n, (coeff n (P.coeff d)).natDegree ≤ D) {m i : ℕ} (hi : i < m) :
    ((coeff (m + i) (MvPolynomial.aeval (fun j : σ ↦
      𝔻[L j, (trunc (m + 1) g : (Polynomial R)⟦X⟧)]) P)).natDegree : ℝ) ≤
      D + (φ m + φ i) := by
  have hm : 0 < m := by omega
  set Ψ : ℕ → ℝ := fun n ↦ (n / m : ℕ) * φ m + φ (n % m) with hΨ
  have hφnn (n : ℕ) : 0 ≤ φ n := (Nat.cast_nonneg _).trans (hg n)
  have hΨnn (n : ℕ) : 0 ≤ Ψ n := add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hφnn m)) (hφnn _)
  have hsup (a b : ℕ) : Ψ a + Ψ b ≤ Ψ (a + b) := superadditive_periodic hφ0 hφ hm a b
  have hΨmono : Monotone Ψ := fun a b hab ↦ by
    have := hsup a (b - a)
    rw [Nat.add_sub_cancel' hab] at this
    linarith [hΨnn (b - a)]
  have hΨφ (n : ℕ) (hn : n ≤ m) : Ψ n = φ n := by
    rcases hn.lt_or_eq with h | rfl
    · simp [hΨ, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    · simp [hΨ, Nat.div_self hm, hφ0]
  have hJ (j : σ) (n : ℕ) :
      ((coeff n 𝔻[L j, (trunc (m + 1) g : (Polynomial R)⟦X⟧)]).natDegree : ℝ) ≤ Ψ n := by
    rw [coeff_mk, Polynomial.coeff_coe, coeff_trunc]
    split_ifs with h
    · exact le_trans (Nat.cast_le.2 (hL j n _)) ((hg n).trans_eq (hΨφ n (by omega)).symm)
    · rw [map_zero, Polynomial.natDegree_zero, Nat.cast_zero]
      exact hΨnn n
  have hall := natDegree_coeff_aeval_le hΨnn hΨmono hsup hJ P hD
  have hmi : Ψ (m + i) = φ m + φ i := by
    simp only [hΨ, Nat.add_div_left i hm, Nat.add_mod_left, Nat.div_eq_of_lt hi,
      Nat.mod_eq_of_lt hi]
    push_cast
    ring
  exact hmi ▸ hall (m + i)

/-- A finite family of power series that are not all zero has a lowest order. -/
private lemma exists_coeff_ne_zero_of_lowest_order {σ A : Type*} [Finite σ] [Semiring A]
    {F : σ → A⟦X⟧} (hF : ∃ i, F i ≠ 0) :
    ∃ h, (fun i ↦ coeff h (F i)) ≠ 0 ∧ ∀ i, ∀ a < h, coeff a (F i) = 0 := by
  classical
  cases nonempty_fintype σ
  obtain ⟨i, hi⟩ := hF
  obtain ⟨j, hj, hmin⟩ := (univ.filter fun i ↦ F i ≠ 0).exists_min_image
    (fun i ↦ (F i).order.toNat) ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩
  refine ⟨(F j).order.toNat, fun h ↦ coeff_order (mem_filter.1 hj).2 (congrFun h j),
    fun k a ha ↦ ?_⟩
  by_cases hk : F k = 0
  · rw [hk, map_zero]
  refine coeff_of_lt_order a ?_
  rw [← ENat.natCast_toNat (order_eq_top.not.2 hk)]
  exact_mod_cast ha.trans_le (hmin k (mem_filter.2 ⟨mem_univ _, hk⟩))

/-- A partial derivative does not raise the degrees in `t` of the coefficients of a relation. -/
private lemma natDegree_coeff_pderiv_le {σ : Type*} {D : ℕ}
    {P : MvPolynomial σ (Polynomial R)⟦X⟧} (hD : ∀ d n, (coeff n (P.coeff d)).natDegree ≤ D)
    (i : σ) (d : σ →₀ ℕ) (n : ℕ) : (coeff n ((MvPolynomial.pderiv i P).coeff d)).natDegree ≤ D := by
  rw [MvPolynomial.coeff_pderiv, ← Nat.cast_add_one, mul_comm, ← nsmul_eq_mul, map_nsmul]
  exact (Polynomial.natDegree_smul_le _ _).trans (hD _ _)

/-- A nonnegative sequence whose increments tend to infinity tends to infinity. -/
private lemma tendsto_atTop_of_increments {φ : ℕ → ℝ} (hφ : ∀ n, 0 ≤ φ n)
    (hinc : Tendsto (fun n ↦ φ (n + 1) - φ n) atTop atTop) : Tendsto φ atTop atTop := by
  refine (tendsto_add_atTop_iff_nat 1).1 (tendsto_atTop_mono (fun n ↦ ?_) hinc)
  linarith [hφ n]

/-- Coefficientwise additive maps applied to the truncation of `g` below `y^s` agree with their
images of `g` below `y^s` and have no term in `y^s`. -/
private lemma coeff_mk_trunc (L : ℕ → Polynomial R →+ Polynomial R) (g : (Polynomial R)⟦X⟧)
    (s : ℕ) :
    (∀ a < s, coeff a 𝔻[L, (trunc s g : (Polynomial R)⟦X⟧)] = coeff a 𝔻[L, g]) ∧
      coeff s 𝔻[L, (trunc s g : (Polynomial R)⟦X⟧)] = 0 := by
  refine ⟨fun a ha ↦ ?_, ?_⟩
  · simp only [coeff_mk, Polynomial.coeff_coe, coeff_trunc, ite_eq_left ha]
  · rw [coeff_mk, Polynomial.coeff_coe, coeff_trunc, ite_eq_right (lt_irrefl s), map_zero]

/-- **The first order part of a relation.** Let `P (J) = 0`, let the series `J' i` agree with
`J i` below `y^s` and have no term in `y^s`, and let every `∂ᵢP (J)` be divisible by `y^h` with
`h < s`. Then the coefficient of `y^{s+h}` in `P (J')` is linear in the coefficients of `y^s` of
the `J i`. -/
private lemma coeff_aeval_eq_neg_sum {σ A : Type*} [Fintype σ] [CommRing A]
    (P : MvPolynomial σ A⟦X⟧) {J J' : σ → A⟦X⟧} {h s : ℕ} (hhs : h < s)
    (hP : MvPolynomial.aeval J P = 0) (hlt : ∀ i, ∀ a < s, coeff a (J' i) = coeff a (J i))
    (hs : ∀ i, coeff s (J' i) = 0)
    (hlow : ∀ i, ∀ a < h, coeff a (MvPolynomial.aeval J (MvPolynomial.pderiv i P)) = 0) :
    coeff (s + h) (MvPolynomial.aeval J' P) =
      -∑ i, coeff h (MvPolynomial.aeval J (MvPolynomial.pderiv i P)) * coeff s (J i) := by
  set I : Ideal A⟦X⟧ := Ideal.span {X ^ s} with hI
  have hmem (i : σ) : J' i - J i ∈ I := by
    rw [hI, Ideal.mem_span_singleton, X_pow_dvd_iff]
    exact fun a ha ↦ by rw [map_sub, hlt i a ha, sub_self]
  have htay := MvPolynomial.aeval_add_sub_sum_pderiv_mem P J (fun i ↦ J' i - J i) hmem
  rw [show J + (fun i ↦ J' i - J i) = J' from funext fun i ↦ add_sub_cancel _ _, hP, sub_zero,
    hI, Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← pow_mul, X_pow_dvd_iff] at htay
  have h0 := htay (s + h) (by omega)
  rw [map_sub, sub_eq_zero, map_sum] at h0
  rw [h0, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [coeff_mul, sum_eq_single (h, s)]
  · rw [map_sub, hs, zero_sub, mul_neg]
  · rintro ⟨a, b⟩ hab hne
    rw [mem_antidiagonal] at hab
    rcases lt_or_ge a h with ha | ha
    · rw [hlow i a ha, zero_mul]
    · have hb : b < s := by
        refine lt_of_le_of_ne (by omega) fun hbs ↦ hne ?_
        rw [Prod.mk.injEq]
        omega
      rw [map_sub, hlt i b hb, sub_self, mul_zero]
  · exact fun h' ↦ (h' (mem_antidiagonal.2 (add_comm _ _))).elim

/-- **Transcendence from the growth of degrees, for coefficientwise operators.** Let
`g = ∑ s, C s(t) y^s` with `deg (C s) ≤ φ s`, where `φ 0 = 0`, the increments of `φ` are
nondecreasing and tend to infinity, and `deg (C s) = φ s` for infinitely many `s`. Let the series
`J j` be obtained from `g` by applying additive maps `L j s` to its coefficients, none of which
raises degrees, and suppose that every nontrivial combination `∑ j, A j * L j s (C s)` with fixed
coefficients has degree at least `deg (C s)` minus a constant when equality holds and `s` is large.
Then no nonzero polynomial in the `J j`, with coefficients in `R[t][[y]]` of bounded degree in `t`,
vanishes. -/
theorem aeval_mk_coeff_ne_zero_of_natDegree_growth [IsDomain R] [CharZero R]
    {φ : ℕ → ℝ} (hφ0 : φ 0 = 0) (hφ : Monotone fun n ↦ φ (n + 1) - φ n)
    (hinc : Tendsto (fun n ↦ φ (n + 1) - φ n) atTop atTop) {g : (Polynomial R)⟦X⟧}
    (hle : ∀ s, ((coeff s g).natDegree : ℝ) ≤ φ s)
    (heq : ∃ᶠ s in atTop, ((coeff s g).natDegree : ℝ) = φ s) {σ : Type*} [Fintype σ]
    {L : σ → ℕ → Polynomial R →+ Polynomial R}
    (hL : ∀ j n C, (L j n C).natDegree ≤ C.natDegree)
    (hop : ∀ A : σ → Polynomial R, A ≠ 0 → ∃ e : ℤ, ∀ᶠ s in atTop,
      ((coeff s g).natDegree : ℝ) = φ s → ((coeff s g).natDegree : ℤ) + e ≤
        (∑ j, A j * L j s (coeff s g)).natDegree)
    (P : MvPolynomial σ (Polynomial R)⟦X⟧) (hP : P ≠ 0)
    (hPdeg : ∃ D, ∀ d n, (coeff n (P.coeff d)).natDegree ≤ D) :
    MvPolynomial.aeval (fun j ↦ 𝔻[L j, g]) P ≠ 0 := by
  classical
  induction hN : P.totalDegree using Nat.strong_induction_on generalizing P with
  | ind N ih =>
  intro h0
  subst hN
  obtain ⟨D, hD⟩ := hPdeg
  rcases Nat.eq_zero_or_pos P.totalDegree with hdeg | hdeg
  · have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 hdeg
    rw [hC, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at h0
    exact hP (by rw [hC, h0, map_zero])
  set J : σ → (Polynomial R)⟦X⟧ := fun j ↦ 𝔻[L j, g] with hJ
  set S : σ → (Polynomial R)⟦X⟧ := fun j ↦ MvPolynomial.aeval J (MvPolynomial.pderiv j P) with hS
  -- some derivative of the relation does not vanish
  have : CharZero (Polynomial R)⟦X⟧ :=
    (PowerSeries.C.charZero_iff PowerSeries.C_injective).1 inferInstance
  obtain ⟨i, hi⟩ := MvPolynomial.exists_pderiv_ne_zero hdeg
  have hSi : S i ≠ 0 := by
    exact ih _ (MvPolynomial.totalDegree_pderiv_lt i hdeg) _ hi
      ⟨D, natDegree_coeff_pderiv_le hD i⟩ rfl
  obtain ⟨h, hA, hlow⟩ := exists_coeff_ne_zero_of_lowest_order (F := S) ⟨i, hSi⟩
  obtain ⟨e, he⟩ := hop _ hA
  have hφtop : Tendsto φ atTop atTop :=
    tendsto_atTop_of_increments (fun n ↦ (Nat.cast_nonneg _).trans (hle n)) hinc
  -- choose a large `s` at which the degree bound is attained
  obtain ⟨s, hs, h1, h2, h3⟩ := (heq.and_eventually
    (he.and
      (((hinc.comp (tendsto_sub_atTop_nat 1)).eventually_gt_atTop (D + φ (h + 1) - e)).and
        (eventually_ge_atTop (h + 3))))).exists
  have hsm : s - 1 + 1 = s := by omega
  rw [Function.comp_apply, hsm] at h2
  have htr (j : σ) := coeff_mk_trunc (L j) g s
  have hlin := coeff_aeval_eq_neg_sum P (J := J) (h := h) (s := s)
    (J' := fun j ↦ 𝔻[L j, (trunc (s - 1 + 1) g : (Polynomial R)⟦X⟧)]) (by omega) h0
    (fun j ↦ hsm.symm ▸ (htr j).1) (fun j ↦ hsm.symm ▸ (htr j).2) hlow
  have hup := natDegree_coeff_aeval_trunc_le hφ0 hφ hle hL P hD (m := s - 1) (i := h + 1) (by omega)
  rw [show s - 1 + (h + 1) = s + h by omega, hlin, Polynomial.natDegree_neg] at hup
  simp only [hJ, coeff_mk] at hup
  have hlow' : ((coeff s g).natDegree : ℝ) + e ≤
      ((∑ j, coeff h (S j) * L j s (coeff s g)).natDegree : ℝ) := by
    exact_mod_cast h1 hs
  simp only [hS] at hlow' hup h2
  linarith

/-- **Differential transcendence from the growth of degrees.** Let `g = ∑ s, C s(t) y^s` with
`deg (C s) ≤ φ s`, where `φ 0 = 0`, the increments of `φ` are nondecreasing and tend to infinity,
and `deg (C s) = φ s` for infinitely many `s`. Then no nonzero polynomial in `g, ∂g, …, ∂ʳg`, with
coefficients in `R[t][[y]]` of bounded degree in `t`, vanishes, where `∂` is the derivative
in `t`. -/
theorem aeval_iterate_derivative_ne_zero_of_natDegree_growth [IsDomain R] [CharZero R]
    {φ : ℕ → ℝ} (hφ0 : φ 0 = 0) (hφ : Monotone fun n ↦ φ (n + 1) - φ n)
    (hinc : Tendsto (fun n ↦ φ (n + 1) - φ n) atTop atTop) {g : (Polynomial R)⟦X⟧}
    (hle : ∀ s, ((coeff s g).natDegree : ℝ) ≤ φ s)
    (heq : ∃ᶠ s in atTop, ((coeff s g).natDegree : ℝ) = φ s) {r : ℕ}
    (P : MvPolynomial (Fin (r + 1)) (Polynomial R)⟦X⟧) (hP : P ≠ 0)
    (hPdeg : ∃ D, ∀ d n, (coeff n (P.coeff d)).natDegree ≤ D) :
    MvPolynomial.aeval (fun j : Fin (r + 1) ↦ ∂ₜ^[(j : ℕ)] g) P ≠ 0 := by
  set L : Fin (r + 1) → ℕ → Polynomial R →+ Polynomial R := fun j _ ↦
    { toFun := Polynomial.derivative^[(j : ℕ)]
      map_zero' := iterate_map_zero Polynomial.derivative (j : ℕ)
      map_add' := iterate_map_add Polynomial.derivative (j : ℕ) } with hL
  have hLapply (j : Fin (r + 1)) (n : ℕ) (C : Polynomial R) :
      L j n C = Polynomial.derivative^[(j : ℕ)] C := rfl
  have hJ (j : Fin (r + 1)) : ∂ₜ^[(j : ℕ)] g = 𝔻[L j, g] := by
    ext1 n
    rw [coeff_iterate_derivative_coeff, coeff_mk]
    rfl
  simp only [hJ]
  refine aeval_mk_coeff_ne_zero_of_natDegree_growth hφ0 hφ hinc hle heq
    (fun j n C ↦ ?_) (fun A hA ↦ ?_) P hP hPdeg
  · exact (Polynomial.natDegree_iterate_derivative C (j : ℕ)).trans (Nat.sub_le _ _)
  obtain ⟨e, he⟩ := Polynomial.exists_forall_le_natDegree_sum_mul_iterate_derivative A hA
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  have hφtop : Tendsto φ atTop atTop :=
    tendsto_atTop_of_increments (fun n ↦ (Nat.cast_nonneg _).trans (hle n)) hinc
  refine ⟨e, ?_⟩
  filter_upwards [hφtop.eventually_gt_atTop (N : ℝ)] with s hs heqs
  have hN' : N < (coeff s g).natDegree := by exact_mod_cast heqs ▸ hs
  simp only [hLapply]
  exact hN _ hN'.le _ rfl (Polynomial.ne_zero_of_natDegree_gt hN')

/-- **Transcendence from the growth of degrees, for multipliers.** Under the growth condition of
`aeval_iterate_derivative_ne_zero_of_natDegree_growth`, let `J j` have the coefficients
`p j (s) * C s`, where the `p j` are monic integer polynomials of distinct degrees. Then no nonzero
polynomial in the `J j`, with coefficients in `R[t][[y]]` of bounded degree in `t`, vanishes. -/
theorem aeval_mk_eval_mul_coeff_ne_zero_of_natDegree_growth [IsDomain R] [CharZero R]
    {φ : ℕ → ℝ} (hφ0 : φ 0 = 0) (hφ : Monotone fun n ↦ φ (n + 1) - φ n)
    (hinc : Tendsto (fun n ↦ φ (n + 1) - φ n) atTop atTop) {g : (Polynomial R)⟦X⟧}
    (hle : ∀ s, ((coeff s g).natDegree : ℝ) ≤ φ s)
    (heq : ∃ᶠ s in atTop, ((coeff s g).natDegree : ℝ) = φ s) {σ : Type*} [Finite σ]
    {p : σ → Polynomial ℤ} (hp : ∀ j, (p j).Monic)
    (hpdeg : Function.Injective fun j ↦ (p j).natDegree)
    (P : MvPolynomial σ (Polynomial R)⟦X⟧) (hP : P ≠ 0)
    (hPdeg : ∃ D, ∀ d n, (coeff n (P.coeff d)).natDegree ≤ D) :
    MvPolynomial.aeval (fun j ↦ PowerSeries.mk fun n ↦
      (((p j).eval (n : ℤ) : ℤ) : Polynomial R) * coeff n g) P ≠ 0 := by
  classical
  have := Fintype.ofFinite σ
  refine aeval_mk_coeff_ne_zero_of_natDegree_growth hφ0 hφ hinc hle heq
    (L := fun j n ↦ AddMonoidHom.mulLeft (((p j).eval (n : ℤ) : ℤ) : Polynomial R))
    (fun j n C ↦ ?_) (fun A hA ↦ ⟨0, ?_⟩) P hP hPdeg
  · rw [AddMonoidHom.coe_mulLeft]
    exact Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_intCast, zero_add])
  set q : σ → Polynomial (Polynomial R) := fun j ↦ (p j).map (Int.castRingHom (Polynomial R))
    with hq
  set Q : Polynomial (Polynomial R) := ∑ j, Polynomial.C (A j) * q j with hQ
  have hQ0 : Q ≠ 0 := by
    -- the leading coefficient of the term of largest degree survives
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hA
    obtain ⟨i, hi, hmax⟩ := exists_max_image ({j | A j ≠ 0} : Finset σ)
      (fun j ↦ (p j).natDegree) ⟨j₀, mem_filter.2 ⟨mem_univ _, hj₀⟩⟩
    have hAi := (mem_filter.1 hi).2
    refine fun h ↦ hAi ?_
    have hcoeff : Q.coeff (p i).natDegree = A i := by
      rw [hQ, Polynomial.finsetSum_coeff, sum_eq_single i]
      · rw [Polynomial.coeff_C_mul, hq, Polynomial.coeff_map, (hp i).coeff_natDegree, map_one,
          mul_one]
      · intro j _ hji
        rcases eq_or_ne (A j) 0 with h0 | h0
        · rw [h0, map_zero, zero_mul, Polynomial.coeff_zero]
        have hlt := lt_of_le_of_ne (hmax j (mem_filter.2 ⟨mem_univ _, h0⟩))
          fun h ↦ hji (hpdeg h)
        rw [Polynomial.coeff_C_mul, hq, Polynomial.coeff_map,
          Polynomial.coeff_eq_zero_of_natDegree_lt hlt, map_zero, mul_zero]
      · exact fun h ↦ (h (mem_univ _)).elim
    rw [← hcoeff, h, Polynomial.coeff_zero]
  have hroots : ∀ᶠ s : ℕ in atTop, Q.eval (s : Polynomial R) ≠ 0 := by
    have h := (Polynomial.finite_setOfPred_isRoot hQ0).preimage
      (Nat.cast_injective (R := Polynomial R)).injOn
    rw [← Nat.cofinite_eq_atTop]
    exact h.eventually_cofinite_notMem
  filter_upwards [hroots] with s hs _
  have hsum : ∑ j, A j * AddMonoidHom.mulLeft (((p j).eval (s : ℤ) : ℤ) : Polynomial R)
      (coeff s g) = Q.eval (s : Polynomial R) * coeff s g := by
    rw [hQ, Polynomial.eval_finsetSum, sum_mul]
    refine sum_congr rfl fun j _ ↦ ?_
    have h : (q j).eval (s : Polynomial R) = (((p j).eval (s : ℤ) : ℤ) : Polynomial R) := by
      rw [← Int.cast_natCast (R := Polynomial R) s, hq, ← eq_intCast (Int.castRingHom _) (s : ℤ),
        Polynomial.eval_map, Polynomial.eval₂_hom, eq_intCast]
    rw [AddMonoidHom.coe_mulLeft, Polynomial.eval_C_mul, h, mul_assoc]
  rw [hsum, add_zero]
  rcases eq_or_ne (coeff s g) 0 with h0 | h0
  · simp [h0]
  rw [Polynomial.natDegree_mul hs h0]
  omega

/-- **Differential transcendence in the variable of the series.** Under the growth condition of
`aeval_iterate_derivative_ne_zero_of_natDegree_growth`, no nonzero polynomial in
`g, δ g, …, δʳ g`, with coefficients in `R[t][[y]]` of bounded degree in `t`, vanishes, where
`δ = y ∂/∂y`. -/
theorem aeval_iterate_X_mul_derivative_ne_zero_of_natDegree_growth [IsDomain R] [CharZero R]
    {φ : ℕ → ℝ} (hφ0 : φ 0 = 0) (hφ : Monotone fun n ↦ φ (n + 1) - φ n)
    (hinc : Tendsto (fun n ↦ φ (n + 1) - φ n) atTop atTop) {g : (Polynomial R)⟦X⟧}
    (hle : ∀ s, ((coeff s g).natDegree : ℝ) ≤ φ s)
    (heq : ∃ᶠ s in atTop, ((coeff s g).natDegree : ℝ) = φ s) {r : ℕ}
    (P : MvPolynomial (Fin r) (Polynomial R)⟦X⟧) (hP : P ≠ 0)
    (hPdeg : ∃ D, ∀ d n, (coeff n (P.coeff d)).natDegree ≤ D) :
    MvPolynomial.aeval
      (fun j : Fin r ↦ (fun f ↦ X * derivative (R := Polynomial R) f)^[(j : ℕ)] g) P ≠ 0 := by
  have hcoeff (j n : ℕ) : coeff n ((fun f ↦ X * derivative (R := Polynomial R) f)^[j] g) =
      (n : Polynomial R) ^ j * coeff n g := by
    induction j generalizing n with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      cases n with
      | zero => simp
      | succ n =>
        rw [coeff_succ_X_mul, coeff_derivative, ih, pow_succ, Nat.cast_add_one]
        ring
  have hJ (j : Fin r) : (fun f ↦ X * derivative (R := Polynomial R) f)^[(j : ℕ)] g =
      PowerSeries.mk fun n ↦
        (((Polynomial.X ^ (j : ℕ) : Polynomial ℤ).eval (n : ℤ) : ℤ) : Polynomial R) *
          coeff n g := by
    ext1 n
    rw [hcoeff, coeff_mk, Polynomial.eval_pow, Polynomial.eval_X, Int.cast_pow, Int.cast_natCast]
  simp only [hJ]
  exact aeval_mk_eval_mul_coeff_ne_zero_of_natDegree_growth hφ0 hφ hinc hle heq
    (fun j ↦ Polynomial.monic_X_pow _)
    (fun i j h ↦ Fin.val_injective (by simpa using h)) P hP hPdeg

/-- **Differential transcendence for the ordinary derivative in the variable of the series.** Under
the growth condition of `aeval_iterate_derivative_ne_zero_of_natDegree_growth`, no nonzero
polynomial in `g, ∂g, …, ∂ʳg`, with coefficients in `R[t][[y]]` of bounded degree in `t`, vanishes,
where `∂ = ∂/∂y`. -/
theorem aeval_iterate_derivative_self_ne_zero_of_natDegree_growth [IsDomain R] [CharZero R]
    {φ : ℕ → ℝ} (hφ0 : φ 0 = 0) (hφ : Monotone fun n ↦ φ (n + 1) - φ n)
    (hinc : Tendsto (fun n ↦ φ (n + 1) - φ n) atTop atTop) {g : (Polynomial R)⟦X⟧}
    (hle : ∀ s, ((coeff s g).natDegree : ℝ) ≤ φ s)
    (heq : ∃ᶠ s in atTop, ((coeff s g).natDegree : ℝ) = φ s) {r : ℕ}
    (P : MvPolynomial (Fin r) (Polynomial R)⟦X⟧) (hP : P ≠ 0)
    (hPdeg : ∃ D, ∀ d n, (coeff n (P.coeff d)).natDegree ≤ D) :
    MvPolynomial.aeval
      (fun j : Fin r ↦ (derivative (R := Polynomial R))^[(j : ℕ)] g) P ≠ 0 := by
  classical
  intro h0
  obtain ⟨N, Q, hQ, hQc⟩ := MvPolynomial.exists_aeval_pow_mul_eq
    (X : (Polynomial R)⟦X⟧) (fun j : Fin r ↦ (j : ℕ)) P
  have hcoeff (j n : ℕ) : coeff n (X ^ j * (derivative (R := Polynomial R))^[j] g) =
      (((descPochhammer ℤ j).eval (n : ℤ) : ℤ) : Polynomial R) * coeff n g := by
    rw [descPochhammer_eval_eq_descFactorial, Int.cast_natCast, coeff_X_pow_mul']
    split_ifs with h
    · rw [coeff_iterate_derivative, Nat.sub_add_cancel h]
      congr 2
      rcases j.eq_zero_or_pos with rfl | hj
      · simp
      rw [← Nat.add_descFactorial_eq_ascFactorial, Nat.sub_add_cancel h]
    · rw [Nat.descFactorial_of_lt (not_le.1 h), Nat.cast_zero, zero_mul]
  have hJ (j : Fin r) : X ^ (j : ℕ) * (derivative (R := Polynomial R))^[(j : ℕ)] g =
      PowerSeries.mk fun n ↦
        (((descPochhammer ℤ (j : ℕ)).eval (n : ℤ) : ℤ) : Polynomial R) * coeff n g := by
    ext1 n
    rw [hcoeff, coeff_mk]
  refine aeval_mk_eval_mul_coeff_ne_zero_of_natDegree_growth hφ0 hφ hinc hle heq
    (p := fun j : Fin r ↦ descPochhammer ℤ (j : ℕ)) (fun j ↦ monic_descPochhammer ℤ _)
    (fun i j h ↦ Fin.val_injective (by simpa using h)) Q (fun h ↦ hP ?_) ?_ ?_
  · refine MvPolynomial.ext _ _ fun d ↦ ?_
    have h1 : X ^ (N - ∑ j : Fin r, (j : ℕ) * d j) * P.coeff d = 0 := by
      rw [← hQc, h]
      rfl
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ X_ne_zero)
  · obtain ⟨D, hD⟩ := hPdeg
    refine ⟨D, fun d n ↦ ?_⟩
    rw [hQc, coeff_X_pow_mul']
    split_ifs
    · exact hD _ _
    · simp
  · simp only [← hJ]
    rw [hQ, h0, mul_zero]

end PowerSeries
