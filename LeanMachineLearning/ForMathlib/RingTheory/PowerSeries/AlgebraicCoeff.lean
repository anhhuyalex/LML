/-
Copyright (c) 2026 Alex Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Nguyen
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Identities
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.RingTheory.Polynomial.Subring
public import Mathlib.Algebra.Polynomial.Eval.SMul

/-!
# Coefficients of series which are algebraic over power series

If `f` is a simple root of a polynomial `P` whose coefficients are power series over a subring `R`
of a field, then all the coefficients of `f` lie in `R` as soon as the first few do and the leading
coefficient of `P' (f)` is invertible in `R`. Over `ℚ` this gives: a series which is algebraic over
the series with finitely many denominator primes is itself such a series. This is Eisenstein's
theorem with the polynomials in `X` replaced by power series.

## Main results

* `Polynomial.exists_eval₂_eq_zero_and_derivative_eval₂_ne_zero`: a root is a simple root of a
  polynomial of minimal degree.
* `PowerSeries.coeff_mem_of_aeval_eq_zero`: the recursion over a subring.
* `PowerSeries.exists_padicNorm_coeff_le_one_of_eval_eq_zero`: the `p`-integrality over `ℚ`.

## References

* Jinzheng Li, Yuqi Li, Yidi Qi, Hao-Yu Sun, *Differential transcendence and non-holonomicity of the
  three-dimensional Ising model*, arXiv:2612.02396, Lemma E.3.
-/

public section

open Finset Polynomial PowerSeries

namespace Polynomial

/-- A root of a nonzero polynomial is a simple root of some polynomial: take one of minimal
degree. -/
theorem exists_eval₂_eq_zero_and_derivative_eval₂_ne_zero {A B : Type*} [CommRing A] [IsDomain A]
    [CharZero A] [CommSemiring B] (φ : A →+* B) (hφ : Function.Injective φ) {f : B}
    {P : Polynomial A} (hP : P ≠ 0) (h0 : P.eval₂ φ f = 0) :
    ∃ Q : Polynomial A, Q.eval₂ φ f = 0 ∧ Q.derivative.eval₂ φ f ≠ 0 := by
  classical
  have hex : ∃ d, ∃ Q : Polynomial A, Q ≠ 0 ∧ Q.eval₂ φ f = 0 ∧ Q.natDegree = d :=
    ⟨_, P, hP, h0, rfl⟩
  obtain ⟨Q, hQ, hQ0, hdeg⟩ := Nat.find_spec hex
  have hpos : Q.natDegree ≠ 0 := fun h ↦ by
    rw [eq_C_of_natDegree_eq_zero h, eval₂_C] at hQ0
    refine hQ ?_
    rw [eq_C_of_natDegree_eq_zero h, (map_eq_zero_iff φ hφ).1 hQ0, map_zero]
  refine ⟨Q, hQ0, fun h ↦ ?_⟩
  have hQ' : Q.derivative ≠ 0 := fun h' ↦ by
    have hc := congrArg (fun q ↦ q.coeff (Q.natDegree - 1)) h'
    rw [coeff_derivative, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hpos), coeff_zero,
      coeff_natDegree] at hc
    have hn : ((Q.natDegree - 1 : ℕ) + 1 : A) ≠ 0 := Nat.cast_add_one_ne_zero _
    exact mul_ne_zero (leadingCoeff_ne_zero.2 hQ) hn hc
  exact Nat.find_min hex (hdeg ▸ natDegree_derivative_lt hpos) ⟨_, hQ', h, rfl⟩

end Polynomial

namespace PowerSeries

/-- A power series has all its coefficients in the subring `R` iff it comes from `R⟦X⟧`. -/
theorem mem_range_map_subtype {K : Type*} [Ring K] (R : Subring K) {g : K⟦X⟧} :
    g ∈ (PowerSeries.map R.subtype).range ↔ ∀ n, coeff n g ∈ R := by
  constructor
  · rintro ⟨h, rfl⟩ n
    rw [coeff_map]
    exact (coeff n h).property
  · exact fun hg ↦ ⟨PowerSeries.toSubring g R hg, PowerSeries.map_toSubring g R hg⟩

/-- The coefficients of a simple root of a polynomial over `R⟦X⟧` lie in `R` once those up to the
order `r` of `P' (f)` do and the `r`-th coefficient of `P' (f)` is invertible in `R`. -/
theorem coeff_mem_of_aeval_eq_zero {K : Type*} [Field K] (R : Subring K) {f : K⟦X⟧}
    {Q : Polynomial K⟦X⟧} (hQ : ∀ i n, coeff n (Q.coeff i) ∈ R)
    (h0 : Q.eval f = 0) {r : ℕ} (hr : X ^ r ∣ Q.derivative.eval f)
    (hc0 : coeff r (Q.derivative.eval f) ≠ 0) (hc : (coeff r (Q.derivative.eval f))⁻¹ ∈ R)
    (hinit : ∀ n ≤ r, coeff n f ∈ R) (n : ℕ) : coeff n f ∈ R := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases le_or_gt n r with hn | hn
    · exact hinit n hn
    set g : K⟦X⟧ := (trunc n f : K⟦X⟧) with hg
    have hgR (m : ℕ) : coeff m g ∈ R := by
      rw [hg, Polynomial.coeff_coe, coeff_trunc]
      split_ifs with h
      exacts [ih m h, R.zero_mem]
    have hh : X ^ n ∣ f - g := by
      refine X_pow_dvd_iff.2 fun m hm ↦ ?_
      rw [map_sub, hg, Polynomial.coeff_coe, coeff_trunc, ite_eq_left hm, sub_self]
    obtain ⟨k, hk⟩ := Q.binom_expansion g (f - g)
    rw [add_sub_cancel, h0] at hk
    -- only the linear term sees the coefficient of degree `n`
    have hsq : coeff (n + r) (k * (f - g) ^ 2) = 0 := by
      refine X_pow_dvd_iff.1 (dvd_mul_of_dvd_right (pow_mul (X : K⟦X⟧) n 2 ▸
        pow_dvd_pow_of_dvd hh 2) k) _ (by lia)
    have hlin : coeff (n + r) (Q.derivative.eval g * (f - g)) =
        coeff r (Q.derivative.eval f) * coeff n f := by
      have hd : X ^ n ∣ Q.derivative.eval f - Q.derivative.eval g :=
        hh.trans (Polynomial.sub_dvd_eval_sub f g Q.derivative)
      have h1 : coeff (n + r) ((Q.derivative.eval f - Q.derivative.eval g) * (f - g)) = 0 :=
        X_pow_dvd_iff.1 (pow_add (X : K⟦X⟧) n n ▸ mul_dvd_mul hd hh) _ (by lia)
      rw [sub_mul, map_sub, sub_eq_zero] at h1
      obtain ⟨u, hu⟩ := hr
      obtain ⟨v, hv⟩ := hh
      have hcu : coeff r (Q.derivative.eval f) = constantCoeff u := by
        rw [hu, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
          coeff_zero_eq_constantCoeff_apply]
      have hcv : coeff n f = constantCoeff v := by
        have h := congrArg (coeff n) hv
        rw [map_sub, hg, Polynomial.coeff_coe, coeff_trunc, ite_eq_right (lt_irrefl n), sub_zero,
          coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
          coeff_zero_eq_constantCoeff_apply] at h
        exact h
      rw [← h1, hcu, hcv, hu, hv, mul_mul_mul_comm, ← pow_add, add_comm r, coeff_X_pow_mul',
        ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, map_mul]
    have h := congrArg (coeff (n + r)) hk
    rw [map_zero, map_add, map_add, hsq, add_zero, hlin] at h
    have hmem : coeff r (Q.derivative.eval f) * coeff n f ∈ R := by
      rw [eq_neg_of_add_eq_zero_right h.symm]
      refine R.neg_mem ((mem_range_map_subtype R).1 ?_ _)
      rw [eval_eq_sum_range]
      exact sum_mem fun i _ ↦ mul_mem ((mem_range_map_subtype R).2 (hQ i))
        (pow_mem ((mem_range_map_subtype R).2 hgR) _)
    simpa [hc0] using R.mul_mem hc hmem

/-- The rationals which are integral at `p` form a subring. -/
private lemma exists_subring_padicNorm_le_one (p : ℕ) [Fact p.Prime] :
    ∃ R : Subring ℚ, ∀ q : ℚ, q ∈ R ↔ padicNorm p q ≤ 1 := by
  refine ⟨(PadicInt.subring p).comap (Rat.castHom ℚ_[p]), fun q ↦ ?_⟩
  change ‖(q : ℚ_[p])‖ ≤ 1 ↔ _
  rw [Padic.eq_padicNorm]
  exact_mod_cast Iff.rfl

/-- The series which are integral at the primes not dividing `M` form a subring. -/
private lemma exists_subring_series_padicNorm_le_one (M : ℕ) :
    ∃ T : Subring ℚ⟦X⟧, ∀ g : ℚ⟦X⟧,
      g ∈ T ↔ ∀ p : ℕ, p.Prime → ¬p ∣ M → ∀ n, padicNorm p (coeff n g) ≤ 1 := by
  refine ⟨⨅ (p : ℕ) (hp : p.Prime) (_ : ¬p ∣ M),
    have : Fact p.Prime := ⟨hp⟩
    (PowerSeries.map ((PadicInt.subring p).comap (Rat.castHom ℚ_[p])).subtype).range, fun g ↦ ?_⟩
  simp only [Subring.mem_iInf]
  refine forall_congr' fun p ↦ forall_congr' fun hp ↦ forall_congr' fun _ ↦ ?_
  have : Fact p.Prime := ⟨hp⟩
  rw [mem_range_map_subtype]
  refine forall_congr' fun n ↦ ?_
  change ‖((coeff n g : ℚ) : ℚ_[p])‖ ≤ 1 ↔ _
  rw [Padic.eq_padicNorm]
  exact_mod_cast Iff.rfl

/-- **A root of a polynomial over series with finitely many denominator primes has finitely many
denominator primes** (Li–Li–Qi–Sun, Lemma E.3, for power series): if the coefficients of `P ≠ 0`
are `p`-integral for every prime `p` not dividing `M`, then those of a root `f` are `p`-integral for
every prime `p` not dividing some `N ≠ 0`. -/
theorem exists_padicNorm_coeff_le_one_of_eval_eq_zero {f : ℚ⟦X⟧} {P : Polynomial ℚ⟦X⟧} {M : ℕ}
    (hM : M ≠ 0)
    (hPM : ∀ p : ℕ, p.Prime → ¬p ∣ M → ∀ i n, padicNorm p (coeff n (P.coeff i)) ≤ 1)
    (hP : P ≠ 0) (h0 : P.eval f = 0) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ n, padicNorm p (coeff n f) ≤ 1 := by
  obtain ⟨T, hT⟩ := exists_subring_series_padicNorm_le_one M
  have hPT : (↑P.coeffs : Set ℚ⟦X⟧) ⊆ T := fun a ha ↦ by
    obtain ⟨i, -, rfl⟩ := mem_coeffs_iff.1 ha
    exact (hT _).2 fun p hp hpM n ↦ hPM p hp hpM i n
  have hmap : (P.toSubring T hPT).map T.subtype = P := Polynomial.map_toSubring P T hPT
  have hP' : P.toSubring T hPT ≠ 0 := fun h ↦ by
    rw [h, Polynomial.map_zero] at hmap
    exact hP hmap.symm
  have h0' : (P.toSubring T hPT).eval₂ T.subtype f = 0 := by rw [← eval_map, hmap, h0]
  obtain ⟨Q, hQ0, hD⟩ := exists_eval₂_eq_zero_and_derivative_eval₂_ne_zero T.subtype
    Subtype.val_injective hP' h0'
  have hDR : (Q.map T.subtype).derivative.eval f = Q.derivative.eval₂ T.subtype f := by
    rw [derivative_map, eval_map]
  set r := (Q.derivative.eval₂ T.subtype f).order.toNat with hr
  set c := coeff r (Q.derivative.eval₂ T.subtype f) with hc
  have hc0 : c ≠ 0 := coeff_order hD
  set N := M * ((∏ n ∈ range (r + 1), (coeff n f).den) * c.num.natAbs) with hN
  have hN0 : N ≠ 0 := mul_ne_zero hM (mul_ne_zero (prod_ne_zero_iff.2 fun n _ ↦ Rat.den_ne_zero _)
    (Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hc0)))
  refine ⟨N, hN0, fun p hp hpN n ↦ ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have hpM : ¬p ∣ M := fun h ↦ hpN (hN ▸ dvd_mul_of_dvd_left h _)
  obtain ⟨R, hmem⟩ := exists_subring_padicNorm_le_one p
  have hden (q : ℚ) (h : ¬p ∣ q.den) : q ∈ R := by
    rw [hmem, ← Rat.num_div_den q, padicNorm.div, (padicNorm.nat_eq_one_iff _).2 h, div_one]
    exact padicNorm.of_int _
  refine (hmem _).1 (coeff_mem_of_aeval_eq_zero R (Q := Q.map T.subtype) (fun i m ↦ ?_)
    (by rwa [eval_map]) (r := r) (hDR ▸ hr ▸ X_pow_order_dvd) (hDR ▸ hc0) ?_
    (fun m hm ↦ hden _ fun h ↦ hpN ?_) n)
  · rw [Polynomial.coeff_map, hmem]
    exact (hT _).1 (Q.coeff i).property p hp hpM m
  · rw [hDR, ← hc, hmem]
    have hnum : ¬(p : ℤ) ∣ c.num := fun h ↦
      hpN (hN ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Int.natCast_dvd.1 h) _) _)
    rw [← Rat.num_div_den c, inv_div, padicNorm.div, (padicNorm.int_eq_one_iff _).2 hnum, div_one]
    exact padicNorm.of_nat _
  · rw [hN]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (h.trans (dvd_prod_of_mem
      (fun n ↦ (coeff n f).den) (mem_range.2 (Nat.lt_succ_of_le hm)))) _) _

end PowerSeries

namespace LaurentSeries

open PowerSeries HahnSeries
open scoped LaurentSeries

/-- The Laurent series over `ℚ` whose denominators involve finitely many primes: the field `A` of
Li–Li–Qi–Sun, as a subring. -/
def finitelyManyDenominators : Subring ℚ⸨X⸩ where
  carrier := {a | ∃ m M : ℕ, M ≠ 0 ∧ ∃ g : ℚ⟦X⟧,
    (∀ p : ℕ, p.Prime → ¬p ∣ M → ∀ n, padicNorm p (PowerSeries.coeff n g) ≤ 1) ∧
      ofPowerSeries ℤ ℚ (PowerSeries.X ^ m) * a = ofPowerSeries ℤ ℚ g}
  zero_mem' := ⟨0, 1, one_ne_zero, 0, fun p _ _ n ↦ by simp, by simp⟩
  one_mem' := ⟨0, 1, one_ne_zero, 1, fun p _ _ n ↦ by
    rw [PowerSeries.coeff_one]
    split_ifs <;> simp, by simp⟩
  neg_mem' := fun ⟨m, M, hM, g, hg, h⟩ ↦
    ⟨m, M, hM, -g, fun p hp hpM n ↦ by simpa using hg p hp hpM n, by rw [mul_neg, h, map_neg]⟩
  add_mem' := by
    rintro a b ⟨m, M, hM, g, hg, ha⟩ ⟨m', M', hM', g', hg', hb⟩
    obtain ⟨T, hT⟩ := exists_subring_series_padicNorm_le_one (M * M')
    have h : g ∈ T := (hT g).2 fun p hp hpM ↦ hg p hp fun h ↦ hpM (dvd_mul_of_dvd_left h _)
    have h' : g' ∈ T := (hT g').2 fun p hp hpM ↦ hg' p hp fun h ↦ hpM (dvd_mul_of_dvd_right h _)
    have hX : (PowerSeries.X : ℚ⟦X⟧) ∈ T := (hT _).2 fun p _ _ n ↦ by
      rw [PowerSeries.coeff_X]
      split_ifs <;> simp
    refine ⟨m + m', M * M', mul_ne_zero hM hM', PowerSeries.X ^ m' * g + PowerSeries.X ^ m * g',
      (hT _).1 (add_mem (mul_mem (pow_mem hX _) h) (mul_mem (pow_mem hX _) h')), ?_⟩
    rw [map_add, map_mul, map_mul, ← ha, ← hb, pow_add, map_mul]
    ring
  mul_mem' := by
    rintro a b ⟨m, M, hM, g, hg, ha⟩ ⟨m', M', hM', g', hg', hb⟩
    obtain ⟨T, hT⟩ := exists_subring_series_padicNorm_le_one (M * M')
    have h : g ∈ T := (hT g).2 fun p hp hpM ↦ hg p hp fun h ↦ hpM (dvd_mul_of_dvd_left h _)
    have h' : g' ∈ T := (hT g').2 fun p hp hpM ↦ hg' p hp fun h ↦ hpM (dvd_mul_of_dvd_right h _)
    refine ⟨m + m', M * M', mul_ne_zero hM hM', g * g', (hT _).1 (mul_mem h h'), ?_⟩
    rw [map_mul, ← ha, ← hb, pow_add, map_mul]
    ring

theorem C_mem_finitelyManyDenominators (c : ℚ) :
    HahnSeries.C c ∈ finitelyManyDenominators := by
  refine ⟨0, c.den, c.den_ne_zero, PowerSeries.C c, fun p hp hpc n ↦ ?_, by simp⟩
  have : Fact p.Prime := ⟨hp⟩
  rw [PowerSeries.coeff_C]
  split_ifs
  · rw [← Rat.num_div_den c, padicNorm.div, (padicNorm.nat_eq_one_iff _).2 hpc, div_one]
    exact padicNorm.of_int _
  · simp

/-- A polynomial over `finitelyManyDenominators` with a power series root gives a polynomial over
power series with finitely many denominator primes, by clearing the powers of `X`. -/
theorem exists_eval_eq_zero_of_coeff_mem_finitelyManyDenominators {f : ℚ⟦X⟧}
    {Q : Polynomial ℚ⸨X⸩} (hQ : Q ≠ 0) (hQA : ∀ i, Q.coeff i ∈ finitelyManyDenominators)
    (h0 : Q.eval (ofPowerSeries ℤ ℚ f) = 0) :
    ∃ P : Polynomial ℚ⟦X⟧, ∃ M : ℕ, M ≠ 0 ∧
      (∀ p : ℕ, p.Prime → ¬p ∣ M → ∀ i n, padicNorm p (PowerSeries.coeff n (P.coeff i)) ≤ 1) ∧
        P ≠ 0 ∧ P.eval f = 0 := by
  choose m M hM g hg h using hQA
  set s := range (Q.natDegree + 1) with hs
  set d := ∑ i ∈ s, m i with hd
  set P : Polynomial ℚ⟦X⟧ :=
    ∑ i ∈ s, Polynomial.monomial i (PowerSeries.X ^ (d - m i) * g i) with hP
  have hmap : P.map (ofPowerSeries ℤ ℚ) =
      Polynomial.C (ofPowerSeries ℤ ℚ (PowerSeries.X ^ d)) * Q := by
    conv_rhs => rw [Q.as_sum_range' (Q.natDegree + 1) (Nat.lt_succ_self _)]
    rw [hP, Polynomial.map_sum, mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    have hle : m i ≤ d := hd ▸ single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
    rw [Polynomial.map_monomial, Polynomial.C_mul_monomial, map_mul, ← h i, ← mul_assoc, ← map_mul,
      ← pow_add, Nat.sub_add_cancel hle]
  have hN : ∏ i ∈ s, M i ≠ 0 := prod_ne_zero_iff.2 fun i _ ↦ hM i
  refine ⟨P, _, hN, fun p hp hpM i n ↦ ?_, fun h ↦ ?_, ?_⟩
  · obtain ⟨T, hT⟩ := exists_subring_series_padicNorm_le_one (∏ i ∈ s, M i)
    have hX : (PowerSeries.X : ℚ⟦X⟧) ∈ T := (hT _).2 fun p _ _ n ↦ by
      rw [PowerSeries.coeff_X]
      split_ifs <;> simp
    refine (hT (P.coeff i)).1 ?_ p hp hpM n
    rw [hP, Polynomial.finsetSum_coeff]
    refine sum_mem fun j hj ↦ ?_
    change Finsupp.single j (PowerSeries.X ^ (d - m j) * g j) i ∈ T
    rw [Finsupp.single_apply]
    split_ifs
    · exact mul_mem (pow_mem hX _) ((hT _).2 fun p hp hpN ↦ hg j p hp fun h ↦
        hpN (h.trans (dvd_prod_of_mem M hj)))
    · exact zero_mem _
  · rw [h, Polynomial.map_zero] at hmap
    refine mul_ne_zero (Polynomial.C_ne_zero.2 ?_) hQ hmap.symm
    exact (map_ne_zero_iff _ ofPowerSeries_injective).2 (pow_ne_zero _ PowerSeries.X_ne_zero)
  · refine (ofPowerSeries_injective (Γ := ℤ) (R := ℚ)) ?_
    rw [map_zero, ← Polynomial.eval_map_apply, hmap, Polynomial.eval_mul, h0, mul_zero]

end LaurentSeries
