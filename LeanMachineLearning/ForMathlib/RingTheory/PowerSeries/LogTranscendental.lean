/-
Copyright (c) 2026 Alex Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.RingTheory.PowerSeries.AdjoinTranscendental
public import LeanMachineLearning.ForMathlib.RingTheory.PowerSeries.AlgebraicCoeff
public import LeanMachineLearning.ForMathlib.RingTheory.PowerSeries.ConstantExtension
public import Mathlib.NumberTheory.Padics.PadicNorm
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Log
public import TauCeti.RingTheory.PowerSeries.Eisenstein
public import TauCeti.RingTheory.PowerSeries.Frobenius.Basis
public import TauCeti.RingTheory.PowerSeries.Log.Basic

/-!
# Logarithms of integer power series are transcendental

If `g ≠ 1` is a power series with integer coefficients and constant coefficient one, then its
logarithm is transcendental over the series with finitely many denominator
primes: modulo a large prime `p` the series `g ^ p` is
`g (X ^ p)`, so `p (log g) - (log g) (X ^ p)` has coefficients divisible by `p`, which is
impossible for the `p`-integral coefficients of an algebraic series.

## Main results

Here `f` is any series with `f 0 = 0` and `g' = g * f'`.

* `PowerSeries.transcendental_finitelyManyDenominators_of_derivative_eq_mul`: `f` is transcendental
  over the series with finitely many denominator primes.
* `PowerSeries.trdeg_adjoin_insert_of_derivative_eq_mul`: adjoining `f` to such series raises the
  transcendence degree by one.
* `PowerSeries.eval_ne_zero_of_coeff_mem_compositum`: the same over the compositum with any field of
  constants, with Laurent series.
* `PowerSeries.transcendental_of_derivative_eq_mul`: `f` is transcendental over `ℚ(X)`.

## References

* Jinzheng Li, Yuqi Li, Yidi Qi, Hao-Yu Sun, *Differential transcendence and non-holonomicity of the
  three-dimensional Ising model*, arXiv:2612.02396, Lemmas E.3 and E.4.
-/

public section

open Finset PowerSeries TauCeti
open scoped LaurentSeries RatFunc

namespace PowerSeries

/-- The first nonzero coefficient of `g - 1` is the coefficient of `log g` in that degree. -/
private lemma coeff_eq_of_derivative_eq_mul {G f : ℚ⟦X⟧} {l : ℕ} (hl : l ≠ 0)
    (hG : X ^ l ∣ G - 1) (hf : derivative (R := ℚ) G = G * derivative (R := ℚ) f) :
    coeff l f = coeff l G := by
  have hG0 : constantCoeff G = 1 := by
    have h := X_pow_dvd_iff.1 hG 0 (Nat.pos_of_ne_zero hl)
    rwa [map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_one,
      sub_eq_zero] at h
  have hd : X ^ (l - 1) ∣ derivative (R := ℚ) G := by
    refine X_pow_dvd_iff.2 fun k hk ↦ ?_
    have h := X_pow_dvd_iff.1 hG (k + 1) (by lia)
    rw [map_sub, coeff_one, ite_eq_right k.succ_ne_zero, sub_zero] at h
    rw [coeff_derivative, h, zero_mul]
  have hdf : X ^ (l - 1) ∣ derivative (R := ℚ) f :=
    (isUnit_iff_constantCoeff.2 (hG0 ▸ isUnit_one)).dvd_mul_left.1 (hf ▸ hd)
  have h0 : coeff (l - 1) ((G - 1) * derivative (R := ℚ) f) = 0 :=
    X_pow_dvd_iff.1 (pow_add (X : ℚ⟦X⟧) l (l - 1) ▸ mul_dvd_mul hG hdf) _ (by lia)
  rw [sub_mul, one_mul, ← hf, map_sub, sub_eq_zero, coeff_derivative, coeff_derivative,
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hl)] at h0
  exact (mul_right_cancel₀ (by exact_mod_cast (by lia : l - 1 + 1 ≠ 0)) h0).symm

/-- Modulo a prime, `g ^ p` is `g (X ^ p)` up to a unit `1 + p B`. -/
private lemma exists_pow_eq_expand_mul {g : ℤ⟦X⟧} (hg : constantCoeff g = 1) {p : ℕ}
    (hp : p.Prime) :
    ∃ B : ℤ⟦X⟧, constantCoeff B = 0 ∧ g ^ p = expand p hp.ne_zero g * (1 + C (p : ℤ) * B) := by
  have : Fact p.Prime := ⟨hp⟩
  have hF (r : ℤ) : (p : ℤ) ∣ r ^ p - r := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [ZMod.pow_card]
  obtain ⟨D, hD⟩ : (p : ℤ⟦X⟧) ∣ g ^ p - expand p hp.ne_zero g := by
    have h := dvd_add (natCast_dvd_pow_sub_frobeniusSubst p hF g)
      (natCast_dvd_frobeniusSubst_sub_expand (p := p) g)
    rwa [sub_add_sub_cancel] at h
  have hE : constantCoeff (expand p hp.ne_zero g) = 1 := by rw [constantCoeff_expand, hg]
  have hD0 : constantCoeff D = 0 := by
    have h := congrArg (constantCoeff (R := ℤ)) hD
    rw [map_sub, map_pow, hg, hE, one_pow, sub_self, map_mul, map_natCast] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (Nat.cast_ne_zero.2 hp.ne_zero)
  refine ⟨D * invOfUnit (expand p hp.ne_zero g) 1, by rw [map_mul, hD0, zero_mul], ?_⟩
  have hinv : expand p hp.ne_zero g * invOfUnit (expand p hp.ne_zero g) 1 = 1 :=
    mul_invOfUnit _ _ (by rw [hE, Units.val_one])
  rw [map_natCast]
  linear_combination hD - (p : ℤ⟦X⟧) * D * hinv

/-- The logarithm of `1 + p B` has coefficients of `p`-adic norm at most `1 / p`. -/
private lemma padicNorm_coeff_logOf_le {p : ℕ} [Fact p.Prime] {B : ℤ⟦X⟧}
    (hB : constantCoeff B = 0) (n : ℕ) :
    padicNorm p (coeff n (logOf (1 + C (p : ℚ) * map (Int.castRingHom ℚ) B))) ≤ (p : ℚ)⁻¹ := by
  have hp := (Fact.out : p.Prime)
  set a : ℚ⟦X⟧ := C (p : ℚ) * map (Int.castRingHom ℚ) B with ha
  have ha0 : constantCoeff a = 0 := by
    rw [ha, map_mul, ← coeff_zero_eq_constantCoeff_apply (map _ B), coeff_map,
      coeff_zero_eq_constantCoeff_apply, hB, map_zero, mul_zero]
  rw [logOf_eq, add_sub_cancel_left, coeff_subst' (HasSubst.of_constantCoeff_zero' ha0),
    finsum_eq_sum_of_support_subset (s := range (n + 1)) _ fun j hj ↦ ?_]
  swap
  · rw [coe_range, Set.mem_Iio, Nat.lt_succ_iff]
    by_contra h
    refine hj ?_
    dsimp only
    rw [X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd (X_dvd_iff.2 ha0) j) n (not_le.1 h), smul_zero]
  refine padicNorm.sum_le' (fun j _ ↦ ?_) (by positivity)
  rcases eq_or_ne j 0 with rfl | hj
  · rw [coeff_log, ite_eq_left rfl, zero_smul, padicNorm.zero]
    positivity
  have hterm : coeff j (log ℚ) • coeff n (a ^ j) =
      (-1) ^ (j + 1) * ((p : ℚ) ^ j / j) * (coeff n (B ^ j) : ℤ) := by
    rw [coeff_log, ite_eq_right hj, ha, mul_pow, ← map_pow (C (R := ℚ)), coeff_C_mul,
      ← map_pow (map (Int.castRingHom ℚ)), coeff_map, smul_eq_mul]
    simp only [eq_intCast, map_div₀, map_pow, map_neg, map_one, map_natCast]
    ring
  have hsign : padicNorm p ((-1) ^ (j + 1)) = 1 := by
    rcases neg_one_pow_eq_or ℚ (j + 1) with h | h <;> simp [h]
  rw [hterm, padicNorm.mul, padicNorm.mul, hsign, one_mul]
  refine (mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_int _)).trans ?_
  have hv : multiplicity p j + 1 ≤ j :=
    (Nat.lt_pow_self hp.one_lt).trans_le
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hj) (pow_multiplicity_dvd p j))
  have hval : padicValRat p ((p : ℚ) ^ j / j) = j - multiplicity p j := by
    rw [padicValRat.div (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)) (Nat.cast_ne_zero.2 hj),
      padicValRat.pow (p : ℚ), padicValRat.self hp.one_lt, mul_one,
      padicValRat.of_nat]
  rw [padicNorm.eq_zpow_of_ne_zero (div_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero))
    (Nat.cast_ne_zero.2 hj)), hval, ← zpow_neg_one]
  exact zpow_le_zpow_right₀ (by exact_mod_cast hp.one_lt.le) (by lia)

/-- `p f - f (X ^ p)` is the logarithm of the unit `U` in `g ^ p = g (X ^ p) U`. -/
private lemma natCast_mul_sub_expand_eq_logOf {G f U : ℚ⟦X⟧} {p : ℕ} (hp : p ≠ 0)
    (hG : constantCoeff G = 1) (hf0 : constantCoeff f = 0)
    (hf : derivative (R := ℚ) G = G * derivative (R := ℚ) f) (hU0 : constantCoeff U = 1)
    (hU : G ^ p = expand p hp G * U) : C (p : ℚ) * f - expand p hp f = logOf U := by
  refine derivative.ext ?_ (by
    rw [map_sub, map_mul, hf0, mul_zero, constantCoeff_expand, hf0, sub_zero,
      constantCoeff_logOf hU0])
  have hexp (a : ℚ⟦X⟧) : derivative (R := ℚ) (expand p hp a) =
      expand p hp (derivative (R := ℚ) a) * derivative (R := ℚ) (X ^ p) := by
    rw [expand_apply, derivative_subst (HasSubst.X_pow hp), ← expand_apply p hp]
  have hE : expand p hp G ≠ 0 := fun h ↦ by
    simpa [constantCoeff_expand, hG] using congrArg (constantCoeff (R := ℚ)) h
  have hpow : derivative (R := ℚ) (G ^ p) = G ^ p * (C (p : ℚ) * derivative (R := ℚ) f) := by
    rw [derivative_pow, hf, map_natCast, ← pow_sub_one_mul hp G]
    ring
  have hUu : IsUnit U := isUnit_iff_constantCoeff.2 (hU0 ▸ isUnit_one)
  refine hUu.mul_right_cancel ?_
  have h := logDeriv_mul U hU0
  rw [logDeriv_def] at h
  rw [h, map_sub, ← smul_eq_C_mul, (derivative (R := ℚ)).map_smul, smul_eq_C_mul]
  rw [hU, (derivative (R := ℚ)).leibniz, smul_eq_mul, smul_eq_mul, hexp G, hf, map_mul] at hpow
  have hfe := hexp f
  refine mul_left_cancel₀ hE ?_
  rw [hfe]
  linear_combination -hpow

/-- The logarithm of an integer power series other than `1` does not have `p`-integral
coefficients at all large primes `p`. -/
theorem not_exists_padicNorm_coeff_le_one_of_derivative_eq_mul {g : ℤ⟦X⟧}
    (hg0 : constantCoeff g = 1) (hg1 : g ≠ 1) {f : ℚ⟦X⟧} (hf0 : constantCoeff f = 0)
    (hf : derivative (R := ℚ) (map (Int.castRingHom ℚ) g) =
      map (Int.castRingHom ℚ) g * derivative (R := ℚ) f) :
    ¬∃ N : ℕ, N ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ n, padicNorm p (coeff n f) ≤ 1 := by
  rintro ⟨N, hN, hint⟩
  set φ := Int.castRingHom ℚ
  -- the first nonzero coefficient of `g - 1`
  have hne : g - 1 ≠ 0 := sub_ne_zero.2 hg1
  set l := (g - 1).order.toNat with hl
  have hcl : coeff l (g - 1) ≠ 0 := coeff_order hne
  have hl0 : l ≠ 0 := fun h ↦ hcl (by
    rw [h, coeff_zero_eq_constantCoeff_apply, map_sub, hg0, map_one, sub_self])
  have hgl : coeff l g ≠ 0 := by rwa [map_sub, coeff_one, ite_eq_right hl0, sub_zero] at hcl
  have hfl : coeff l f = ((coeff l g : ℤ) : ℚ) := by
    have hdvd : (X : ℤ⟦X⟧) ^ l ∣ g - 1 := X_pow_order_dvd
    have h := map_dvd (map φ) hdvd
    rw [map_pow, map_X, map_sub, map_one] at h
    rw [coeff_eq_of_derivative_eq_mul hl0 h hf, coeff_map, eq_intCast]
  -- a large prime
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N + (coeff l g).natAbs + 1)
  have : Fact p.Prime := ⟨hp⟩
  have hndvd : ¬p ∣ N := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hN) (by lia)
  obtain ⟨B, hB, hpow⟩ := exists_pow_eq_expand_mul hg0 hp
  have hlog : C (p : ℚ) * f - expand p hp.ne_zero f = logOf (1 + C (p : ℚ) * map φ B) := by
    refine natCast_mul_sub_expand_eq_logOf hp.ne_zero ?_ hf0 hf ?_ ?_
    · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hg0,
        map_one]
    · rw [map_add, map_one, map_mul, ← coeff_zero_eq_constantCoeff_apply (map _ B), coeff_map,
        coeff_zero_eq_constantCoeff_apply, hB, map_zero, mul_zero, add_zero]
    · rw [← map_pow, hpow, map_mul, map_expand, map_add, map_one, map_mul, map_C, map_natCast]
  have hc : padicNorm p ((coeff l g : ℤ) : ℚ) = 1 := by
    refine (padicNorm.int_eq_one_iff _).2 fun h ↦ hgl (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h ?_)
    rw [Int.natAbs_natCast]
    lia
  have h := congrArg (coeff (p * l)) hlog
  rw [map_sub, coeff_C_mul, coeff_expand_mul, hfl] at h
  have hlt : (p : ℚ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  refine (lt_irrefl (1 : ℚ)) (lt_of_le_of_lt ?_ hlt)
  rw [← hc, show ((coeff l g : ℤ) : ℚ) = (p : ℚ) * coeff (p * l) f -
    coeff (p * l) (logOf (1 + C (p : ℚ) * map φ B)) by linear_combination -h]
  refine padicNorm.sub.trans (max_le ?_ (padicNorm_coeff_logOf_le hB _))
  rw [padicNorm.mul, padicNorm.padicNorm_p_of_prime]
  exact mul_le_of_le_one_right (by positivity) (hint p hp hndvd _)

/-- **The logarithm of an integer power series other than `1` is transcendental over the series with
finitely many denominator primes** (Li–Li–Qi–Sun, Lemmas E.3 and E.4). -/
theorem transcendental_finitelyManyDenominators_of_derivative_eq_mul {g : ℤ⟦X⟧}
    (hg0 : constantCoeff g = 1) (hg1 : g ≠ 1) {f : ℚ⟦X⟧} (hf0 : constantCoeff f = 0)
    (hf : derivative (R := ℚ) (map (Int.castRingHom ℚ) g) =
      map (Int.castRingHom ℚ) g * derivative (R := ℚ) f) :
    Transcendental finitelyManyDenominators f := fun h ↦
  not_exists_padicNorm_coeff_le_one_of_derivative_eq_mul hg0 hg1 hf0 hf
    (mem_finitelyManyDenominators.1 (mem_finitelyManyDenominators_of_isAlgebraic h))

/-- The derivatives of the logarithm of an integer series have finitely many denominator primes:
they are integer series. -/
theorem iterate_derivative_mem_finitelyManyDenominators_of_derivative_eq_mul {g : ℤ⟦X⟧}
    (hg0 : constantCoeff g = 1) {f : ℚ⟦X⟧}
    (hf : derivative (R := ℚ) (map (Int.castRingHom ℚ) g) =
      map (Int.castRingHom ℚ) g * derivative (R := ℚ) f) (n : ℕ) :
    (derivative (R := ℚ))^[n + 1] f ∈ finitelyManyDenominators := by
  induction n with
  | zero =>
    have hint (a : ℤ⟦X⟧) : map (Int.castRingHom ℚ) a ∈ finitelyManyDenominators :=
      mem_finitelyManyDenominators.2 ⟨1, one_ne_zero, fun p hp _ m ↦ by
        have : Fact p.Prime := ⟨hp⟩
        rw [coeff_map]
        exact padicNorm.of_int _⟩
    have hinv : g * invOfUnit g 1 = 1 := mul_invOfUnit _ _ (by rw [hg0, Units.val_one])
    have h : derivative (R := ℚ) f = derivative (R := ℚ) (map (Int.castRingHom ℚ) g) *
        map (Int.castRingHom ℚ) (invOfUnit g 1) := by
      rw [hf, mul_right_comm, ← map_mul, hinv, map_one, one_mul]
    rw [zero_add, Function.iterate_one, h]
    exact mul_mem (derivative_mem_finitelyManyDenominators (hint _)) (hint _)
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact derivative_mem_finitelyManyDenominators ih

/-- **Adjoining the logarithm raises the transcendence degree by one** (Li–Li–Qi–Sun, the second
half of the proof of Theorem 4.4): over `ℚ[X]`, and over any set `s` of series with finitely many
denominator primes, such as derivatives of the logarithm. -/
theorem trdeg_adjoin_insert_of_derivative_eq_mul {g : ℤ⟦X⟧} (hg0 : constantCoeff g = 1)
    (hg1 : g ≠ 1) {f : ℚ⟦X⟧} (hf0 : constantCoeff f = 0)
    (hf : derivative (R := ℚ) (map (Int.castRingHom ℚ) g) =
      map (Int.castRingHom ℚ) g * derivative (R := ℚ) f)
    {s : Set ℚ⟦X⟧} (hs : s ⊆ finitelyManyDenominators) :
    Algebra.trdeg (Polynomial ℚ) (Algebra.adjoin (Polynomial ℚ) (insert f s)) =
      Algebra.trdeg (Polynomial ℚ) (Algebra.adjoin (Polynomial ℚ) s) + 1 := by
  have : FaithfulSMul (Polynomial ℚ) ℚ⟦X⟧ :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (Polynomial.coe_injective ℚ)
  refine Algebra.trdeg_adjoin_insert fun ⟨P, hP, h0⟩ ↦ ?_
  have hle (a : Algebra.adjoin (Polynomial ℚ) s) : (a : ℚ⟦X⟧) ∈ finitelyManyDenominators := by
    obtain ⟨a, ha⟩ := a
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact hs hx
    | algebraMap q => exact coe_mem_finitelyManyDenominators q
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  let ι : Algebra.adjoin (Polynomial ℚ) s →+* finitelyManyDenominators :=
    (Algebra.adjoin (Polynomial ℚ) s).val.toRingHom.codRestrict _ hle
  have hι : Function.Injective ι := fun a b h ↦ Subtype.ext (congrArg Subtype.val h :)
  refine transcendental_finitelyManyDenominators_of_derivative_eq_mul hg0 hg1 hf0 hf
    ⟨P.map ι, (Polynomial.map_ne_zero_iff hι).2 hP, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact h0

/-- **The logarithm of an integer power series other than `1` is transcendental over the
compositum** of any field of constants `K` and the Laurent series with finitely many denominator
primes
(Li–Li–Qi–Sun, Lemma E.4). -/
theorem eval_ne_zero_of_coeff_mem_compositum {g : ℤ⟦X⟧} (hg0 : constantCoeff g = 1) (hg1 : g ≠ 1)
    {f : ℚ⟦X⟧} (hf0 : constantCoeff f = 0)
    (hf : derivative (R := ℚ) (map (Int.castRingHom ℚ) g) =
      map (Int.castRingHom ℚ) g * derivative (R := ℚ) f)
    {K : Type*} [Field K] [Algebra ℚ K] {P : Polynomial K⸨X⸩} (hP : P ≠ 0)
    (hPK : ∀ i, P.coeff i ∈ Subfield.closure (Set.range (HahnSeries.C : K →+* K⸨X⸩) ∪
      HahnSeries.mapRingHom (algebraMap ℚ K) '' LaurentSeries.finitelyManyDenominators)) :
    P.eval (HahnSeries.mapRingHom (algebraMap ℚ K) (f : ℚ⸨X⸩)) ≠ 0 := fun h ↦ by
  obtain ⟨Q, hQ, hQA, hQ0⟩ := LaurentSeries.exists_eval_eq_zero_of_coeff_mem_closure
    LaurentSeries.C_mem_finitelyManyDenominators hP hPK h
  exact transcendental_finitelyManyDenominators_of_derivative_eq_mul hg0 hg1 hf0 hf
    (LaurentSeries.isAlgebraic_of_coeff_mem_finitelyManyDenominators hQ hQA hQ0)

/-- **The logarithm of an integer power series other than `1` is transcendental** over `ℚ(X)`
(Li–Li–Qi–Sun, Lemma E.4). -/
theorem transcendental_of_derivative_eq_mul {g : ℤ⟦X⟧} (hg0 : constantCoeff g = 1) (hg1 : g ≠ 1)
    {f : ℚ⟦X⟧} (hf0 : constantCoeff f = 0)
    (hf : derivative (R := ℚ) (map (Int.castRingHom ℚ) g) =
      map (Int.castRingHom ℚ) g * derivative (R := ℚ) f) :
    Transcendental ℚ⟮X⟯ (f : ℚ⸨X⸩) := by
  intro halg
  obtain ⟨M, hM, hmem⟩ := exists_pos_nat_sub_C_mem_scaledIntegralSeries halg
  rw [hf0, map_zero, sub_zero, mem_scaledIntegralSeries_iff] at hmem
  refine not_exists_padicNorm_coeff_le_one_of_derivative_eq_mul hg0 hg1 hf0 hf
    ⟨M, hM.ne', fun p hp hpM n ↦ ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨y, hy⟩ := hmem n
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral ℤ (y : ℚ) from y.property)
  have h : (M : ℚ) ^ n * coeff n f = (z : ℚ) := hy.symm.trans hz.symm
  have h' := congrArg (padicNorm p) h
  rw [padicNorm.mul, IsAbsoluteValue.abv_pow (padicNorm p), (padicNorm.nat_eq_one_iff M).2 hpM,
    one_pow, one_mul] at h'
  exact h' ▸ padicNorm.of_int z

end PowerSeries
