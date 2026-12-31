/-
Copyright (c) 2026 Alex Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Nguyen
-/
module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Identities of power series up to a given order

## Main results

* `PowerSeries.X_pow_dvd_sub_of_derivative_eq_mul`: solutions of `f' = f a` and `g' = g b` with
  the same constant term agree up to order `N` if `a` and `b` agree up to order `N - 1`.
* `PowerSeries.X_pow_dvd_sub_of_pow`: an `m`-th root with constant term `1` is unique up to any
  order when `m` is a unit.
* `PowerSeries.exists_X_pow_dvd_map_sub_of_pow`: a series whose `m`-th and `m'`-th powers have
  coefficients in a subring, for coprime `m` and `m'`, has coefficients in it.
* `PowerSeries.exists_sq_eq_of_derivative_eq_zero`: over `F₂` a series of derivative zero is a
  square, and `PowerSeries.X_pow_dvd_sub_of_sq`: square roots preserve half the order.
-/

public section

namespace PowerSeries

variable {R : Type*} [CommRing R]

/-- Logarithmic derivatives which agree up to order `N` give series which agree up to order `N`. -/
theorem X_pow_dvd_sub_of_derivative_eq_mul [IsAddTorsionFree R] {f g a b : R⟦X⟧} {N : ℕ}
    (h0 : constantCoeff f = constantCoeff g) (hf : derivative (R := R) f = f * a)
    (hg : derivative (R := R) g = g * b) (hab : ∀ k, k + 1 < N → coeff k a = coeff k b) :
    X ^ N ∣ f - g := by
  rw [X_pow_dvd_iff]
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    cases k with
    | zero => simp [h0]
    | succ k =>
      have h : coeff (k + 1) f * (k + 1) = coeff (k + 1) g * (k + 1) := by
        rw [← coeff_derivative, ← coeff_derivative, hf, hg, coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [Finset.mem_antidiagonal] at hp
        have h1 := ih p.1 (by lia) (by lia)
        rw [map_sub, sub_eq_zero] at h1
        rw [h1, hab p.2 (by lia)]
      rw [map_sub, sub_eq_zero]
      refine ((AddCommute.all _ _).nsmul_right_inj k.succ_ne_zero).1 ?_
      simpa [nsmul_eq_mul, mul_comm] using h

/-- Roots of unit order are unique up to any order. -/
theorem X_pow_dvd_sub_of_pow {f g : R⟦X⟧} {m N : ℕ} (hm : IsUnit (m : R))
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) (h : X ^ N ∣ f ^ m - g ^ m) :
    X ^ N ∣ f - g := by
  have hu : IsUnit (∑ i ∈ Finset.range m, f ^ i * g ^ (m - 1 - i)) := by
    rw [isUnit_iff_constantCoeff]
    simpa [hf, hg] using hm
  rw [← geom_sum₂_mul] at h
  exact (IsUnit.dvd_mul_left hu).1 h

/-- If the `m`-th and `m'`-th powers of `f`, whose constant coefficients are those of series over
`A`, come from `A` up to order `N` and `m a = m' b + 1`, then `f` comes from `A` up to order `N`. -/
theorem exists_X_pow_dvd_map_sub_of_pow {A : Type*} [CommRing A] (φ : A →+* R) {f : R⟦X⟧}
    {D E : A⟦X⟧} {m m' a b N : ℕ} (hab : m * a = m' * b + 1) (hE : constantCoeff E = 1)
    (hD : X ^ N ∣ map φ D - f ^ m) (hE' : X ^ N ∣ map φ E - f ^ m') :
    ∃ g : A⟦X⟧, X ^ N ∣ map φ g - f := by
  refine ⟨D ^ a * invOfUnit E 1 ^ b, ?_⟩
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq] at hD hE' ⊢
  set π := Ideal.Quotient.mk (Ideal.span {(X : R⟦X⟧) ^ N})
  have hinv : π (map φ E) * π (map φ (invOfUnit E 1)) = 1 := by
    rw [← map_mul, ← map_mul, mul_invOfUnit _ _ (by simpa using hE), map_one, map_one]
  have h : π (f ^ m) ^ a = π f * π (map φ E) ^ b := by
    rw [← map_pow, ← pow_mul, hE', ← map_pow, ← pow_mul, ← map_mul, ← pow_succ', hab]
  rw [map_mul, map_pow, map_pow, map_mul, map_pow, map_pow, hD, h, mul_assoc, ← mul_pow, hinv,
    one_pow, mul_one]

/-- Over `F₂` the square of a series is its substitution `X ↦ X ^ 2`. -/
private lemma expand_two_eq_sq (f : (ZMod 2)⟦X⟧) : expand 2 two_ne_zero f = f ^ 2 := by
  simpa using FiniteField.PowerSeries.expand_card f

/-- Over `F₂` a power series with derivative zero is a square. -/
theorem exists_sq_eq_of_derivative_eq_zero {f : (ZMod 2)⟦X⟧}
    (hf : derivative (R := ZMod 2) f = 0) : ∃ g : (ZMod 2)⟦X⟧, g ^ 2 = f := by
  refine ⟨mk fun n ↦ coeff (2 * n) f, ?_⟩
  rw [← expand_two_eq_sq]
  refine PowerSeries.ext fun n ↦ ?_
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [coeff_expand_mul, coeff_mk]
  · rw [coeff_expand_of_not_dvd _ _ _ (by lia)]
    have h := congrArg (coeff (2 * j)) hf
    have h1 : ((2 * j : ℕ) : ZMod 2) + 1 = 1 := by
      rw [Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul, zero_add]
    rw [coeff_derivative, h1, mul_one, map_zero] at h
    exact h.symm

/-- Over `F₂`, if the squares agree up to order `2 N` then the series agree up to order `N`. -/
theorem X_pow_dvd_sub_of_sq {f g : (ZMod 2)⟦X⟧} {N : ℕ} (h : X ^ (2 * N) ∣ f ^ 2 - g ^ 2) :
    X ^ N ∣ f - g := by
  rw [← expand_two_eq_sq, ← expand_two_eq_sq, ← map_sub, X_pow_dvd_iff] at h
  rw [X_pow_dvd_iff]
  intro k hk
  rw [← coeff_expand_mul 2 two_ne_zero]
  exact h _ (by lia)

end PowerSeries
