/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Span

/-!
# The logarithmic derivative of a filtered power series

Let `F` be a power series with constant coefficient `1` and `G = X F' / F` its logarithmic
derivative, written as `G F = X F'`. Let `I n` be subgroups of the coefficients with
`I a * I b ⊆ I (a + b)`. If `F n ∈ I n` for all `n`, then `G n ∈ I n`, and `G n - n F n` lies in
every subgroup which contains the products `I a * I b` with `a + b = n`, `a, b > 0`. So bounds which
add up under products, such as upper bounds on degrees or lower bounds on orders of polynomial
coefficients, pass from a partition function to its free energy, and a bound attained by `F n`
with strict inequality for the products is attained by `G n`.

## Main results

* `PowerSeries.coeff_mem_of_mul_eq_X_mul_derivative`: the filtration passes to `G`.
* `PowerSeries.coeff_sub_natCast_mul_mem_of_mul_eq_X_mul_derivative`: the leading part.
* `PowerSeries.pow_dvd_coeff_of_mul_eq_X_mul_derivative`,
  `PowerSeries.coeff_coeff_eq_of_mul_eq_X_mul_derivative`: orders of coefficients.
* `PowerSeries.map_eq_logDeriv_of_mul_eq_X_mul_derivative`: under a homomorphism into a field, `G`
  is the logarithmic derivative.
-/

public section

open Finset

namespace PowerSeries

variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] {F G : A⟦X⟧}

/-- If `G F = X F'` with `F 0 = 1`, then `n F n = ∑_{k < n} G k F (n - k) + G n`. -/
private lemma natCast_mul_coeff_eq_of_mul_eq (hF0 : constantCoeff F = 1)
    (h : G * F = X * d⁄dX F) (n : ℕ) :
    (n : A) * coeff n F = ∑ k ∈ range n, coeff k G * coeff (n - k) F + coeff n G := by
  have h1 := congrArg (coeff n) h
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ,
    Nat.sub_self, coeff_zero_eq_constantCoeff_apply, hF0, mul_one] at h1
  rw [h1]
  cases n with
  | zero => simp
  | succ k =>
    rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

/-- The constant coefficient of a logarithmic derivative vanishes. -/
private lemma coeff_zero_of_mul_eq (hF0 : constantCoeff F = 1) (h : G * F = X * d⁄dX F) :
    coeff 0 G = 0 := by
  simpa using (natCast_mul_coeff_eq_of_mul_eq hF0 h 0).symm

/-- **A filtration passes to the logarithmic derivative.** -/
theorem coeff_mem_of_mul_eq_X_mul_derivative (hF0 : constantCoeff F = 1)
    (h : G * F = X * d⁄dX F) (I : ℕ → σ)
    (hI : ∀ a b, ∀ x ∈ I a, ∀ y ∈ I b, x * y ∈ I (a + b)) (hF : ∀ k, coeff k F ∈ I k) (n : ℕ) :
    coeff n G ∈ I n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [eq_sub_of_add_eq' (natCast_mul_coeff_eq_of_mul_eq hF0 h n).symm, ← nsmul_eq_mul]
    refine sub_mem (nsmul_mem (hF n) n) (sum_mem fun k hk ↦ ?_)
    have hk' := mem_range.1 hk
    have h1 := hI k (n - k) _ (ih k hk') _ (hF (n - k))
    rwa [Nat.add_sub_cancel' hk'.le] at h1

/-- **The leading part of a logarithmic derivative.** `G n` and `n F n` agree modulo any subgroup
which contains the products of the terms of positive orders `a + b = n`. -/
theorem coeff_sub_natCast_mul_mem_of_mul_eq_X_mul_derivative (hF0 : constantCoeff F = 1)
    (h : G * F = X * d⁄dX F) (I : ℕ → σ)
    (hI : ∀ a b, ∀ x ∈ I a, ∀ y ∈ I b, x * y ∈ I (a + b)) (hF : ∀ k, coeff k F ∈ I k) (n : ℕ)
    (J : σ) (hJ : ∀ a b, 0 < a → 0 < b → a + b = n → ∀ x ∈ I a, ∀ y ∈ I b, x * y ∈ J) :
    coeff n G - n * coeff n F ∈ J := by
  rw [natCast_mul_coeff_eq_of_mul_eq hF0 h n, sub_add_cancel_right]
  refine neg_mem (sum_mem fun k hk ↦ ?_)
  have hk' := mem_range.1 hk
  rcases k.eq_zero_or_pos with rfl | hk0
  · rw [coeff_zero_of_mul_eq hF0 h, zero_mul]
    exact zero_mem J
  · exact hJ k (n - k) hk0 (by omega) (by omega) _
      (coeff_mem_of_mul_eq_X_mul_derivative hF0 h I hI hF k) _ (hF (n - k))

/-- Under a ring homomorphism into a field, a solution of `G F = X F'` with `F 0 = 1` becomes the
logarithmic derivative `X F' / F`. -/
theorem map_eq_logDeriv_of_mul_eq_X_mul_derivative {K : Type*} [Field K] (φ : A →+* K)
    (hF0 : constantCoeff F = 1) (h : G * F = X * d⁄dX F) :
    map φ G = X * d⁄dX (map φ F) * (map φ F)⁻¹ := by
  have hne : constantCoeff (map φ F) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hF0,
      map_one]
    exact one_ne_zero
  have hd : map φ (d⁄dX F) = d⁄dX (map φ F) := PowerSeries.ext fun k ↦ by
    simp [coeff_derivative]
  have h1 := congrArg (map φ) h
  rw [map_mul, map_mul, map_X, hd] at h1
  rw [← h1, mul_assoc, PowerSeries.mul_inv_cancel _ hne, mul_one]

/-- If the `n`-th coefficient of `F` is divisible by `x ^ φ n` with `φ` subadditive, then so is
that of the logarithmic derivative. -/
theorem pow_dvd_coeff_of_mul_eq_X_mul_derivative (hF0 : constantCoeff F = 1)
    (h : G * F = X * d⁄dX F) (x : A) (φ : ℕ → ℕ) (hφ : ∀ a b, φ (a + b) ≤ φ a + φ b)
    (hF : ∀ k, x ^ φ k ∣ coeff k F) (n : ℕ) : x ^ φ n ∣ coeff n G := by
  refine Ideal.mem_span_singleton.1 <| coeff_mem_of_mul_eq_X_mul_derivative hF0 h
    (fun k ↦ Ideal.span {x ^ φ k}) (fun a b y hy z hz ↦ ?_)
    (fun k ↦ Ideal.mem_span_singleton.2 (hF k)) n
  refine Ideal.mem_span_singleton.2 ((pow_dvd_pow _ (hφ a b)).trans ?_)
  rw [pow_add]
  exact mul_dvd_mul (Ideal.mem_span_singleton.1 hy) (Ideal.mem_span_singleton.1 hz)

/-- For polynomial coefficients of orders at least `φ k`, with `φ` subadditive: if every splitting
`n = a + b` into positive parts has `Φ < φ a + φ b`, then the term of degree `Φ` of the `n`-th
coefficient of the logarithmic derivative is `n` times that of `F`. -/
theorem coeff_coeff_eq_of_mul_eq_X_mul_derivative {R : Type*} [CommRing R]
    {F G : (Polynomial R)⟦X⟧} (hF0 : constantCoeff F = 1) (h : G * F = X * d⁄dX F) (φ : ℕ → ℕ)
    (hφ : ∀ a b, φ (a + b) ≤ φ a + φ b) (hF : ∀ k, Polynomial.X ^ φ k ∣ coeff k F) {n Φ : ℕ}
    (hstrict : ∀ a b, 0 < a → 0 < b → a + b = n → Φ < φ a + φ b) :
    (coeff n G).coeff Φ = n * (coeff n F).coeff Φ := by
  have h1 := coeff_sub_natCast_mul_mem_of_mul_eq_X_mul_derivative hF0 h
    (fun k ↦ Ideal.span {(Polynomial.X : Polynomial R) ^ φ k}) (fun a b y hy z hz ↦ by
      refine Ideal.mem_span_singleton.2 ((pow_dvd_pow _ (hφ a b)).trans ?_)
      rw [pow_add]
      exact mul_dvd_mul (Ideal.mem_span_singleton.1 hy) (Ideal.mem_span_singleton.1 hz))
    (fun k ↦ Ideal.mem_span_singleton.2 (hF k)) n (Ideal.span {Polynomial.X ^ (Φ + 1)})
    fun a b ha hb hab y hy z hz ↦ by
      refine Ideal.mem_span_singleton.2 ((pow_dvd_pow _ (hstrict a b ha hb hab)).trans ?_)
      rw [pow_add]
      exact mul_dvd_mul (Ideal.mem_span_singleton.1 hy) (Ideal.mem_span_singleton.1 hz)
  have h0 := Polynomial.X_pow_dvd_iff.1 (Ideal.mem_span_singleton.1 h1) Φ (Nat.lt_succ_self _)
  rwa [Polynomial.coeff_sub, sub_eq_zero, ← map_natCast Polynomial.C,
    Polynomial.coeff_C_mul] at h0

end PowerSeries
