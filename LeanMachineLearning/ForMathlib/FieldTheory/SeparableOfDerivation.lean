/-
Copyright (c) 2026 Alex Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Nguyen
-/
module

public import Mathlib.FieldTheory.Perfect
public import TauCeti.RingTheory.Derivation.Localization
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.RingTheory.LaurentSeries.Derivative

/-!
# Separability through derivations

In characteristic `p`, an element of an extension `L/K` which is algebraic over `K` is separable
as soon as a derivation of `K` extends to `L` and its constants in `K` are `p`-th powers. The
base field need not be perfect: this applies to the formal Laurent series over the rational
functions over a perfect field.

## Main results

* `Polynomial.exists_pow_eq_of_derivative_eq_zero`: a polynomial with derivative zero whose
  coefficients are `p`-th powers is a `p`-th power.
* `IsSeparable.of_derivation`: the separability criterion.
* `LaurentSeries.isSeparable_of_isAlgebraic`: over a perfect field `k`, a formal Laurent series
  which is algebraic over `k(X)` is separable over it.

## References

* Jinzheng Li, Yuqi Li, Yidi Qi, Hao-Yu Sun, *Differential transcendence and non-holonomicity of the
  three-dimensional Ising model*, arXiv:2612.02396, Lemma D.4 (the case `k = 𝔽₂`). The result is
  classical: `k((X))` is a separable extension of `k(X)`.
-/

public section

open Finset Polynomial
open scoped LaurentSeries PowerSeries RatFunc

namespace Polynomial

/-- A polynomial with derivative zero whose coefficients are `p`-th powers is a `p`-th power. -/
theorem exists_pow_eq_of_derivative_eq_zero {A : Type*} [CommRing A] [NoZeroDivisors A] (p : ℕ)
    [Fact p.Prime] [CharP A p] {f : A[X]} (hf : derivative f = 0)
    (h : ∀ n, ∃ b, b ^ p = f.coeff n) : ∃ g, g ^ p = f := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  choose b hb using h
  set g : A[X] := ∑ n ∈ range ((contract p f).natDegree + 1), C (b (n * p)) * X ^ n with hg
  have hmap : g.map (frobenius A p) = contract p f := by
    conv_rhs => rw [(contract p f).as_sum_range_C_mul_X_pow]
    rw [hg, Polynomial.map_sum]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, frobenius_def, hb, coeff_contract hp]
  refine ⟨g, ?_⟩
  rw [← map_frobenius_expand p, map_expand, hmap, expand_contract p hf hp]

end Polynomial

/-- If a derivation of `K` extends to `L` and `P x = 0` with `P' = 0`, then `x` is also a root of
the polynomial obtained by differentiating the coefficients of `P`. -/
private lemma aeval_mapDerivation_eq_zero {K L : Type*} [CommRing K] [CommRing L] [Algebra K L]
    (D : Derivation ℤ K K) (E : Derivation ℤ L L)
    (hDE : ∀ a, E (algebraMap K L a) = algebraMap K L (D a)) {x : L} {P : K[X]}
    (hP : derivative P = 0) (hx : aeval x P = 0) :
    aeval x (∑ n ∈ range (P.natDegree + 1), C (D (P.coeff n)) * X ^ n) = 0 := by
  have hsum : aeval x P = ∑ n ∈ range (P.natDegree + 1), algebraMap K L (P.coeff n) * x ^ n := by
    simp only [aeval_eq_sum_range, Algebra.smul_def]
  have hder : ∑ n ∈ range (P.natDegree + 1),
      algebraMap K L (P.coeff n) * (n * x ^ (n - 1)) = 0 := by
    have h := congrArg (fun q ↦ aeval x (derivative q)) P.as_sum_range_C_mul_X_pow
    simp only [hP, map_zero, map_sum, derivative_C_mul_X_pow, map_mul, map_pow, aeval_C, aeval_X,
      map_natCast] at h
    exact (sum_congr rfl fun n _ ↦ (mul_assoc _ _ _).symm).trans h.symm
  have h := congrArg E hx
  rw [hsum, map_sum, map_zero] at h
  simp only [E.leibniz, E.leibniz_pow, hDE, smul_eq_mul, nsmul_eq_mul] at h
  have h0 : ∑ n ∈ range (P.natDegree + 1),
      algebraMap K L (P.coeff n) * (n * (x ^ (n - 1) * E x)) = 0 := by
    rw [sum_congr rfl fun n _ ↦ show _ =
        algebraMap K L (P.coeff n) * (n * x ^ (n - 1)) * E x by ring, ← sum_mul, hder, zero_mul]
  rw [sum_add_distrib, h0, zero_add] at h
  rw [map_sum, ← h]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [map_mul, map_pow, aeval_C, aeval_X, mul_comm]

/-- **Separability through derivations**: let `D` be a derivation of `K` which extends to a
derivation `E` of `L` and whose constants are `p`-th powers, in characteristic `p`. Then every
element of `L` which is algebraic over `K` is separable over `K`. The derivations are given as
additive maps with the Leibniz rule, so no base ring is needed. -/
theorem IsSeparable.of_derivation {K L : Type*} [Field K] [CommRing L] [IsDomain L] [Algebra K L]
    (p : ℕ) [Fact p.Prime] [CharP K p] (D : K →+ K) (E : L →+ L)
    (hDmul : ∀ a b, D (a * b) = a * D b + b * D a) (hEmul : ∀ a b, E (a * b) = a * E b + b * E a)
    (hDE : ∀ a, E (algebraMap K L a) = algebraMap K L (D a)) (hD : ∀ a, D a = 0 → ∃ b, b ^ p = a)
    {x : L} (hx : IsIntegral K x) : IsSeparable K x := by
  set D' : Derivation ℤ K K := Derivation.mk' D.toIntLinearMap hDmul with hD'
  set E' : Derivation ℤ L L := Derivation.mk' E.toIntLinearMap hEmul with hE'
  have hDD (a : K) : D' a = D a := rfl
  have hD1 : D 1 = 0 := by rw [← hDD, D'.map_one_eq_zero]
  have hirr := minpoly.irreducible hx
  rw [IsSeparable, separable_iff_derivative_ne_zero hirr]
  intro hP
  set P := minpoly K x with hPdef
  -- apply `E` to `P x = 0`; the term with `P' x` vanishes
  set Q : K[X] := ∑ n ∈ range (P.natDegree + 1), C (D (P.coeff n)) * X ^ n with hQ
  have hQx : aeval x Q = 0 :=
    aeval_mapDerivation_eq_zero D' E' hDE hP (minpoly.aeval K x)
  have hQc (n : ℕ) : Q.coeff n = D (P.coeff n) := by
    rw [hQ, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [sum_ite_eq]
    split_ifs with h
    · rfl
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [mem_range] at h; lia), map_zero]
  have hQ0 : Q = 0 := by
    by_contra hne
    refine (minpoly.degree_le_of_ne_zero K x hne hQx).not_gt ?_
    rw [← hPdef, degree_eq_natDegree hirr.ne_zero, degree_lt_iff_coeff_zero]
    intro m hm
    rw [hQc]
    rcases hm.eq_or_lt with rfl | hm
    · rw [coeff_natDegree, (minpoly.monic hx).leadingCoeff, hD1]
    · rw [coeff_eq_zero_of_natDegree_lt hm, map_zero]
  obtain ⟨g, hg⟩ := exists_pow_eq_of_derivative_eq_zero p hP fun n ↦
    hD _ (by rw [← hQc, hQ0, coeff_zero])
  exact not_irreducible_pow (Fact.out : p.Prime).ne_one (hg ▸ hirr)

namespace LaurentSeries

variable {k : Type*} [Field k]

/-- **Algebraic formal Laurent series are separable** over the rational functions over a perfect
field (Li–Li–Qi–Sun, Lemma D.4, for `k = 𝔽₂`). -/
theorem isSeparable_of_isAlgebraic (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    {f : k⸨X⸩} (hf : IsAlgebraic k⟮X⟯ f) : IsSeparable k⟮X⟯ f := by
  have : CharP k⟮X⟯ p := charP_of_injective_algebraMap (algebraMap k k⟮X⟯).injective p
  set D : Derivation k k⟮X⟯ k⟮X⟯ := ((Algebra.linearMap k[X] k⟮X⟯).compDer
    Polynomial.derivative').extendOfIsLocalization (nonZeroDivisors k[X]) with hDdef
  have hD (q : k[X]) :
      D (algebraMap k[X] k⟮X⟯ q) = algebraMap k[X] k⟮X⟯ (Polynomial.derivative q) :=
    Derivation.extendOfIsLocalization_algebraMap _ _ q
  set φ := algebraMap k⟮X⟯ k⸨X⸩ with hφ
  set E : k⸨X⸩ →+ k⸨X⸩ := (LaurentSeries.derivative k).toAddMonoidHom
  have hEmul (g g' : k⸨X⸩) : E (g * g') = g * E g' + g' * E g := by
    change LaurentSeries.derivative k _ = g * LaurentSeries.derivative k g' +
      g' * LaurentSeries.derivative k g
    simpa only [TauCeti.laurentSeriesDerivation_apply, smul_eq_mul] using
      (TauCeti.laurentSeriesDerivation k).leibniz g g'
  have hcoe (q : k[X]) : φ (algebraMap k[X] k⟮X⟯ q) = ((q : k⟦X⟧) : k⸨X⸩) :=
    (RatFunc.coe_coe q).symm
  have hEq (q : k[X]) : E (φ (algebraMap k[X] k⟮X⟯ q)) =
      φ (algebraMap k[X] k⟮X⟯ (Polynomial.derivative q)) := by
    rw [hcoe, hcoe]
    change LaurentSeries.derivative k _ = _
    rw [← PowerSeries.coe_derivative, PowerSeries.derivative_coe]
  have hfrac (a : k⟮X⟯) : ∃ q s : k[X], algebraMap k[X] k⟮X⟯ s ≠ 0 ∧
      a * algebraMap k[X] k⟮X⟯ s = algebraMap k[X] k⟮X⟯ q := by
    obtain ⟨q, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := k[X]) a
    have h0 : algebraMap k[X] k⟮X⟯ s ≠ 0 := fun h ↦ nonZeroDivisors.ne_zero hs
      (IsFractionRing.injective k[X] k⟮X⟯ (h.trans (map_zero _).symm))
    exact ⟨q, s, h0, div_mul_cancel₀ _ h0⟩
  refine IsSeparable.of_derivation p (D : k⟮X⟯ →ₗ[k] k⟮X⟯).toAddMonoidHom E
    (fun a b ↦ D.leibniz a b) hEmul (fun a ↦ ?_) (fun a ha ↦ ?_) hf.isIntegral
  · obtain ⟨q, s, h0, h⟩ := hfrac a
    change E (φ a) = φ (D a)
    have h1 := congrArg D h
    have h2 := congrArg (fun b ↦ E (φ b)) h
    simp only [D.leibniz, hD, smul_eq_mul] at h1
    simp only [map_mul, hEmul, hEq] at h2
    refine mul_left_cancel₀ ((map_ne_zero φ).2 h0) ?_
    rw [← map_mul, eq_sub_of_add_eq' h1, map_sub, map_mul, ← h2]
    ring
  · replace ha : D a = 0 := ha
    obtain ⟨q, s, h0, h⟩ := hfrac a
    have hp : p = (p - 1) + 1 := (Nat.sub_add_cancel (Fact.out : p.Prime).one_le).symm
    have ht : algebraMap k[X] k⟮X⟯ (q * s ^ (p - 1)) = a * algebraMap k[X] k⟮X⟯ s ^ p := by
      conv_rhs => rw [hp, pow_succ', ← mul_assoc, h]
      rw [map_mul, map_pow]
    have hder : Polynomial.derivative (q * s ^ (p - 1)) = 0 := by
      refine IsFractionRing.injective k[X] k⟮X⟯ ?_
      rw [← hD, ht, D.leibniz, D.leibniz_pow, ha, nsmul_eq_mul, CharP.cast_eq_zero k⟮X⟯ p, map_zero,
        zero_mul, smul_zero, smul_zero, add_zero]
    obtain ⟨g, hg⟩ := exists_pow_eq_of_derivative_eq_zero p hder fun _ ↦ surjective_frobenius k p _
    refine ⟨algebraMap k[X] k⟮X⟯ g / algebraMap k[X] k⟮X⟯ s, ?_⟩
    rw [div_pow, ← map_pow, hg, ht, mul_div_cancel_right₀ _ (pow_ne_zero _ h0)]

end LaurentSeries
