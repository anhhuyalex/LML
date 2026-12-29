/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.RingTheory.MvPolynomial.Triangular
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Algebraic independence under triangular substitutions with nonzero leading coefficients

Over a domain `A`, replacing each member `x i` of an algebraically independent family by
`a i • x i + g i (x)`, with `a i ≠ 0` and `g i` involving only earlier members, keeps it
algebraically independent. Tau Ceti has the case of units `a i`, where the substitution is an
automorphism; it applies over the fraction field.

As an application, if a power series `f` and its derivatives of order at most `r` are
algebraically independent over the polynomials, then so are the derivatives of order less than `r`
of `x f'`.

## Main results

* `AlgebraicIndependent.smul_add_aeval_of_wellFounded`: triangular substitutions.
* `PowerSeries.algebraicIndependent_iterate_derivative_X_mul_derivative`: the series `x f'`.
-/

public section

open MvPolynomial
open scoped Polynomial

/-- **Triangular substitutions keep algebraic independence.** -/
theorem AlgebraicIndependent.smul_add_aeval_of_wellFounded {A B σ : Type*} [CommRing A]
    [IsDomain A] [CommRing B] [Algebra A B] {x : σ → B} (hx : AlgebraicIndependent A x)
    {prec : σ → σ → Prop} (hprec : WellFounded prec) {a : σ → A} (ha : ∀ i, a i ≠ 0)
    {g : σ → MvPolynomial σ A} (hg : ∀ i, ∀ j ∈ (g i).vars, prec j i) :
    AlgebraicIndependent A fun i ↦ a i • x i + MvPolynomial.aeval x (g i) := by
  set f : σ → MvPolynomial σ A := fun i ↦ C (a i) * X i + g i with hf
  have hind : AlgebraicIndependent A f := by
    set φ := algebraMap A (FractionRing A) with hφ
    have hinj : Function.Injective φ := IsFractionRing.injective _ _
    have htri : IsTriangular prec fun i ↦ MvPolynomial.map φ (f i) := isTriangular_def.2 fun i ↦ by
      refine ⟨Units.mk0 (φ (a i)) ((map_ne_zero_iff φ hinj).2 (ha i)),
        MvPolynomial.map φ (g i), fun j hj ↦ hg i j ?_, by simp [hf]⟩
      classical
      exact vars_map _ _ hj
    have hK := htri.algebraicIndependent hprec
    refine algebraicIndependent_iff.2 fun p hp ↦ map_injective φ hinj ?_
    rw [map_zero]
    refine algebraicIndependent_iff.1 hK _ ?_
    have h := congrArg (MvPolynomial.map φ) hp
    have hcomp : (MvPolynomial.map (σ := σ) φ).comp (algebraMap A (MvPolynomial σ A)) =
        (algebraMap (FractionRing A) (MvPolynomial σ (FractionRing A))).comp φ := by
      ext r
      simp [MvPolynomial.algebraMap_eq]
    rw [map_zero, MvPolynomial.map_aeval, hcomp] at h
    rwa [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  convert hx.aeval_of_algebraicIndependent hind using 1
  funext i
  simp [hf, Algebra.smul_def]

/-- If `x 0, …, x r` are algebraically independent, then so are `a x (j + 1) + j x j` for `j < r`,
for every `a ≠ 0`. -/
private lemma algebraicIndependent_smul_succ_add {A B : Type*} [CommRing A] [IsDomain A]
    [CommRing B] [Algebra A B] {x : ℕ → B} {r : ℕ}
    (hx : AlgebraicIndependent A fun j : Fin (r + 1) ↦ x j) {a : A} (ha : a ≠ 0) :
    AlgebraicIndependent A fun j : Fin r ↦ a • x (j + 1) + (j : ℕ) * x j := by
  have hsucc : AlgebraicIndependent A fun j : Fin r ↦ x (j + 1) := by
    have := hx.comp (Fin.succ (n := r)) (Fin.succ_injective r)
    simpa only [Function.comp_def, Fin.val_succ] using this
  have h := hsucc.smul_add_aeval_of_wellFounded (prec := (· < ·)) wellFounded_lt
    (a := fun _ ↦ a) (fun _ ↦ ha)
    (g := fun j : Fin r ↦ ((j : ℕ) : MvPolynomial (Fin r) A) *
      MvPolynomial.X (Fin.mk ((j : ℕ) - 1) ((Nat.sub_le _ _).trans_lt j.isLt)))
    fun j k hk ↦ by
      classical
      have hj : (j : ℕ) ≠ 0 := fun h0 ↦ by simp [h0] at hk
      have h1 := vars_mul _ _ hk
      rw [Finset.mem_union, ← map_natCast (C (σ := Fin r) (R := A)), vars_C, vars_X] at h1
      simp only [Finset.notMem_empty, false_or, Finset.mem_singleton] at h1
      rw [h1, Fin.lt_def]
      exact Nat.sub_one_lt hj
  convert h using 1
  funext j
  rw [map_mul, map_natCast, MvPolynomial.aeval_X]
  rcases j with ⟨_ | j, hj⟩ <;> simp

namespace PowerSeries

/-- The derivatives of `x f'` are triangular in those of `f'`. -/
private lemma iterate_derivative_X_mul_derivative {R : Type*} [CommRing R] (f : R⟦X⟧) (j : ℕ) :
    (⇑(derivative (R := R)))^[j] (X * derivative f) =
      X * (⇑(derivative (R := R)))^[j + 1] f + (j : R⟦X⟧) * (⇑(derivative (R := R)))^[j] f := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, map_add, Derivation.leibniz, Derivation.leibniz,
      derivative_X, Derivation.map_natCast, ← Function.iterate_succ_apply' (f := derivative),
      ← Function.iterate_succ_apply' (f := derivative)]
    push_cast
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero]
    ring

/-- **The series `x f'` inherits differential transcendence.** If `f` and its derivatives of order
at most `r` are algebraically independent over `R[x]`, then so are the derivatives of order less
than `r` of `x f'`. -/
theorem algebraicIndependent_iterate_derivative_X_mul_derivative {R : Type*} [CommRing R]
    [IsDomain R] {f : R⟦X⟧} {r : ℕ}
    (hf : AlgebraicIndependent R[X] fun j : Fin (r + 1) ↦ (⇑(derivative (R := R)))^[j] f) :
    AlgebraicIndependent R[X] fun j : Fin r ↦
      (⇑(derivative (R := R)))^[j] (X * derivative f) := by
  obtain ⟨D, hD⟩ : ∃ D : ℕ → R⟦X⟧, ∀ j, (⇑(derivative (R := R)))^[j] f = D j :=
    ⟨_, fun _ ↦ rfl⟩
  simp only [iterate_derivative_X_mul_derivative, hD] at hf ⊢
  convert algebraicIndependent_smul_succ_add hf Polynomial.X_ne_zero using 1
  funext j
  rw [Algebra.smul_def, algebraMap_apply', Algebra.algebraMap_self, PowerSeries.map_id,
    id_eq, Polynomial.coe_X]

end PowerSeries
