/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.RingTheory.AlgebraTower
import Mathlib.RingTheory.Artinian.Module

/-!
# Algebraic independence of power series under a change of constants

Let `f : R →+* S` be an injective homomorphism into a domain. Vectors of functions with values in
`R` that are linearly independent over `R` stay linearly independent over `S` after applying `f` to
their values. Hence power series over `R` that are algebraically independent over `R[x]` stay so
over `S[x]`. Taking the family of the derivatives of one series shows that differential
transcendence survives every extension of the constants, including the specialization of a parameter
`y` to a transcendental number, `f : K[y] →+* L`.

## Main results

* `LinearIndependent.exists_finset_restrict`: finitely many coordinates witness linear
  independence.
* `LinearIndependent.ringHom_comp`: linear independence under a change of the coefficients.
* `AlgebraicIndependent.powerSeries_map`: algebraic independence of power series over the
  polynomials under a change of constants.
* `PowerSeries.algebraicIndependent_iterate_derivative_map`: the same for the derivatives of one
  series.

## References

* The application to specialization is Lemma G.3 of J. Li, Y. Li, Y. Qi, H.-Y. Sun, *An exact
  solution to the three-dimensional Ising model: the arithmetic construction*, arXiv:2612.31314
  (2026), which argues with a nonzero minor.
-/

public section

open Finset Module
open scoped Polynomial

/-- Finitely many coordinates separate the points of a finite dimensional space of functions. -/
private lemma exists_finset_eq_zero_of_eq_zero {K κ : Type*} [Field K]
    (V : Submodule K (κ → K)) [FiniteDimensional K V] :
    ∃ T : Finset κ, ∀ x ∈ V, (∀ k ∈ T, x k = 0) → x = 0 := by
  classical
  let W : Finset κ → Submodule K V := fun T ↦
    ⨅ k ∈ T, LinearMap.ker ((LinearMap.proj k).comp V.subtype)
  have hW (T : Finset κ) (x : V) : x ∈ W T ↔ ∀ k ∈ T, (x : κ → K) k = 0 := by
    simp [W, Submodule.mem_iInf]
  obtain ⟨_, ⟨T, rfl⟩, hmin⟩ := IsArtinian.set_has_minimal (Set.range W) ⟨_, ∅, rfl⟩
  refine ⟨T, fun x hx h0 ↦ funext fun k ↦ by_contra fun hk ↦ ?_⟩
  refine hmin (W (insert k T)) ⟨_, rfl⟩ (lt_of_le_of_ne (fun y hy ↦ ?_) fun h ↦ ?_)
  · exact (hW T y).2 fun j hj ↦ (hW _ y).1 hy j (mem_insert_of_mem hj)
  · have hmem : (⟨x, hx⟩ : V) ∈ W (insert k T) := h ▸ (hW T _).2 h0
    exact hk ((hW _ _).1 hmem k (mem_insert_self _ _))

/-- Finitely many linearly independent vectors of functions, with values in a domain, stay linearly
independent after restriction to a suitable finite set of coordinates. -/
theorem LinearIndependent.exists_finset_restrict {R ι κ : Type*} [CommRing R] [IsDomain R]
    [Finite ι] {v : ι → κ → R} (hv : LinearIndependent R v) :
    ∃ T : Finset κ, LinearIndependent R fun i (k : T) ↦ v i k := by
  set K := FractionRing R
  set w : ι → κ → K := fun i k ↦ algebraMap R K (v i k)
  have hw : LinearIndependent K w :=
    (LinearIndependent.iff_fractionRing R K).1
      (hv.map' (LinearMap.pi fun k ↦ (Algebra.linearMap R K).comp (LinearMap.proj k))
        (LinearMap.ker_eq_bot.2 fun x y h ↦ funext fun k ↦
          IsFractionRing.injective R K (congrFun h k)))
  have := FiniteDimensional.span_of_finite K (Set.finite_range w)
  obtain ⟨T, hT⟩ := exists_finset_eq_zero_of_eq_zero (Submodule.span K (Set.range w))
  have hres : LinearIndependent K fun i (k : T) ↦ w i k := by
    refine hw.map_injOn (LinearMap.funLeft K K ((↑) : T → κ)) fun x hx y hy h ↦ ?_
    exact sub_eq_zero.1 (hT _ (sub_mem hx hy) fun k hk ↦ sub_eq_zero.2 (congrFun h ⟨k, hk⟩))
  exact ⟨T, LinearIndependent.of_comp
    (LinearMap.pi fun k : T ↦ (Algebra.linearMap R K).comp (LinearMap.proj k))
    (hres.restrict_scalars' R)⟩

/-- **Linear independence under a change of coefficients.** Vectors of functions with values in `R`
which are linearly independent over `R` stay linearly independent over a domain `S` after applying
an injective homomorphism `f : R →+* S` to all values. For finitely many coordinates this is
Mathlib's `linearIndependent_algebraMap_comp_iff`. -/
theorem LinearIndependent.ringHom_comp {R S ι κ : Type*} [CommRing R] [CommRing S] [IsDomain S]
    {v : ι → κ → R} (hv : LinearIndependent R v) {f : R →+* S} (hf : Function.Injective f) :
    LinearIndependent S fun i k ↦ f (v i k) := by
  let := f.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective R S).2 hf
  have : IsDomain R := .of_faithfulSMul R S
  refine linearIndependent_iff_linearIndepOn_finset.2 fun s ↦ ?_
  obtain ⟨T, hT⟩ :=
    (hv.comp _ (Subtype.val_injective (p := (· ∈ s)))).exists_finset_restrict
  exact LinearIndependent.of_comp (LinearMap.funLeft S S ((↑) : T → κ))
    (linearIndependent_algebraMap_comp_iff.2 hT)

namespace PowerSeries

/-- Algebraic independence over `R[x]` is linear independence over `R` of the monomials in the
series, times the powers of `x`. -/
private lemma algebraicIndependent_iff_linearIndependent_monomials {R σ : Type*} [CommRing R]
    (J : σ → R⟦X⟧) :
    AlgebraicIndependent R[X] J ↔
      LinearIndependent R fun p : ℕ × (σ →₀ ℕ) ↦ X ^ p.1 * p.2.prod fun i n ↦ J i ^ n := by
  set b := (Polynomial.basisMonomials R).smulTower (MvPolynomial.basisMonomials σ R[X])
  set φ := (MvPolynomial.aeval (R := R[X]) J).toLinearMap.restrictScalars R
  have hb : φ ∘ b = fun p : ℕ × (σ →₀ ℕ) ↦ X ^ p.1 * p.2.prod fun i n ↦ J i ^ n := by
    funext p
    simp only [Function.comp_apply, b, Basis.smulTower_apply, Polynomial.coe_basisMonomials,
      MvPolynomial.coe_basisMonomials, φ, LinearMap.coe_restrictScalars, AlgHom.toLinearMap_apply,
      map_smul, MvPolynomial.aeval_monomial, map_one, one_mul]
    rw [Algebra.smul_def, Polynomial.monomial_one_right_eq_X_pow,
      PowerSeries.algebraMap_apply', Algebra.algebraMap_self, PowerSeries.map_id, id_eq,
      Polynomial.coe_pow, Polynomial.coe_X]
  have h : Finsupp.linearCombination R (φ ∘ b) = φ.comp (b.repr.symm : _ →ₗ[R] _) := by
    refine Finsupp.lhom_ext fun p c ↦ ?_
    simp
  rw [algebraicIndependent_iff_injective_aeval, ← hb, LinearIndependent, h, LinearMap.coe_comp]
  exact (b.repr.symm.injective_comp φ).symm

end PowerSeries

/-- **Algebraic independence under a change of constants.** If power series over `R` are
algebraically independent over `R[x]`, then their images under an injective homomorphism into a
domain `f : R →+* S` are algebraically independent over `S[x]`. -/
theorem AlgebraicIndependent.powerSeries_map {R S σ : Type*} [CommRing R]
    [CommRing S] [IsDomain S] {J : σ → PowerSeries R} (hJ : AlgebraicIndependent R[X] J)
    {f : R →+* S} (hf : Function.Injective f) :
    AlgebraicIndependent S[X] fun i ↦ PowerSeries.map f (J i) := by
  rw [PowerSeries.algebraicIndependent_iff_linearIndependent_monomials] at hJ ⊢
  have h : LinearIndependent R fun (p : ℕ × (σ →₀ ℕ)) (n : ℕ) ↦
      PowerSeries.coeff n (PowerSeries.X ^ p.1 * p.2.prod fun i n ↦ J i ^ n) :=
    hJ.map' (LinearMap.pi fun n ↦ PowerSeries.coeff n)
      (LinearMap.ker_eq_bot.2 fun x y h ↦ PowerSeries.ext (congrFun h))
  have h' := h.ringHom_comp hf
  refine LinearIndependent.of_comp (LinearMap.pi fun n ↦ PowerSeries.coeff n) ?_
  have e : (LinearMap.pi fun n ↦ PowerSeries.coeff (R := S) n) ∘ (fun p : ℕ × (σ →₀ ℕ) ↦
      PowerSeries.X ^ p.1 * p.2.prod fun i n ↦ PowerSeries.map f (J i) ^ n) =
      fun p n ↦ f (PowerSeries.coeff n (PowerSeries.X ^ p.1 * p.2.prod fun i n ↦ J i ^ n)) := by
    funext p n
    simp only [Function.comp_apply, LinearMap.pi_apply, ← PowerSeries.coeff_map, map_mul, map_pow,
      PowerSeries.map_X, map_finsuppProd]
  exact e ▸ h'

namespace PowerSeries

/-- **Differential transcendence under a change of constants.** If the derivatives of order at most
`r` of a series over `R` are algebraically independent over `R[x]`, then so are those of its image
under an injective homomorphism into a domain. -/
theorem algebraicIndependent_iterate_derivative_map {R S : Type*} [CommRing R]
    [CommRing S] [IsDomain S] {g : R⟦X⟧} {r : ℕ}
    (hg : AlgebraicIndependent R[X] fun j : Fin r ↦ (⇑(derivative (R := R)))^[j] g) {f : R →+* S}
    (hf : Function.Injective f) :
    AlgebraicIndependent S[X] fun j : Fin r ↦ (⇑(derivative (R := S)))^[j] (map f g) := by
  have hcomm : Function.Semiconj (map f) (derivative (R := R)) (derivative (R := S)) := fun h ↦ by
    ext n
    simp [coeff_derivative]
  convert hg.powerSeries_map hf using 2 with j
  exact (hcomm.iterate_right j g).symm

/-- A series `g` with polynomial coefficients, and its derivatives, are algebraically independent
over `R[y][t]` if no nonzero polynomial in them with coefficients of bounded degree in `y`
vanishes. -/
theorem algebraicIndependent_iterate_derivative_of_forall_aeval_ne_zero {R : Type*} [CommRing R]
    {g : (R[X])⟦X⟧} {r : ℕ}
    (h : ∀ P : MvPolynomial (Fin r) (R[X])⟦X⟧, P ≠ 0 →
      (∃ D, ∀ e n, (coeff n (P.coeff e)).natDegree ≤ D) →
      MvPolynomial.aeval (fun j : Fin r ↦ (⇑(derivative (R := R[X])))^[j] g) P ≠ 0) :
    AlgebraicIndependent R[X][X] fun j : Fin r ↦ (⇑(derivative (R := R[X])))^[j] g := by
  refine algebraicIndependent_iff.2 fun p hp ↦ by_contra fun hp0 ↦ ?_
  refine h (MvPolynomial.map (algebraMap R[X][X] (R[X])⟦X⟧) p) ?_ ?_
    (by rwa [MvPolynomial.aeval_map_algebraMap (R := R[X][X]) (A := (R[X])⟦X⟧)])
  · have hinj : Function.Injective (algebraMap R[X][X] (R[X])⟦X⟧) := fun a b hab ↦
      Polynomial.coe_injective R[X] <| by
        simpa only [algebraMap_apply', Algebra.algebraMap_self, map_id, id_eq] using hab
    exact fun h0 ↦ hp0 (MvPolynomial.map_injective _ hinj (h0.trans (map_zero _).symm))
  · refine ⟨p.support.sup fun e ↦ (p.coeff e).support.sup fun n ↦ ((p.coeff e).coeff n).natDegree,
      fun e n ↦ ?_⟩
    rw [MvPolynomial.coeff_map, algebraMap_apply', Algebra.algebraMap_self, map_id, id_eq,
      Polynomial.coeff_coe]
    by_cases hn : (p.coeff e).coeff n = 0
    · simp [hn]
    have he : e ∈ p.support := MvPolynomial.mem_support_iff.2 fun h0 ↦ hn (by simp [h0])
    exact le_trans (Finset.le_sup (f := fun n ↦ ((p.coeff e).coeff n).natDegree)
      (Polynomial.mem_support_iff.2 hn)) (Finset.le_sup (f := fun e ↦
        (p.coeff e).support.sup fun n ↦ ((p.coeff e).coeff n).natDegree) he)

end PowerSeries
