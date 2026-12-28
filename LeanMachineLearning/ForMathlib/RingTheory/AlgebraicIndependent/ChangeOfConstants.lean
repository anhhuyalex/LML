/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.Localization.Module
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.RingTheory.AlgebraTower
import Mathlib.RingTheory.Artinian.Module

/-!
# Algebraic independence of power series under a change of constants

Let `f : R →+* S` be an injective homomorphism of domains. Vectors with coordinates in `R` that are
linearly independent over `R` stay linearly independent over `S` after applying `f` to their
coordinates. Hence power series over `R` that are algebraically independent over `R[x]` stay so over
`S[x]`. Taking the family of the derivatives of one series shows that differential transcendence
survives every extension of the constants, including the specialization of a parameter `y` to a
transcendental number, `f : K[y] →+* L`.

## Main results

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

/-- Finitely many linearly independent vectors of functions over a field have a dual system which
reads finitely many coordinates. -/
private lemma exists_dual_system {K κ ι : Type*} [Field K] [Finite ι] [DecidableEq ι]
    {v : ι → κ → K} (hv : LinearIndependent K v) :
    ∃ (T : Finset κ) (c : ι → κ → K), ∀ i j, ∑ k ∈ T, c j k * v i k = if i = j then 1 else 0 := by
  classical
  cases nonempty_fintype ι
  have := FiniteDimensional.span_of_finite K (Set.finite_range v)
  obtain ⟨T, hT⟩ := exists_finset_eq_zero_of_eq_zero (Submodule.span K (Set.range v))
  have hres : LinearIndependent K fun i (k : T) ↦ v i k := by
    refine hv.map_injOn (LinearMap.funLeft K K ((↑) : T → κ)) fun x hx y hy h ↦ ?_
    exact sub_eq_zero.1 (hT _ (sub_mem hx hy) fun k hk ↦ sub_eq_zero.2 (congrFun h ⟨k, hk⟩))
  -- a left inverse of the linear combination of the restricted vectors
  obtain ⟨g, hg⟩ :=
    (Fintype.linearCombination K fun i (k : T) ↦ v i k).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (linearIndependent_iff_injective_fintypeLinearCombination.1 hres))
  refine ⟨T, fun j k ↦ if h : k ∈ T then g (Pi.single ⟨k, h⟩ 1) j else 0, fun i j ↦ ?_⟩
  have h := congrFun (LinearMap.congr_fun hg (Pi.single i 1)) j
  rw [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul, LinearMap.id_apply,
    Pi.single_apply] at h
  have hsum : g (fun k : T ↦ v i k) j = ∑ k : T, v i k * g (Pi.single k 1) j := by
    conv_lhs => rw [pi_eq_sum_univ' fun k : T ↦ v i k]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← sum_coe_sort T]
  refine (sum_congr rfl fun k _ ↦ ?_).trans (hsum.symm.trans (h.trans ?_))
  · simp only [Finset.coe_mem, dite_true, Subtype.coe_eta, mul_comm]
  · simp only [eq_comm]

/-- **Linear independence under a change of coefficients.** Vectors with coordinates in a domain `R`
which are linearly independent over `R` stay linearly independent over `S` after applying an
injective homomorphism `f : R →+* S` to all coordinates. -/
theorem LinearIndependent.ringHom_comp {R S ι κ : Type*} [CommRing R] [IsDomain R] [CommRing S]
    [IsDomain S] {v : ι → κ → R} (hv : LinearIndependent R v) {f : R →+* S}
    (hf : Function.Injective f) : LinearIndependent S fun i k ↦ f (v i k) := by
  classical
  set K := FractionRing R
  set L := FractionRing S
  set F : K →+* L := IsFractionRing.map hf
  have hF (x : R) : F (algebraMap R K x) = algebraMap S L (f x) := IsLocalization.map_eq _ x
  have hK : LinearIndependent K fun i k ↦ algebraMap R K (v i k) :=
    (LinearIndependent.iff_fractionRing R K).1
      (hv.map' (LinearMap.pi fun k ↦ (Algebra.linearMap R K).comp (LinearMap.proj k))
        (LinearMap.ker_eq_bot.2 fun x y h ↦ funext fun k ↦
          IsFractionRing.injective R K (congrFun h k)))
  refine linearIndependent_iff'.2 fun s g hg i hi ↦ ?_
  obtain ⟨T, c, hc⟩ := exists_dual_system (hK.comp _ (Subtype.val_injective (p := (· ∈ s))))
  have h1 (a : s) : ∑ k ∈ T, F (c ⟨i, hi⟩ k) * algebraMap S L (f (v a k)) =
      if a = ⟨i, hi⟩ then 1 else 0 := by
    have := congrArg F (hc a ⟨i, hi⟩)
    simpa only [map_sum, map_mul, Function.comp_apply, hF, apply_ite F, map_one, map_zero]
      using this
  have h2 (k : κ) : ∑ a : s, algebraMap S L (g a) * algebraMap S L (f (v a k)) = 0 := by
    have := congrArg (algebraMap S L) (congrFun hg k)
    rw [Finset.sum_apply, Pi.zero_apply, map_zero, map_sum] at this
    rw [sum_coe_sort s fun a ↦ algebraMap S L (g a) * algebraMap S L (f (v a k)), ← this]
    exact sum_congr rfl fun a _ ↦ by rw [Pi.smul_apply, smul_eq_mul, map_mul]
  refine IsFractionRing.injective S L ?_
  calc algebraMap S L (g i) = ∑ a : s, algebraMap S L (g a) *
        ∑ k ∈ T, F (c ⟨i, hi⟩ k) * algebraMap S L (f (v a k)) := by
        simp only [h1, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
    _ = ∑ k ∈ T, F (c ⟨i, hi⟩ k) *
        ∑ a : s, algebraMap S L (g a) * algebraMap S L (f (v a k)) := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
    _ = algebraMap S L 0 := by simp only [h2, mul_zero, sum_const_zero, map_zero]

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
algebraically independent over `R[x]`, then their images under an injective homomorphism of domains
`f : R →+* S` are algebraically independent over `S[x]`. -/
theorem AlgebraicIndependent.powerSeries_map {R S σ : Type*} [CommRing R] [IsDomain R]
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
under an injective homomorphism of domains. -/
theorem algebraicIndependent_iterate_derivative_map {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] {g : R⟦X⟧} {r : ℕ}
    (hg : AlgebraicIndependent R[X] fun j : Fin r ↦ (⇑(derivative (R := R)))^[j] g) {f : R →+* S}
    (hf : Function.Injective f) :
    AlgebraicIndependent S[X] fun j : Fin r ↦ (⇑(derivative (R := S)))^[j] (map f g) := by
  have hcomm : Function.Semiconj (map f) (derivative (R := R)) (derivative (R := S)) := fun h ↦ by
    ext n
    simp [coeff_derivative]
  convert hg.powerSeries_map hf using 2 with j
  exact (hcomm.iterate_right j g).symm

end PowerSeries
