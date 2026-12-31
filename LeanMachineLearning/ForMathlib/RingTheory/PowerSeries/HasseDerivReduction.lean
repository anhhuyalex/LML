/-
Copyright (c) 2026 Alex Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.RingTheory.PowerSeries.LinearIndependent
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.Polynomial.Content
public import TauCeti.RingTheory.PowerSeries.DFinite.Basic
public import TauCeti.RingTheory.PowerSeries.HasseDeriv.Basic

/-!
# A criterion modulo `p` against linear differential equations

## Main results

* `PowerSeries.card_le_of_linearIndependent_hasseDeriv_map`: if a series with integer coefficients
  satisfies a linear differential equation of order `r` over a field of characteristic zero, then at
  most `r` of the reductions modulo a prime `p` of its Hasse derivatives are linearly independent
  over `F_p[X]`. So infinitely many independent reductions show that it is not D-finite.

## References

* Jinzheng Li, Yuqi Li, Yidi Qi, Hao-Yu Sun, *Differential transcendence and non-holonomicity of the
  three-dimensional Ising model*, arXiv:2612.02396, the proof of Theorem 4.1 (for `p = 2`).
-/

public section

open Polynomial Finset
open scoped PowerSeries

namespace PowerSeries

attribute [local instance] Polynomial.algebra in
/-- Integer series whose reductions modulo `p` are independent over `F_p[X]` are independent over
`K[X]` for every field `K` of characteristic zero. -/
theorem linearIndependent_map_intCast_of_zmod {ι : Type*} (p : ℕ) [Fact p.Prime] {K : Type*}
    [Field K] [CharZero K] {f : ι → ℤ⟦X⟧}
    (hf : LinearIndependent (ZMod p)[X] fun i ↦ (f i).map (Int.castRingHom (ZMod p))) :
    LinearIndependent K[X] fun i ↦ (f i).map (Int.castRingHom K) := by
  have hZp : LinearIndependent ℤ_[p][X] fun i ↦ (f i).map (Int.castRingHom ℤ_[p]) := by
    refine linearIndependent_of_linearIndependent_map PadicInt.toZMod ?_
    convert hf using 2 with i
    refine PowerSeries.ext fun n ↦ ?_
    simp
  have hZ : LinearIndependent ℤ[X] fun i ↦ (f i).map (Int.castRingHom ℚ) := by
    refine linearIndependent_iff'.2 fun s g hg i hi ↦ ?_
    have h0 : ∑ j ∈ s, g j • f j = 0 := by
      refine map_injective (Int.castRingHom ℚ) Int.cast_injective ?_
      rw [map_sum, map_zero, ← hg]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [polynomial_smul_eq_coe_mul, map_mul, Algebra.smul_def, PowerSeries.algebraMap_apply',
        algebraMap_int_eq]
    have h1 : ∑ j ∈ s, (g j).map (Int.castRingHom ℤ_[p]) •
        (f j).map (Int.castRingHom ℤ_[p]) = 0 := by
      have h := congrArg (PowerSeries.map (Int.castRingHom ℤ_[p])) h0
      simpa only [map_sum, map_zero, map_mul, polynomial_smul_eq_coe_mul,
        Polynomial.polynomial_map_coe] using h
    refine Polynomial.map_injective (Int.castRingHom ℤ_[p]) Int.cast_injective ?_
    rw [Polynomial.map_zero]
    exact linearIndependent_iff'.1 hZp s _ h1 i hi
  have : IsLocalization ((nonZeroDivisors ℤ).map (Polynomial.C : ℤ →+* ℤ[X])) ℚ[X] :=
    Polynomial.isLocalization _ _
  have : IsScalarTower ℤ[X] ℚ[X] ℚ⟦X⟧ := IsScalarTower.of_algebraMap_eq fun x ↦ by
    simp [PowerSeries.algebraMap_apply', Polynomial.algebraMap_def]
  have hQ := hZ.localization ℚ[X] ((nonZeroDivisors ℤ).map (Polynomial.C : ℤ →+* ℤ[X]))
  refine (show (fun i ↦ (f i).map (Int.castRingHom K)) =
    fun i ↦ ((f i).map (Int.castRingHom ℚ)).map (algebraMap ℚ K) from ?_) ▸
    linearIndependent_map_of_free hQ
  refine funext fun i ↦ PowerSeries.ext fun n ↦ ?_
  simp

/-- **A criterion modulo `p` against linear differential equations** (after Li, Li, Qi and Sun,
proof of Theorem 4.1). -/
theorem card_le_of_linearIndependent_hasseDeriv_map (p : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    [CharZero K] {f : ℤ⟦X⟧} {r : ℕ} {q : Fin (r + 1) → K[X]} (hq : q (Fin.last r) ≠ 0)
    (heq : ∑ i, q i • (d⁄dX)^[i] (map (Int.castRingHom K) f) = 0) {J : Finset ℕ}
    (hJ : LinearIndependent (ZMod p)[X]
      fun j : J ↦ (hasseDeriv (j : ℕ) f).map (Int.castRingHom (ZMod p))) :
    #J ≤ r := by
  classical
  set F := map (Int.castRingHom K) f with hF
  have hH := linearIndependent_map_intCast_of_zmod p (K := K) hJ
  -- the derivatives are the Hasse derivatives up to the factorials
  have hu (j : J) : IsUnit ((j : ℕ).factorial : K[X]) := by
    rw [← map_natCast (Polynomial.C : K →+* K[X])]
    exact Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero
      _)))
  have hD : LinearIndependent K[X] fun j : J ↦ (d⁄dX)^[(j : ℕ)] F := by
    have h := hH.units_smul fun j ↦ (hu j).unit
    convert h using 1
    refine funext fun j ↦ ?_
    rw [Pi.smul_apply', Units.smul_def, IsUnit.unit_spec, ← hasseDeriv_map, ← hF,
      Nat.cast_smul_eq_nsmul, factorial_smul_hasseDeriv]
  -- they all lie, up to a common factor, in the span of `r` series
  obtain ⟨A, hA, hspan⟩ := exists_smul_forall_iterate_derivative_mem_span hq heq
  obtain ⟨a, ha, hmem⟩ := hspan (J.sup id)
  have ha' : LinearIndependent K[X] fun j : J ↦ a • (d⁄dX)^[(j : ℕ)] F := by
    refine hD.map' (LinearMap.lsmul K[X] K⟦X⟧ a) (LinearMap.ker_eq_bot'.2 fun x hx ↦ ?_)
    rw [LinearMap.lsmul_apply, polynomial_smul_eq_coe_mul] at hx
    exact (mul_eq_zero.1 hx).resolve_left (by rwa [Polynomial.coe_eq_zero_iff])
  have h := linearIndependent_le_span' _ ha' (A : Set K⟦X⟧) (by
    rintro _ ⟨j, rfl⟩
    exact hmem _ (le_sup (f := id) j.property))
  rw [Cardinal.mk_fintype, Nat.cast_le] at h
  simpa using h.trans (by simpa using hA)

end PowerSeries
