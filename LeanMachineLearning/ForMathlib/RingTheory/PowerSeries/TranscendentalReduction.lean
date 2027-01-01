/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.RingTheory.PowerSeries.LinearIndependent
public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.Localization.Integral

/-!
# Transcendence of an integer series from its reduction

An integer power series whose reduction modulo a prime is transcendental over `𝔽_p[X]` is
transcendental over `ℚ[X]`.

## References

* Li, Li, Qi and Sun, arXiv:2612.02396, Lemma 4.3 (descent and reduction of linear dependence),
  applied here to the powers of one series.
-/

public section

open Polynomial
open scoped PowerSeries

namespace PowerSeries

attribute [local instance] Polynomial.algebra Polynomial.isLocalization in
/-- An integer series which is transcendental over `ℤ[X]` is transcendental over `ℚ[X]`. -/
theorem transcendental_map_intCast_rat {G : ℤ⟦X⟧} (hZ : Transcendental ℤ[X] G) :
    Transcendental ℚ[X] (G.map (Int.castRingHom ℚ)) := by
  intro hQ
  have : Algebra.IsAlgebraic ℤ[X] ℚ[X] :=
    IsLocalization.isAlgebraic ℚ[X] ((nonZeroDivisors ℤ).map (Polynomial.C : ℤ →+* ℤ[X]))
  have : IsScalarTower ℤ[X] ℚ[X] ℚ⟦X⟧ := .of_algebraMap_eq fun q ↦ by
    rw [algebraMap_apply', algebraMap_apply', Algebra.algebraMap_self, map_id]
    exact (Polynomial.polynomial_map_coe (φ := algebraMap ℤ ℚ) (f := q)).symm
  let φ : ℤ⟦X⟧ →ₐ[ℤ[X]] ℚ⟦X⟧ :=
    { PowerSeries.map (Int.castRingHom ℚ) with
      commutes' := fun q ↦ by
        rw [algebraMap_apply', algebraMap_apply']
        simp }
  exact hZ ((isAlgebraic_algHom_iff φ (map_injective _ (RingHom.injective_int _))).1
    (hQ.restrictScalars ℤ[X]))

/-- **Transcendence from the reduction**: if the reduction modulo `p` of an integer series is
transcendental over `𝔽_p[X]`, then the series is transcendental over `ℚ[X]`. -/
theorem transcendental_of_transcendental_map_zmod (p : ℕ) [Fact p.Prime] {G : ℤ⟦X⟧}
    (h : Transcendental (ZMod p)[X] (G.map (Int.castRingHom (ZMod p)))) :
    Transcendental ℚ[X] (G.map (Int.castRingHom ℚ)) := by
  have hZ : Transcendental ℤ[X] G := by
    rw [transcendental_iff]
    intro P hP
    set ψ := Int.castRingHom ℤ_[p] with hψ
    have hred : LinearIndependent (ZMod p)[X] fun i : ℕ ↦
        ((G.map ψ) ^ i).map (PadicInt.toZMod (p := p)) := by
      have hcomp : (G.map ψ).map (PadicInt.toZMod (p := p)) = G.map (Int.castRingHom (ZMod p)) := by
        rw [← RingHom.comp_apply, ← PowerSeries.map_comp]
        congr 2
        exact RingHom.ext_int _ _
      simp only [map_pow, hcomp]
      have hind := (Polynomial.basisMonomials (ZMod p)[X]).linearIndependent.map'
        (aeval (R := (ZMod p)[X]) (G.map (Int.castRingHom (ZMod p)))).toLinearMap
        (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 h))
      convert hind using 1
      ext1 i
      simp [Polynomial.coe_basisMonomials]
    have hli := PowerSeries.linearIndependent_of_linearIndependent_map _ hred
    have hrel : ∑ i ∈ Finset.range (P.natDegree + 1),
        (P.coeff i).map ψ • (G.map ψ) ^ i = 0 := by
      have h1 := congrArg (PowerSeries.map ψ) hP
      rw [aeval_eq_sum_range, map_sum, map_zero] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [polynomial_smul_eq_coe_mul, polynomial_smul_eq_coe_mul, map_mul, map_pow,
        Polynomial.polynomial_map_coe]
    refine AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_)
    rw [coeff_zero]
    refine Polynomial.map_injective ψ (RingHom.injective_int ψ) ?_
    rw [Polynomial.map_zero]
    rcases lt_or_ge i (P.natDegree + 1) with hi | hi
    · exact linearIndependent_iff'.1 hli _ _ hrel i (Finset.mem_range.2 hi)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by lia), Polynomial.map_zero]
  exact transcendental_map_intCast_rat hZ

end PowerSeries
