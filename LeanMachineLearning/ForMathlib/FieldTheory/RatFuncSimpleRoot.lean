/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.FieldTheory.RatFunc.Specialization
public import TauCeti.RingTheory.MvPowerSeries.Log
import LeanMachineLearning.ForMathlib.RingTheory.MvPowerSeries.CurryLog

/-!
# Dividing a regular rational function by a polynomial with a simple root

## Main results

* `TauCeti.RationalSpecialization.exists_mul_eq_of_regularEval_eq_zero`: a rational function regular
  at `t` which vanishes there is the product of a polynomial `p` with a simple root at `t` and a
  function regular at `t`.
* `TauCeti.RationalSpecialization.exists_eq_mul_coeff_logOf`: a simple pole of a power series over
  the rational functions, in the first degree where it occurs, passes to its logarithm.
-/

public section

open Polynomial

namespace TauCeti.RationalSpecialization

variable {K : Type*} [Field K] {t : K}

/-- A function regular at `t` which vanishes at `t` is divisible, among the functions regular at
`t`, by every polynomial with a simple root at `t`. -/
theorem exists_mul_eq_of_regularEval_eq_zero {p : K[X]} (hp : p.IsRoot t)
    (hp' : p.derivative.eval t ≠ 0) {f : regularSubring t} (hf : regularEval t f = 0) :
    ∃ a : regularSubring t,
      (⟨algebraMap K[X] (RatFunc K) p, algebraMap_mem_regularSubring t p⟩ : regularSubring t) * a =
        f := by
  obtain ⟨h, hh⟩ := dvd_iff_isRoot.2 hp
  have hht : h.eval t ≠ 0 := by
    simpa [hh, derivative_mul] using hp'
  have hunit : IsUnit (⟨algebraMap K[X] (RatFunc K) h, algebraMap_mem_regularSubring t h⟩ :
      regularSubring t) :=
    isUnit_iff_regularEval_ne_zero.2 (by rwa [regularEval_algebraMap])
  have hker : f ∈ RingHom.ker (regularEval t) := hf
  rw [ker_regularEval, Ideal.mem_span_singleton'] at hker
  obtain ⟨g, hg⟩ := hker
  obtain ⟨u, hu⟩ := hunit.exists_right_inv
  refine ⟨g * u, ?_⟩
  have hsplit : (⟨algebraMap K[X] (RatFunc K) p, algebraMap_mem_regularSubring t p⟩ :
      regularSubring t) =
      ⟨algebraMap K[X] (RatFunc K) (X - C t), algebraMap_mem_regularSubring t _⟩ *
        ⟨algebraMap K[X] (RatFunc K) h, algebraMap_mem_regularSubring t h⟩ :=
    Subtype.ext (by simp [hh])
  rw [hsplit, ← hg]
  linear_combination (g * ⟨algebraMap K[X] (RatFunc K) (X - C t),
    algebraMap_mem_regularSubring t _⟩) * hu

/-- **A first simple pole passes to the logarithm**: let `p` have a simple root at `t`, and let
`p` times the coefficients of `Q`, with constant coefficient one, be regular at `t` through degree
`N`, with values `P` vanishing below degree `N`. Then the same holds for `log Q` in degree `N`, with
the same value. -/
theorem exists_eq_mul_coeff_logOf {σ : Type*} [CharZero K] {p : K[X]} (hp : p.IsRoot t)
    (hp' : p.derivative.eval t ≠ 0) {Q : MvPowerSeries σ (RatFunc K)}
    (hQ : MvPowerSeries.constantCoeff Q = 1) {P : (σ →₀ ℕ) → K} {N : ℕ} (hN : N ≠ 0)
    (h : ∀ d : σ →₀ ℕ, d.degree ≤ N → ∃ y : regularSubring t,
      (y : RatFunc K) = algebraMap K[X] (RatFunc K) p * MvPowerSeries.coeff d Q ∧
        regularEval t y = P d)
    (hP : ∀ d : σ →₀ ℕ, d.degree < N → P d = 0) {D : σ →₀ ℕ} (hD : D.degree = N) :
    ∃ f : regularSubring t,
      (f : RatFunc K) =
        algebraMap K[X] (RatFunc K) p * MvPowerSeries.coeff D (MvPowerSeries.logOf Q) ∧
      regularEval t f = P D := by
  let _ : Algebra ℚ (regularSubring t) :=
    ((algebraMap K (regularSubring t)).comp (algebraMap ℚ K)).toAlgebra
  have hp0 : algebraMap K[X] (RatFunc K) p ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).2 fun h0 ↦ hp' (by simp [h0])
  set c : regularSubring t :=
    ⟨algebraMap K[X] (RatFunc K) p, algebraMap_mem_regularSubring t p⟩ with hc
  have hc0 : regularEval t c = 0 := by
    rw [hc, regularEval_algebraMap]
    exact hp
  have hlow (d : σ →₀ ℕ) (hd : d.degree < N) :
      ∃ z, (regularSubring t).subtype z = MvPowerSeries.coeff d Q := by
    obtain ⟨y, hy, hyP⟩ := h d hd.le
    obtain ⟨z, hz⟩ := exists_mul_eq_of_regularEval_eq_zero hp hp' (hyP.trans (hP d hd))
    refine ⟨z, mul_left_cancel₀ hp0 ?_⟩
    rw [← hy, ← hz]
    rfl
  obtain ⟨z, hz⟩ :=
    MvPowerSeries.exists_coeff_logOf_eq_add (regularSubring t).subtype hQ hN hlow hD
  obtain ⟨y, hy, hyP⟩ := h D hD.le
  refine ⟨y + c * z, ?_, ?_⟩
  · rw [hz, mul_add, ← hy]
    rfl
  · rw [map_add, map_mul, hc0, zero_mul, add_zero, hyP]

end TauCeti.RationalSpecialization

/-- `1 - X ^ n` is a unit of the rational functions for `n ≠ 0`. -/
theorem RatFunc.isUnit_one_sub_X_pow {K : Type*} [Field K] {n : ℕ} (hn : n ≠ 0) :
    IsUnit (1 - RatFunc.X ^ n : RatFunc K) := by
  refine (sub_ne_zero.2 fun h ↦ hn ?_).isUnit
  have : (Polynomial.X ^ n : Polynomial K) = 1 :=
    RatFunc.algebraMap_injective K (by simpa using h.symm)
  simpa using congrArg Polynomial.natDegree this
