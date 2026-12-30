/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.Order
public import TauCeti.RingTheory.MvPowerSeries.Log
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# Coefficients of the logarithm of multivariate power series

## Main definitions

* `MvPowerSeries.curryRingHom`: a series in `n + 1` variables as a series in the last `n`, with
  coefficients series in the first one.

## Main results

* `MvPowerSeries.coeff_coeff_logOf_curry`: the logarithm commutes with `curryRingHom`.
* `MvPowerSeries.coeff_logOf_eq_add_coeff_sub`: if two series agree in degrees less than `N`,
  their logarithms differ in degree `N` by their difference.
* `MvPowerSeries.exists_coeff_logOf_eq_add`: if the coefficients of `g` of degree less than `N` lie
  in a subring, then in degree `N` the logarithm differs from `g` by an element of the subring.
-/

public section

open Finset

namespace MvPowerSeries

variable {R : Type*} [CommRing R] {n : ℕ}

/-- A power series in `n + 1` variables as a power series in the last `n` variables whose
coefficients are power series in the first one. -/
noncomputable def curryRingHom (R : Type*) [CommRing R] (n : ℕ) :
    MvPowerSeries (Fin (n + 1)) R →+* MvPowerSeries (Fin n) (PowerSeries R) where
  toFun f d := PowerSeries.mk fun k ↦ coeff (d.cons k) f
  map_one' := by
    classical
    ext d k
    change PowerSeries.coeff k (PowerSeries.mk fun k ↦ coeff (d.cons k) 1) =
      PowerSeries.coeff k (coeff d 1)
    rw [PowerSeries.coeff_mk, coeff_one, coeff_one]
    have h : d.cons k = 0 ↔ k = 0 ∧ d = 0 := by
      constructor
      · intro h
        exact ⟨by simpa using DFunLike.congr_fun h 0,
          Finsupp.ext fun i ↦ by simpa using DFunLike.congr_fun h i.succ⟩
      · rintro ⟨rfl, rfl⟩
        exact Finsupp.cons_zero_zero
    simp only [h]
    by_cases hd : d = 0 <;> by_cases hk : k = 0 <;> simp [hd, hk, PowerSeries.coeff_one]
  map_mul' f g := by
    classical
    ext d k
    have key (f : MvPowerSeries (Fin (n + 1)) R) (d : Fin n →₀ ℕ) (k : ℕ) :
        coeff (d.cons k) f = coeff d (PowerSeries.coeff k (finSuccEquiv R n f)) :=
      (coeff_coeff_finSuccEquiv f).symm
    change PowerSeries.coeff k (PowerSeries.mk fun k ↦ coeff (d.cons k) (f * g)) =
      PowerSeries.coeff k (coeff d
        ((show MvPowerSeries (Fin n) (PowerSeries R) from
            fun d ↦ PowerSeries.mk fun k ↦ coeff (d.cons k) f) *
          show MvPowerSeries (Fin n) (PowerSeries R) from
            fun d ↦ PowerSeries.mk fun k ↦ coeff (d.cons k) g))
    rw [PowerSeries.coeff_mk, key, map_mul, PowerSeries.coeff_mul, map_sum, coeff_mul, map_sum]
    refine (sum_congr rfl fun q _ ↦ coeff_mul (R := R) ..).trans
      (sum_comm.trans (sum_congr rfl fun p _ ↦ ?_))
    rw [PowerSeries.coeff_mul]
    refine sum_congr rfl fun q _ ↦ ?_
    rw [← key, ← key]
    change _ = PowerSeries.coeff q.1 (PowerSeries.mk fun k ↦ coeff (p.1.cons k) f) *
      PowerSeries.coeff q.2 (PowerSeries.mk fun k ↦ coeff (p.2.cons k) g)
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  map_zero' := by
    ext d k
    change PowerSeries.coeff k (PowerSeries.mk fun k ↦ coeff (d.cons k) 0) = _
    simp
  map_add' f g := by
    ext d k
    change PowerSeries.coeff k (PowerSeries.mk fun k ↦ coeff (d.cons k) (f + g)) =
      PowerSeries.coeff k (PowerSeries.mk (fun k ↦ coeff (d.cons k) f) +
        PowerSeries.mk fun k ↦ coeff (d.cons k) g)
    simp

@[simp]
theorem coeff_coeff_curryRingHom (f : MvPowerSeries (Fin (n + 1)) R) (d : Fin n →₀ ℕ) (k : ℕ) :
    PowerSeries.coeff k (coeff d (curryRingHom R n f)) = coeff (d.cons k) f :=
  PowerSeries.coeff_mk k fun k ↦ coeff (d.cons k) f

variable [Algebra ℚ R]

/-- The logarithm commutes with separating one variable. -/
theorem coeff_coeff_logOf_curry {f : MvPowerSeries (Fin (n + 1)) R} (hf : constantCoeff f = 1)
    (hf' : constantCoeff (curryRingHom R n f) = 1) (d : Fin n →₀ ℕ) (k : ℕ) :
    PowerSeries.coeff k (coeff d (logOf (curryRingHom R n f))) = coeff (d.cons k) (logOf f) := by
  have h : PowerSeries.HasSubst (f - 1) := .of_constantCoeff_zero (by simp [hf])
  have h' : PowerSeries.HasSubst (curryRingHom R n f - 1) :=
    .of_constantCoeff_zero (by simp [hf'])
  rw [logOf_def, logOf_def, PowerSeries.coeff_subst h', PowerSeries.coeff_subst h]
  refine (map_finsum (PowerSeries.coeff k).toAddMonoidHom
    (PowerSeries.coeff_subst_finite h' _ d)).trans (finsum_congr fun j ↦ ?_)
  change PowerSeries.coeff k (PowerSeries.coeff j (PowerSeries.log (PowerSeries R)) • _) = _
  have hpow : (curryRingHom R n f - 1) ^ j = curryRingHom R n ((f - 1) ^ j) := by
    rw [map_pow, map_sub, map_one]
  rw [PowerSeries.coeff_log, PowerSeries.coeff_log, hpow, smul_eq_mul, smul_eq_mul]
  split_ifs
  · rw [zero_mul, map_zero, zero_mul]
  · rw [IsScalarTower.algebraMap_apply ℚ R (PowerSeries R), PowerSeries.algebraMap_eq,
      PowerSeries.coeff_C_mul, coeff_coeff_curryRingHom]

/-- **The logarithm in the lowest degree of a difference**: if `g` and `h`, the second with
constant coefficient one, agree in degrees less than `N`, then in degree `N` their logarithms
differ by
`g - h`. -/
theorem coeff_logOf_eq_add_coeff_sub {σ : Type*} {g h : MvPowerSeries σ R}
    (h1 : constantCoeff h = 1) {N : ℕ} (hN : N ≠ 0)
    (horder : (N : ℕ∞) ≤ (g - h).order) {D : σ →₀ ℕ} (hD : D.degree = N) :
    coeff D (logOf g) = coeff D (logOf h) + coeff D (g - h) := by
  classical
  have hD0 : D ≠ 0 := fun h0 ↦ hN (by rw [← hD, h0, map_zero])
  set w := (g - h) * invOfUnit h 1 with hw
  have hinv : h * invOfUnit h 1 = 1 := mul_invOfUnit h 1 (by simpa using h1)
  have hgw : g = h * (1 + w) := by
    rw [hw]
    linear_combination -(g - h) * hinv
  have hworder : (N : ℕ∞) ≤ w.order :=
    horder.trans (le_add_right le_rfl |>.trans le_order_mul)
  have hw0 : constantCoeff w = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    refine coeff_of_lt_order (lt_of_lt_of_le ?_ hworder)
    rw [map_zero]
    exact_mod_cast Nat.pos_of_ne_zero hN
  have h1w : constantCoeff (1 + w) = 1 := by rw [map_add, map_one, hw0, add_zero]
  -- no monomial below `D` occurs in `w`, so `log (1 + w)` starts with `w`
  have hlogw : coeff D (logOf (1 + w)) = coeff D w := by
    rw [coeff_logOf_eq_coeff h1w hD0, map_add, coeff_one, ite_eq_right hD0, zero_add]
    intro e he he0
    rw [map_add, coeff_one, ite_eq_right he0, zero_add]
    refine coeff_of_lt_order (lt_of_lt_of_le ?_ hworder)
    have := Finsupp.degree_strictMono he
    exact_mod_cast (hD ▸ this : e.degree < N)
  have hwD : coeff D w = coeff D (g - h) := by
    have : w = (g - h) + (g - h) * (invOfUnit h 1 - 1) := by rw [hw]; ring
    rw [this, map_add, add_eq_left]
    refine coeff_of_lt_order (lt_of_lt_of_le ?_ le_order_mul)
    have h3 : (1 : ℕ∞) ≤ (invOfUnit h 1 - 1).order := by
      refine one_le_order_iff_constCoeff_eq_zero.2 ?_
      rw [map_sub, map_one, constantCoeff_invOfUnit, inv_one, Units.val_one, sub_self]
    refine lt_of_lt_of_le ?_ (add_le_add horder h3)
    rw [hD]
    exact_mod_cast Nat.lt_succ_self N
  conv_lhs => rw [hgw]
  rw [logOf_mul h1 h1w, map_add, hlogw, hwD]

/-- **The first coefficient of the logarithm outside a subring**: let the coefficients of `g` of
degree less than `N` come from `A` through `φ`, with constant coefficient one. Then in degree `N`
the coefficient of the logarithm is that of `g` up to an element coming from `A`. -/
theorem exists_coeff_logOf_eq_add {σ A : Type*} [CommRing A] [Algebra ℚ A] (φ : A →+* R)
    {g : MvPowerSeries σ R} (hg : constantCoeff g = 1) {N : ℕ} (hN : N ≠ 0)
    (hlow : ∀ d : σ →₀ ℕ, d.degree < N → ∃ a, φ a = coeff d g) {D : σ →₀ ℕ} (hD : D.degree = N) :
    ∃ a, coeff D (logOf g) = coeff D g + φ a := by
  classical
  choose! c hc using hlow
  -- the series of the coefficients of degree less than `N`
  let G : MvPowerSeries σ A := fun d ↦ if d = 0 then 1 else if d.degree < N then c d else 0
  have hG : constantCoeff G = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_apply]
    simp [G]
  have h1 : constantCoeff (map φ G) = 1 := by rw [constantCoeff_map, hG, map_one]
  have horder : (N : ℕ∞) ≤ (g - map φ G).order := by
    refine le_order fun d hd ↦ ?_
    have hd' : d.degree < N := by exact_mod_cast hd
    change coeff d g - φ (if d = 0 then 1 else if d.degree < N then c d else 0) = 0
    split_ifs with h0
    · rw [h0, coeff_zero_eq_constantCoeff_apply, hg, map_one, sub_self]
    · rw [hc d hd', sub_self]
  have hD0 : D ≠ 0 := fun h0 ↦ hN (by rw [← hD, h0, map_zero])
  have hGD : coeff D (map φ G) = 0 := by
    change φ (if D = 0 then 1 else if D.degree < N then c D else 0) = 0
    rw [ite_eq_right hD0, ite_eq_right (by omega : ¬D.degree < N), map_zero]
  refine ⟨coeff D (logOf G), ?_⟩
  rw [coeff_logOf_eq_add_coeff_sub h1 hN horder hD, map_sub, hGD, sub_zero, ← map_logOf φ hG,
    coeff_map, add_comm]

end MvPowerSeries
