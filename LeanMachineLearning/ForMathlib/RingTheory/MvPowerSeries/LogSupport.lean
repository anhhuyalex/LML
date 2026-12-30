/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.RingTheory.MvPowerSeries.Log
public import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# The support of the logarithm of a multivariate power series

With one variable for each bond, the logarithm of a partition function is a cluster expansion for
two formal reasons. Its coefficient at a monomial only sees the variables of that monomial, as
setting the others to zero commutes with the logarithm. And the logarithm of a product of series
in separate sets of variables has no mixed terms.

## Main results

* `MvPowerSeries.killCompl_logOf`: setting variables to zero commutes with the logarithm.
* `MvPowerSeries.coeff_logOf_rename_mul_rename_eq_zero`: no mixed terms.
* `MvPowerSeries.coeff_moebius_logOf_sum_prod_X_eq_zero`: the Möbius transform at `C` of the
  logarithm of a partition function with one variable per bond only has monomials using every bond
  of `C`.

## References

* Jinzheng Li, Yuqi Li, Yidi Qi, Hao-Yu Sun, *Differential transcendence and non-holonomicity of the
  three-dimensional Ising model*, arXiv:2612.02396, the first paragraph of the proof of Lemma A.2.
-/

public section

namespace MvPowerSeries

variable {σ σ₁ σ₂ τ A : Type*} [CommRing A] [Algebra ℚ A]

/-- Setting the variables outside the range of `e` to zero commutes with the logarithm. Hence the
coefficient of `logOf f` at a monomial only depends on the terms of `f` in its variables. -/
theorem killCompl_logOf (e : σ ↪ τ) {f : MvPowerSeries τ A} (hf : constantCoeff f = 1) :
    killCompl e (logOf f) = logOf (killCompl e f) := by
  have hf' : constantCoeff (killCompl e f) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_killCompl, Finsupp.embDomain_zero,
      coeff_zero_eq_constantCoeff_apply, hf]
  ext x
  rw [coeff_killCompl, logOf_def, logOf_def,
    PowerSeries.coeff_subst (.of_constantCoeff_zero (by simp [hf])),
    PowerSeries.coeff_subst (.of_constantCoeff_zero (by simp [hf']))]
  refine finsum_congr fun d ↦ ?_
  rw [← coeff_killCompl, map_pow, map_sub, map_one]

/-- The logarithm of a product of series in the variables of `σ₁` and of `σ₂` has no monomial
which uses variables not coming from a single one of the two. -/
theorem coeff_logOf_rename_mul_rename_eq_zero (e₁ : σ₁ ↪ τ) (e₂ : σ₂ ↪ τ)
    {f : MvPowerSeries σ₁ A} {g : MvPowerSeries σ₂ A} (hf : constantCoeff f = 1)
    (hg : constantCoeff g = 1) {x : τ →₀ ℕ} (h₁ : x ∉ Set.range (Finsupp.mapDomain e₁))
    (h₂ : x ∉ Set.range (Finsupp.mapDomain e₂)) :
    coeff x (logOf (rename e₁ f * rename e₂ g)) = 0 := by
  rw [logOf_mul (by rwa [constantCoeff_rename]) (by rwa [constantCoeff_rename]), map_add,
    rename_eq_subst, rename_eq_subst, logOf_subst (.X_comp _) hf, logOf_subst (.X_comp _) hg,
    ← rename_eq_subst, ← rename_eq_subst, coeff_rename_eq_zero _ _ h₁,
    coeff_rename_eq_zero _ _ h₂, add_zero]

/-- **Every bond of a cluster appears.** With one variable per bond, the Möbius transform at the
set of bonds `C` of the logarithm of the partition function `∑ A ⊆ T, w A * ∏ e ∈ A, X e` has no
monomial which misses a bond of `C`. -/
theorem coeff_moebius_logOf_sum_prod_X_eq_zero [DecidableEq σ] {w : Finset σ → A} (hw : w ∅ = 1)
    {C : Finset σ} {x : σ →₀ ℕ} {i : σ} (hi : i ∈ C) (hx : x i = 0) :
    coeff x (∑ T ∈ C.powerset, ((-1 : ℤ) ^ (C \ T).card) •
      logOf (∑ S ∈ T.powerset, MvPowerSeries.C (w S) * ∏ e ∈ S, X e)) = 0 := by
  set P : Finset σ → MvPowerSeries σ A :=
    fun T ↦ ∑ S ∈ T.powerset, MvPowerSeries.C (w S) * ∏ e ∈ S, X e
  let ι : {j // j ≠ i} ↪ σ := .subtype _
  have hP (T : Finset σ) : constantCoeff (P T) = 1 := by
    rw [map_sum, Finset.sum_eq_single ∅]
    · simp [hw]
    · intro S _ hS
      obtain ⟨e, he⟩ := Finset.nonempty_of_ne_empty hS
      rw [map_mul, map_prod, Finset.prod_eq_zero he (constantCoeff_X e), mul_zero]
    · simp
  have hkill (T : Finset σ) : killCompl ι (P (insert i T)) = killCompl ι (P T) := by
    rw [map_sum, map_sum]
    refine (Finset.sum_subset (Finset.powerset_mono.2 (Finset.subset_insert i T))
      fun S hS hS' ↦ ?_).symm
    have hiS : i ∈ S := by
      by_contra h
      rw [Finset.mem_powerset, Finset.subset_insert_iff_of_notMem h] at hS
      exact hS' (Finset.mem_powerset.2 hS)
    have h0 : killCompl (R := A) ι (X i) = 0 := killCompl_X_eq_zero (by simp [ι])
    rw [map_mul, map_prod, Finset.prod_eq_zero hiS h0, mul_zero]
  have hx' : x ∈ Set.range (Finsupp.embDomain ι) := by
    refine ⟨x.subtypeDomain _, ?_⟩
    ext j
    rcases eq_or_ne j i with rfl | hj
    · rw [hx, Finsupp.embDomain_of_notMem_range]
      simp [ι]
    · exact Finsupp.embDomain_apply_self ι _ ⟨j, hj⟩
  have hcoeff (T : Finset σ) : coeff x (logOf (P (insert i T))) = coeff x (logOf (P T)) := by
    obtain ⟨y, rfl⟩ := hx'
    rw [← coeff_killCompl, ← coeff_killCompl, killCompl_logOf ι (hP _),
      killCompl_logOf ι (hP _), hkill]
  obtain ⟨D, hiD, rfl⟩ : ∃ D, i ∉ D ∧ C = insert i D :=
    ⟨C.erase i, Finset.notMem_erase i C, (Finset.insert_erase hi).symm⟩
  rw [map_sum, Finset.sum_powerset_insert hiD, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun T hT ↦ ?_
  have hiT : i ∉ T := fun h ↦ hiD (Finset.mem_powerset.1 hT h)
  have hsd : insert i D \ T = insert i (D \ insert i T) := by grind
  have hsd' : insert i D \ insert i T = D \ insert i T := by grind
  rw [map_zsmul, map_zsmul, hcoeff, hsd, hsd', Finset.card_insert_of_notMem (by simp),
    pow_succ, mul_neg_one, neg_smul, neg_add_cancel]

end MvPowerSeries
