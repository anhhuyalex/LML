/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.RingTheory.MvPowerSeries.Log
public import Mathlib.RingTheory.MvPowerSeries.Rename

/-!
# The support of the logarithm of a multivariate power series

With one variable for each bond, the logarithm of a partition function is a cluster expansion for
two formal reasons. Its coefficient at a monomial only sees the variables of that monomial, as
setting the others to zero commutes with the logarithm. And the logarithm of a product of series
in separate sets of variables has no mixed terms.

## Main results

* `MvPowerSeries.killCompl_logOf`: setting variables to zero commutes with the logarithm.
* `MvPowerSeries.coeff_logOf_rename_mul_rename_eq_zero`: no mixed terms.

## References

* Zhiyuan Li, Peijun Li, Kuo Qi, Wenli Sun, *Geometry and formal convergence of the
  three-dimensional Ising free-energy*, arXiv:2612.02396, the first paragraph of the proof of
  Lemma A.2.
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

end MvPowerSeries
