/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import TauCeti.Algebra.BigOperators.Finset.NormalizeWeights

/-!
# Derivative of normalized product weights

A single incoming factor varying affinely gives a centered derivative after normalization.
At the reference point every factor is shared by all labels, and the weight vector has sum one.
The other factors and any common nonzero prefactor cancel.

## Main result

* `TauCeti.hasDerivAt_normalizeWeights_mul_prod_ite`: the derivative under a single-factor
  perturbation.
-/

@[expose] public section

open Finset

namespace TauCeti

/-- In a normalized product of weights, a single affine factor contributes its slope minus the
weighted mean slope, divided by its value at zero. The other factors may vary with their index. -/
theorem hasDerivAt_normalizeWeights_mul_prod_ite {𝕜 ι κ : Type*} [NontriviallyNormedField 𝕜]
    [Fintype ι] [DecidableEq κ] {T : Finset κ} {k₀ : κ} (hk₀ : k₀ ∈ T)
    {n : ι → 𝕜} (hn : ∑ i, n i = 1) (d : κ → 𝕜) (hd : ∀ k ∈ T, d k ≠ 0)
    {e : 𝕜} (he : e ≠ 0) (v : ι → 𝕜) (a : ι) :
    HasDerivAt (fun y => normalizeWeights
      (fun i => n i * e * ∏ k ∈ T, (d k + if k = k₀ then v i * y else 0)) a)
      (n a * (v a - ∑ i, n i * v i) / d k₀) 0 := by
  have hprod (i : ι) (y : 𝕜) :
      (∏ k ∈ T, (d k + if k = k₀ then v i * y else 0)) =
        (d k₀ + v i * y) * ∏ k ∈ T.erase k₀, d k := by
    rw [← mul_prod_erase _ _ hk₀, ite_eq_left rfl]
    congr 1
    exact prod_congr rfl fun k hk => by simp [ne_of_mem_erase hk]
  have hscale : e * ∏ k ∈ T.erase k₀, d k ≠ 0 :=
    mul_ne_zero he (prod_ne_zero_iff.2 fun k hk => hd k (mem_of_mem_erase hk))
  have hrewrite (y : 𝕜) : normalizeWeights
      (fun i => n i * e * ∏ k ∈ T, (d k + if k = k₀ then v i * y else 0)) a =
        normalizeWeights (fun i => n i * (d k₀ + v i * y)) a := by
    simp_rw [hprod, show ∀ i, n i * e * ((d k₀ + v i * y) * ∏ k ∈ T.erase k₀, d k) =
      (e * ∏ k ∈ T.erase k₀, d k) * (n i * (d k₀ + v i * y)) from fun i => by ring,
      normalizeWeights_const_mul hscale]
  have hsum (y : 𝕜) : ∑ i, n i * (d k₀ + v i * y) = d k₀ + (∑ i, n i * v i) * y := by
    simp only [mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul, hn, one_mul]
  simp only [hrewrite, normalizeWeights_apply, hsum]
  have h := ((((hasDerivAt_id (0 : 𝕜)).const_mul (v a)).const_add (d k₀)).const_mul (n a)).div
    (((hasDerivAt_id (0 : 𝕜)).const_mul (∑ i, n i * v i)).const_add (d k₀))
    (by simpa using hd k₀ hk₀)
  refine h.congr_deriv ?_
  simp only [id, mul_zero, add_zero, mul_one]
  field_simp [hd k₀ hk₀]

end TauCeti
