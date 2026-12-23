/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.SKTBasisAlgebra
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Rectangular difference identities for overlaps (Talagrand Section 1.11, Eqs. (1.345), (1.348))

This module unifies rectangular sums of two-index quantities across Sections 1.8, 1.10 and 1.11,
without introducing a wrapper definition:
* Exact cancellation of the single-type $T_\ell$ and global $T$ components of $R_{\ell,\ell'} - q$,
  proving $U_J = T_{2u-1,2v-1} - T_{2u-1,2v} - T_{2u,2v-1} + T_{2u,2v}$ (Eq. (1.345)).
* Decomposition into the truncated rectangular sum and the last-spin factor:
  $U_J = U_J^- + (N+1)^{-1} \eta_J$ (Eq. (1.348)).
-/

@[expose] public section

open scoped BigOperators Real

namespace SpinGlasses

variable {α β : Type*} [AddCommGroup β]

/-- **Talagrand's Eq. (1.345): The exact cancellation of $T_\ell$ and $T$ in $U_J$.**
For any decomposition $R(x, y) - q = T_{x, y} + T_x + T_y + T$, the rectangular difference
$(R x₁ y₁ - q) - (R x₂ y₁ - q) - (R x₁ y₂ - q) + (R x₂ y₂ - q)$
equals $T_{x₁ y₁} - T_{x₂ y₁} - T_{x₁ y₂} + T_{x₂ y₂}$. -/
theorem rect_overlap_sub_q_eq_rect_T (R T_pair : α → α → β) (T_single : α → β)
    (T_global q : β)
    (hdecomp : ∀ x y, R x y - q = T_pair x y + T_single x + T_single y + T_global)
    (x₁ x₂ y₁ y₂ : α) :
    (R x₁ y₁ - q) - (R x₂ y₁ - q) - (R x₁ y₂ - q) + (R x₂ y₂ - q) =
      T_pair x₁ y₁ - T_pair x₂ y₁ - T_pair x₁ y₂ + T_pair x₂ y₂ := by
  rw [hdecomp x₁ y₁, hdecomp x₂ y₁, hdecomp x₁ y₂, hdecomp x₂ y₂]
  abel

/-- **Talagrand's Eq. (1.348): Decomposition of the full rectangular sum into truncated plus spin.**
If $R(x, y) = R^-(x, y) + (N+1)^{-1} \varepsilon(x) \varepsilon(y)$, then
$(R x₁ y₁ - R x₂ y₁ - R x₁ y₂ + R x₂ y₂) =
  (R^- x₁ y₁ - R^- x₂ y₁ - R^- x₁ y₂ + R^- x₂ y₂) +
  (N+1)^{-1} (\varepsilon x₁ - \varepsilon x₂)(\varepsilon y₁ - \varepsilon y₂)$. -/
theorem rect_overlap_eq_truncated_add_spin (N : ℕ) (R R_trunc : α → α → ℝ) (ε : α → ℝ)
    (hsplit : ∀ x y, R x y = R_trunc x y + ((N + 1 : ℝ)⁻¹) * (ε x * ε y))
    (x₁ x₂ y₁ y₂ : α) :
    R x₁ y₁ - R x₂ y₁ - R x₁ y₂ + R x₂ y₂ =
      R_trunc x₁ y₁ - R_trunc x₂ y₁ - R_trunc x₁ y₂ + R_trunc x₂ y₂ +
        ((N + 1 : ℝ)⁻¹) * ((ε x₁ - ε x₂) * (ε y₁ - ε y₂)) := by
  have h1 := hsplit x₁ y₁
  have h2 := hsplit x₂ y₁
  have h3 := hsplit x₁ y₂
  have h4 := hsplit x₂ y₂
  linarith

/-- A product of squared differences of `k` pairs of signs is at most `4 ^ k`. -/
theorem prod_units_sub_sq_le {ι κ : Type*} (ε : ι → ℤˣ) (x y : κ → ι) (Λ : Finset κ) :
    ∏ v ∈ Λ, ((ε (x v) : ℝ) - (ε (y v) : ℝ)) ^ 2 ≤ 4 ^ Λ.card := by
  have h (v : κ) : ((ε (x v) : ℝ) - (ε (y v) : ℝ)) ^ 2 ≤ 4 := by
    have h1 := Int.units_cast_sq (R := ℝ) (ε (x v))
    have h2 := Int.units_cast_sq (R := ℝ) (ε (y v))
    nlinarith [sq_nonneg ((ε (x v) : ℝ) + (ε (y v) : ℝ))]
  rw [← Finset.prod_const]
  gcongr with v _
  exact h v

/-- A product of differences of hypercube coordinates has absolute value at most
`2 ^ (number of factors)`. -/
theorem abs_prod_units_sub_le_two_pow {ι : Type*} [Fintype ι] (a b : ι → ℤˣ) :
    |∏ w : ι, (((a w : ℤ) : ℝ) - ((b w : ℤ) : ℝ))| ≤ 2 ^ Fintype.card ι := by
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ _w : ι, (2 : ℝ) := by
      gcongr with w _
      exact (abs_sub _ _).trans (by norm_num [abs_unit_intCast])
    _ = _ := by simp

end SpinGlasses
