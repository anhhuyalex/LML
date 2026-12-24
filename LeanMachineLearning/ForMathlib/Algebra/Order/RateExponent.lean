/-
Copyright (c) 2026 the LeanMachineLearning contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanMachineLearning contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Optimal exponent of a bias–variance rate

A risk of order `n ^ (-γ)` with `γ = min γ_B γ_V`, `γ_B = min (A t) ((B - 1) t + q)` and
`γ_V = 1 - t` is optimized over the exponents `t` and `q`.

## Main results

* `min_bias_variance_exponent_le`: the exponent is at most `A / (A + 1)`.
* `div_add_one_le_min_bias_variance_exponent_iff`: it equals `A / (A + 1)` exactly when
  `t = 1 / (A + 1)` and `q ≥ (A - B + 1) / (A + 1)`.

## References

* L. Defilippis, B. Loureiro and T. Misiakiewicz, *Dimension-free deterministic equivalents and
  scaling laws for random feature regression*, NeurIPS (2024).
* B. Loureiro, *Statistical physics of two-layer neural networks*, HDR thesis (2025),
  Corollaries 2.3.1 and 2.3.2. There `A = 2 α (r ∧ 1)`, `B = 2 α (r ∧ 1 / 2)` and
  `t = ℓ / α ∧ q ∧ 1`, so that the minimal width exponent is
  `q⋆ = 1 - α (2 r ∧ 1) / (2 α (r ∧ 1) + 1)`.
-/

public section

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {A B t q : K}

/-- **The optimal rate**: the bias and variance exponents `A t` and `1 - t` cannot both exceed
`A / (A + 1)`. -/
theorem min_bias_variance_exponent_le (hA : 0 < A) (B t q : K) :
    min (min (A * t) ((B - 1) * t + q)) (1 - t) ≤ A / (A + 1) := by
  have h1 : (0 : K) < A + 1 := by linarith
  rw [le_div_iff₀ h1]
  have h2 := (min_le_left (min (A * t) ((B - 1) * t + q)) (1 - t)).trans (min_le_left _ _)
  have h3 := min_le_right (min (A * t) ((B - 1) * t + q)) (1 - t)
  nlinarith [mul_le_mul_of_nonneg_left h3 hA.le]

/-- **The exponents which achieve the optimal rate**, in particular the minimal width
`(A - B + 1) / (A + 1)`. -/
theorem div_add_one_le_min_bias_variance_exponent_iff (hA : 0 < A) :
    A / (A + 1) ≤ min (min (A * t) ((B - 1) * t + q)) (1 - t) ↔
      t = (A + 1)⁻¹ ∧ (A - B + 1) / (A + 1) ≤ q := by
  have h1 : (0 : K) < A + 1 := by linarith
  have h2 : A / (A + 1) = 1 - (A + 1)⁻¹ := by field_simp; ring
  have h3 : A / (A + 1) = A * (A + 1)⁻¹ := div_eq_mul_inv _ _
  have h4 : (A - B + 1) / (A + 1) = A / (A + 1) - (B - 1) * (A + 1)⁻¹ := by
    field_simp; ring
  rw [le_min_iff, le_min_iff]
  constructor
  · rintro ⟨⟨hb, hq⟩, hv⟩
    have ht : t = (A + 1)⁻¹ := le_antisymm (by linarith)
      (le_of_mul_le_mul_left (h3 ▸ hb) hA)
    subst ht
    exact ⟨rfl, by linarith⟩
  · rintro ⟨rfl, hq⟩
    exact ⟨⟨h3.le, by linarith⟩, h2.le⟩
