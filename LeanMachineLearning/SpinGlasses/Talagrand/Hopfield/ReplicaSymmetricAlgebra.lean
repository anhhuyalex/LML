/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# From the cavity relations to the replica-symmetric equations (Talagrand (4.188)–(4.192))

Talagrand, *Spin Glasses*, Section 4.6. If `ρ ≃ α + β r (1 - q) + β (ρ - r)` (4.189) and
`r ≃ α q + β (ρ - r) q + β r (1 - q)` (4.190) with errors at most `ε`, then
`(ρ - r)(1 - β (1 - q)) ≃ α (1 - q)` (4.191) with error `2 ε` and
`r (1 - β (1 - q))² ≃ α q` (4.192) with error `(1 + 4 β) ε` when `|q| ≤ 1` and `β ≥ 0`.

* `abs_replicaSymmetric_sub_le`: both conclusions.
-/

@[expose] public section

namespace SpinGlasses

/-- **Talagrand (4.189)–(4.190) ⇒ (4.191)–(4.192).** For reals with `0 ≤ β`, `|q| ≤ 1`,
`|ρ - (α + β r (1 - q) + β (ρ - r))| ≤ ε` and `|r - (α q + β (ρ - r) q + β r (1 - q))| ≤ ε`:
`|(ρ - r)(1 - β (1 - q)) - α (1 - q)| ≤ 2 ε` and `|r (1 - β (1 - q))² - α q| ≤ (1 + 4 β) ε`. -/
theorem abs_replicaSymmetric_sub_le {α β q ρ r ε : ℝ} (hβ : 0 ≤ β) (hq : |q| ≤ 1)
    (hρ : |ρ - (α + β * r * (1 - q) + β * (ρ - r))| ≤ ε)
    (hr : |r - (α * q + β * (ρ - r) * q + β * r * (1 - q))| ≤ ε) :
    |(ρ - r) * (1 - β * (1 - q)) - α * (1 - q)| ≤ 2 * ε ∧
    |r * (1 - β * (1 - q)) ^ 2 - α * q| ≤ (1 + 4 * β) * ε := by
  set D := 1 - β * (1 - q) with hD
  set e₁ := (ρ - r) * D - α * (1 - q) with he₁
  set e₂ := r * D - α * q - β * (ρ - r) * q with he₂
  have h₁ : e₁ = (ρ - (α + β * r * (1 - q) + β * (ρ - r))) -
      (r - (α * q + β * (ρ - r) * q + β * r * (1 - q))) := by
    simp only [he₁, hD]; ring
  have h₂ : e₂ = r - (α * q + β * (ρ - r) * q + β * r * (1 - q)) := by
    simp only [he₂, hD]; ring
  have he₁le : |e₁| ≤ 2 * ε := by
    rw [h₁]
    calc _ ≤ |ρ - (α + β * r * (1 - q) + β * (ρ - r))| +
          |r - (α * q + β * (ρ - r) * q + β * r * (1 - q))| := abs_sub _ _
      _ ≤ 2 * ε := by linarith
  have he₂le : |e₂| ≤ ε := h₂ ▸ hr
  refine ⟨he₁le, ?_⟩
  have hid : r * D ^ 2 - α * q = β * q * e₁ + D * e₂ := by
    simp only [he₁, he₂, hD]; ring
  have hq1 : |1 - q| ≤ 2 := by
    calc |1 - q| ≤ |(1 : ℝ)| + |q| := abs_sub _ _
      _ ≤ 2 := by rw [abs_one]; linarith
  have hDle : |D| ≤ 1 + 2 * β := by
    calc |D| ≤ |(1 : ℝ)| + |β * (1 - q)| := abs_sub _ _
      _ = 1 + β * |1 - q| := by rw [abs_one, abs_mul, abs_of_nonneg hβ]
      _ ≤ 1 + 2 * β := by nlinarith
  have hε : 0 ≤ ε := (abs_nonneg _).trans he₂le
  rw [hid]
  calc |β * q * e₁ + D * e₂| ≤ |β * q * e₁| + |D * e₂| := abs_add_le _ _
    _ = β * |q| * |e₁| + |D| * |e₂| := by rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hβ]
    _ ≤ β * 1 * (2 * ε) + (1 + 2 * β) * ε := by
        gcongr
    _ = (1 + 4 * β) * ε := by ring

end SpinGlasses
