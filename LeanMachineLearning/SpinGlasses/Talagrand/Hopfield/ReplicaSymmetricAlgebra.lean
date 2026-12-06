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
* `abs_replicaSymmetric_sub_le_of_cavity`: the same conclusions from the cavity relations for
  `ε¹ x(σ¹)`, `ε¹ x(σ²)` and `ε¹ε²` together with Lemma 4.6.2, i.e. the book's derivation of
  (4.189)–(4.190).
-/

@[expose] public section

namespace SpinGlasses

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Talagrand (4.189)–(4.190) ⇒ (4.191)–(4.192).** For `0 ≤ β`, `|q| ≤ 1`,
`|ρ - (α + β r (1 - q) + β (ρ - r))| ≤ ε` and `|r - (α q + β (ρ - r) q + β r (1 - q))| ≤ ε`:
`|(ρ - r)(1 - β (1 - q)) - α (1 - q)| ≤ 2 ε` and `|r (1 - β (1 - q))² - α q| ≤ (1 + 4 β) ε`. -/
theorem abs_replicaSymmetric_sub_le {α β q ρ r ε : R} (hβ : 0 ≤ β) (hq : |q| ≤ 1)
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
    calc |1 - q| ≤ |(1 : R)| + |q| := abs_sub _ _
      _ ≤ 2 := by rw [abs_one]; linarith
  have hDle : |D| ≤ 1 + 2 * β := by
    calc |D| ≤ |(1 : R)| + |β * (1 - q)| := abs_sub _ _
      _ = 1 + β * |1 - q| := by rw [abs_one, abs_mul, abs_of_nonneg hβ]
      _ ≤ 1 + 2 * β := by nlinarith
  have hε : 0 ≤ ε := (abs_nonneg _).trans he₂le
  rw [hid]
  calc |β * q * e₁ + D * e₂| ≤ |β * q * e₁| + |D * e₂| := abs_add_le _ _
    _ = β * |q| * |e₁| + |D| * |e₂| := by rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hβ]
    _ ≤ β * 1 * (2 * ε) + (1 + 2 * β) * ε := by
        gcongr
    _ = (1 + 4 * β) * ε := by ring

/-- **Talagrand, Lemma 4.6.2 and (4.186)–(4.187) ⇒ (4.191)–(4.192).** Suppose
`ρ = α - δ + X₁` and `r = (α - δ) q + X₂` (Lemma 4.6.2 with `α - δ = (M - 1)/N`), and the cavity
relations `|X₁ - β r (1 - I) - β (ρ - r)| ≤ ε`, `|X₂ - β r (1 - I) - β (ρ - r) I| ≤
(1 + |β (ρ - r)|) ε` and `|q - I| ≤ ε` hold, where `I` stands for `E th² Y`. If `0 ≤ β`, `|q| ≤ 1`,
`0 ≤ r ≤ ρ ≤ K` and `|δ| ≤ d`, then (4.191) holds with error `2 E` and (4.192) with error
`(1 + 4β) E`, where `E = d + (1 + 3 β K) ε`. -/
theorem abs_replicaSymmetric_sub_le_of_cavity {α β q ρ r I X₁ X₂ δ d ε K : R} (hβ : 0 ≤ β)
    (hq : |q| ≤ 1) (hr : 0 ≤ r) (hrρ : r ≤ ρ) (hρK : ρ ≤ K) (hδ : |δ| ≤ d)
    (hρ : ρ = α - δ + X₁) (hr' : r = (α - δ) * q + X₂)
    (h₁ : |X₁ - β * r * (1 - I) - β * (ρ - r)| ≤ ε)
    (h₂ : |X₂ - β * r * (1 - I) - β * (ρ - r) * I| ≤ (1 + |β * (ρ - r)|) * ε)
    (hI : |q - I| ≤ ε) :
    |(ρ - r) * (1 - β * (1 - q)) - α * (1 - q)| ≤ 2 * (d + (1 + 3 * β * K) * ε) ∧
    |r * (1 - β * (1 - q)) ^ 2 - α * q| ≤ (1 + 4 * β) * (d + (1 + 3 * β * K) * ε) := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans hI
  have hρr : |β * (ρ - r)| ≤ β * K := by
    rw [abs_mul, abs_of_nonneg hβ, abs_of_nonneg (sub_nonneg.2 hrρ)]
    exact mul_le_mul_of_nonneg_left (by linarith) hβ
  have hβr : |β * r * (q - I)| ≤ β * K * ε := by
    rw [abs_mul, abs_mul, abs_of_nonneg hβ, abs_of_nonneg hr]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hrρ.trans hρK) hβ) hI (abs_nonneg _)
      (mul_nonneg hβ (hr.trans (hrρ.trans hρK)))
  have hβρr : |β * (ρ - r) * (I - q)| ≤ β * K * ε := by
    rw [abs_mul, abs_sub_comm I q]
    exact mul_le_mul hρr hI (abs_nonneg _) (mul_nonneg hβ (hr.trans (hrρ.trans hρK)))
  have hδq : |δ * q| ≤ d := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg δ) hq).trans hδ
  have h₂' : |X₂ - β * r * (1 - I) - β * (ρ - r) * I| ≤ (1 + β * K) * ε :=
    h₂.trans (mul_le_mul_of_nonneg_right (by linarith) hε)
  refine abs_replicaSymmetric_sub_le hβ hq ?_ ?_
  · have hid : ρ - (α + β * r * (1 - q) + β * (ρ - r)) =
        (X₁ - β * r * (1 - I) - β * (ρ - r)) - δ + β * r * (q - I) := by
      rw [hρ]; ring
    rw [hid]
    calc _ ≤ |X₁ - β * r * (1 - I) - β * (ρ - r) - δ| + |β * r * (q - I)| := abs_add_le _ _
      _ ≤ |X₁ - β * r * (1 - I) - β * (ρ - r)| + |δ| + |β * r * (q - I)| := by
          gcongr; exact abs_sub _ _
      _ ≤ d + (1 + 3 * β * K) * ε := by nlinarith [mul_nonneg hβ (hr.trans (hrρ.trans hρK))]
  · have hid : r - (α * q + β * (ρ - r) * q + β * r * (1 - q)) =
        (X₂ - β * r * (1 - I) - β * (ρ - r) * I) - δ * q + β * r * (q - I) +
          β * (ρ - r) * (I - q) := by
      rw [hr']; ring
    rw [hid]
    calc _ ≤ |X₂ - β * r * (1 - I) - β * (ρ - r) * I - δ * q + β * r * (q - I)| +
          |β * (ρ - r) * (I - q)| := abs_add_le _ _
      _ ≤ |X₂ - β * r * (1 - I) - β * (ρ - r) * I| + |δ * q| + |β * r * (q - I)| +
          |β * (ρ - r) * (I - q)| := by
          gcongr
          exact (abs_add_le _ _).trans (by gcongr; exact abs_sub _ _)
      _ ≤ d + (1 + 3 * β * K) * ε := by nlinarith [mul_nonneg hβ (hr.trans (hrρ.trans hρK))]

end SpinGlasses
