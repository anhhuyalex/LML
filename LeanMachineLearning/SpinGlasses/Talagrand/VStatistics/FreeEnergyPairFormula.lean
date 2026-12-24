/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyEndpoints
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyFormula
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyPairEstimate

/-!
# Section 5.5: the unconditional `q`-derivative and `q`-formula for `p*_{N,M}` (5.102)

The pair-product estimate `exists_abs_pairProduct_sub_rAQ_le` removes the hypothesis `hpair` of
`FreeEnergyFormula`.

## Main declarations

* `SpinGlasses.exists_hasDerivAt_pStar_q_add_le`: (5.102), `|∂_q p* + r(α, q)/2| ≤ K / √(N+1)`.
* `SpinGlasses.exists_abs_pStar_sub_formula_le`: the integrated form with the value (5.103) at
  `q = 1`, `|p*(q) - (α²/2 E u + (1/2) ∫_q^1 r(α, x) dx)| ≤ K / √(N+1)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped SpinGlasses.FreeEnergyNotation SpinGlasses.FieldEnergyNotation
  SpinGlasses.StdGaussianNotation

namespace SpinGlasses

/-- **(5.102).** For `0 < q < 1`, `p*_{N,M}` is differentiable at `q` with
`|∂p*/∂q + r(α, q)/2| ≤ K / √(N+1)`, `α = M/(N+1)`. -/
theorem exists_hasDerivAt_pStar_q_add_le :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
      PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → (∀ x y, u x y = u y x) → 1 ≤ D →
      ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {N M : ℕ} {α : ℝ}, α = M / ((N : ℝ) + 1) →
      c₀ * (α * D) ≤ 1 → ∀ {q : ℝ}, q ∈ Ioo (0 : ℝ) 1 →
      ∃ d : ℝ, HasDerivAt (fun q' : ℝ => pStar[N, M, u, q']) d q ∧
        |d + rAQ[u, α, q] / 2| ≤ Kc / √((N : ℝ) + 1) := by
  obtain ⟨c₀, hc₀, H⟩ := exists_abs_pairProduct_sub_rAQ_le
  refine ⟨max c₀ (4 * Real.exp 4), lt_max_of_lt_left hc₀,
    fun {u w w₁ w₂ w₁₁ w₁₂ w₂₂ D} hu hsymm hD1 => ?_⟩
  obtain ⟨Kc, hKc, H'⟩ := H hu hsymm hD1
  refine ⟨Kc / 2, by positivity, fun {N M α} hα hc {q} hq => ?_⟩
  have hD : 0 ≤ D := hu.toPairPotential.D_nonneg
  have hα0 : 0 ≤ α * D := mul_nonneg (by rw [hα]; positivity) hD
  have hc' : c₀ * (α * D) ≤ 1 := (mul_le_mul_of_nonneg_right (le_max_left _ _) hα0).trans hc
  obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_pStar_q_add_le_of_pairProduct hu.toPairPotential
    (α := α) hq (H' hα hc' (Ioo_subset_Icc_self hq))
  exact ⟨d, hd, hd'.trans_eq (by ring)⟩

/-- **The formula for `p*` in `q`, (5.102) integrated with (5.103).** For `q ∈ [0, 1]`,
`|p*_{N,M}(q) - (α²/2 E u(z, z') + (1/2) ∫_q^1 r(α, x) dx)| ≤ K / √(N+1)`, `α = M/(N+1)`. -/
theorem exists_abs_pStar_sub_formula_le :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
      PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → (∀ x y, u x y = u y x) → 1 ≤ D →
      ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {N M : ℕ} {α : ℝ}, α = M / ((N : ℝ) + 1) →
      c₀ * (α * D) ≤ 1 → ∀ {q : ℝ}, q ∈ Icc (0 : ℝ) 1 →
      |pStar[N, M, u, q] - (α ^ 2 / 2 * ∫ z : ℝ, ∫ z' : ℝ, u z z' ∂γ ∂γ +
          1 / 2 * ∫ x in q..1, rAQ[u, α, x])| ≤ Kc / √((N : ℝ) + 1) := by
  obtain ⟨c₀, hc₀, H⟩ := exists_abs_pairProduct_sub_rAQ_le
  refine ⟨max c₀ (4 * Real.exp 4), lt_max_of_lt_left hc₀,
    fun {u w w₁ w₂ w₁₁ w₁₂ w₂₂ D} hu hsymm hD1 => ?_⟩
  obtain ⟨Kc, hKc, H'⟩ := H hu hsymm hD1
  have hP := hu.toPairPotential
  have hD : 0 ≤ D := hP.D_nonneg
  refine ⟨Kc / 2 + D, by positivity, fun {N M α} hα hc {q} hq => ?_⟩
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hαD0 : 0 ≤ α * D := mul_nonneg hα0 hD
  have hc4' : 4 * Real.exp 4 * (α * D) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hαD0).trans hc
  have hc4 : 4 * Real.exp 4 * α * D ≤ 1 := by rwa [mul_assoc]
  have hc' : c₀ * (α * D) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hαD0).trans hc
  have hpair : ∀ x ∈ Ioo (0 : ℝ) 1,
      |𝔼ξ₂⟨decoupledPairProduct N M w x z τ⟩[z, τ : Fin M;
        pairFieldEnergy (1 / ((N : ℝ) + 1)) u, x] - rAQ[u, α, x]| ≤ Kc / √((N : ℝ) + 1) :=
    fun x hx => H' hα hc' (Ioo_subset_Icc_self hx)
  have h1 := hu.abs_pStar_sub_integral_rAQ_le hα0 hc4 hpair hq
  have hα2 : α ≤ 2 := le_two_of_mul_mul_le_one two_le_four_mul_exp_four hα0 hD1 hc4'
  have hone := abs_pStar_one_sub_le (N := N) (M := M) hP.measurable_uncurry hP.abs_le hα.ge hα2
  rw [← hα, sub_self α, mul_zero, zero_add] at hone
  have hs : 1 / ((N : ℝ) + 1) * D ≤ D / √((N : ℝ) + 1) := by
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left hD (Real.sqrt_pos.2 (by positivity))
      (Real.sqrt_le_self_iff.2 (Or.inr (le_add_of_nonneg_left N.cast_nonneg)))
  have e : (Kc / 2 + D) / √((N : ℝ) + 1) = 1 / 2 * (Kc / √((N : ℝ) + 1)) + D / √((N : ℝ) + 1) := by
    ring
  rw [e]
  rw [abs_le] at h1 hone ⊢
  constructor <;> linarith [h1.1, h1.2, hone.1, hone.2]

end SpinGlasses
