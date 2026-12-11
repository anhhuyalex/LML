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

namespace SpinGlasses

local notation "γ" => gaussianReal 0 1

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
  have hint : Integrable (Function.uncurry u) (Measure.prod γ γ) :=
    Integrable.of_bound hP.measurable_uncurry.aestronglyMeasurable D
      (ae_of_all _ fun p => (Real.norm_eq_abs _).trans_le (hP.abs_le p.1 p.2))
  have h2 := pStar_one (N := N) (M := M) (u := u) hint
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ∫ z : ℝ, ∫ z' : ℝ, u z z' ∂γ ∂γ := ⟨_, rfl⟩
  have hEp : ∫ p, u p.1 p.2 ∂(Measure.prod γ γ) = E := by
    rw [hE]
    exact integral_prod (fun p : ℝ × ℝ => u p.1 p.2) hint
  have hEb : |E| ≤ D := by
    rw [hE]
    exact abs_integral_le_of_forall_abs_le γ fun z =>
      abs_integral_le_of_forall_abs_le γ fun z' => hP.abs_le z z'
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = 1 / ((N : ℝ) + 1) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hcdef]; positivity
  have hc1 : c ≤ 1 := by
    rw [hcdef, div_le_one (by positivity)]
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have hα2 : α ≤ 2 := le_two_of_mul_mul_le_one two_le_four_mul_exp_four hα0 hD1 hc4'
  have hcoef : (↑(M * (M - 1)) : ℝ) / (2 * ((N : ℝ) + 1) ^ 2) = α * (α - c) / 2 := by
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp [hα]
    rw [Nat.cast_mul, Nat.cast_sub hM, hα, hcdef]
    push_cast
    field_simp
  rw [hcoef, hEp] at h2
  have hone : |pStar[N, M, u, 1] - α ^ 2 / 2 * E| ≤ c * D := by
    rw [h2, ← sub_mul, abs_mul]
    refine mul_le_mul ?_ hEb (abs_nonneg _) hc0.le
    have hd : α * (α - c) / 2 - α ^ 2 / 2 = -(α * c / 2) := by ring
    rw [hd, abs_neg, abs_of_nonneg (by positivity)]
    nlinarith [mul_nonneg hc0.le (sub_nonneg.2 hα2)]
  have hsq : c ≤ √c := Real.le_sqrt_of_sq_le (by nlinarith)
  have hs : √c = 1 / √((N : ℝ) + 1) := by
    rw [hcdef, Real.sqrt_div' _ (by positivity)]
    simp
  have hfin : |pStar[N, M, u, q] - (α ^ 2 / 2 * E + 1 / 2 * ∫ x in q..1, rAQ[u, α, x])| ≤
      (Kc / 2 + D) * √c := by
    have e : pStar[N, M, u, q] - (α ^ 2 / 2 * E + 1 / 2 * ∫ x in q..1, rAQ[u, α, x]) =
        (pStar[N, M, u, q] - (pStar[N, M, u, 1] + 1 / 2 * ∫ x in q..1, rAQ[u, α, x])) +
          (pStar[N, M, u, 1] - α ^ 2 / 2 * E) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have hK : Kc / √((N : ℝ) + 1) = Kc * √c := by rw [hs]; ring
    rw [hK] at h1
    nlinarith [mul_le_mul_of_nonneg_right hsq hD]
  rw [hE] at hfin
  rw [hs, mul_one_div] at hfin
  exact hfin

end SpinGlasses
