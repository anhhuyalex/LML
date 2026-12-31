/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.FixedPoint
public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.PoissonOperators
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.LintegralPowJensen
import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.SamplingOperatorCharFun
public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.CavityOperators
public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.CavityRatios

/-!
# Theorem 7.1.2 with the Poisson formulas (7.9)-(7.10)

The library proves Theorem 7.1.2 for operators defined by their approximation properties (7.82)
and (7.87) (`existsUnique_assignment_fixedPoint_and_tendsto`). The book defines the operators by the
Poisson formulas (7.9) and (7.10), here `poissonRowOperator` and `poissonColumnOperator`. This file
proves that both definitions give the same laws and deduces the theorem as the book states it.

## Main statements

* `IsColumnRatioLimitLaw.eq_poissonColumnOperator`, `isColumnRatioLimitLaw_poissonColumnOperator`:
  on laws with a finite second moment, (7.87) characterizes the operator `B` of (7.10).
* `IsRowRatioLimitLaw.eq_poissonRowOperator`, `exists_isRowRatioLimitLaw_poissonRowOperator`: on
  laws on `[0, 1]` with a lower bound on the mean, (7.82) characterizes the operator `A` of (7.9).
* `existsUnique_poissonOperator_fixedPoint_and_tendsto`: **Theorem 7.1.2** for the operators
  (7.9) and (7.10). The uniqueness is among all solutions of the explicit equations.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], (7.9)-(7.12), Theorem 7.1.2.
-/

public section

open TauCeti

open Filter MeasureTheory Real Set Topology
open scoped EmbeddingSum ENNReal SpinGlasses.Assignment

namespace SpinGlasses

variable {α β : ℝ}

/-! ### The two definitions of the operators agree -/

/-- **The operator `B` of (7.87) is the operator `B` of (7.10).** If `ν` is a probability measure on
`[0, ∞)` with a finite second moment and `μ = B(ν)` in the sense of (7.87), then `μ` is the law of
`1 / (1 + ∑ᵢ Yᵢ exp (-β ξᵢ))` for a Poisson process `ξ` of rate one and independent marks `Yᵢ` of
law `ν`. -/
theorem IsColumnRatioLimitLaw.eq_poissonColumnOperator (hβ : 0 < β) {ν μ : Measure ℝ}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hνs : ν (Ici (0 : ℝ)) = 1)
    (hν2 : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ν ≠ ⊤) (hB : IsColumnRatioLimitLaw β ν μ) :
    μ = poissonColumnOperator β ν := by
  have h0 : ∀ᵐ y ∂ν, 0 ≤ y := (mem_ae_iff_prob_eq_one measurableSet_Ici).2 hνs
  have h1 : Integrable (fun y => y) ν :=
    integrable_of_lintegral_enorm_rpow_ne_top aestronglyMeasurable_id one_le_two hν2
  have : IsProbabilityMeasure ((markedPoissonSumLaw (β / 1) ν).map ENNReal.toReal) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hcf := charFun_map_toReal_markedPoissonSumLaw hβ one_pos h0 h1
  rw [hB.eq_map_inv_one_add hβ hνs hν2 hcf, poissonColumnOperator_eq_map_inv_one_add hβ h0 h1 hcf]

/-- The Poisson operator `B` of (7.10) has the approximation property (7.87), for every law on
`[0, ∞)` with a finite second moment. -/
theorem isColumnRatioLimitLaw_poissonColumnOperator (hβ : 0 < β) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hνs : ν (Ici (0 : ℝ)) = 1) (hν2 : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ν ≠ ⊤) :
    IsColumnRatioLimitLaw β ν (poissonColumnOperator β ν) := by
  obtain ⟨μ, _, -, hB⟩ := (exists_isColumnRatioLimitLaw hβ).1 hνs hν2
  rwa [← hB.eq_poissonColumnOperator hβ hνs hν2]

/-- **The operator `A` of (7.82) is the operator `A` of (7.9).** If `μ` is a probability measure on
`[0, 1]` with a positive mean, at least `α₀ / 4`, and `ν = A(μ)` in the sense of (7.82), then `ν` is
the law of `1 / ∑ᵢ Yᵢ exp (-β ξᵢ / (1 + α))` for a Poisson process `ξ` of rate one and independent
marks `Yᵢ` of law `μ`. -/
theorem IsRowRatioLimitLaw.eq_poissonRowOperator {α₀ κ K₁ L₁ L₂ : ℝ} (hα : 0 < α)
    (hκ : 1 + α ≤ κ) (hβ : 0 < β) {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμs : μ (Icc (0 : ℝ) 1) = 1) (hμ0 : 0 < ∫ x, x ∂μ)
    (hμm : α₀ / 4 ≤ ∫ x, x ∂μ) (hA : IsRowRatioLimitLaw α α₀ κ β K₁ L₁ L₂ μ ν) :
    ν = poissonRowOperator α β μ := by
  have hμ_ae : ∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 1 := (mem_ae_iff_prob_eq_one measurableSet_Icc).2 hμs
  have h0 : ∀ᵐ y ∂μ, 0 ≤ y := hμ_ae.mono fun _ h => h.1
  have h1 : Integrable (fun y => y) μ := integrable_id_of_measure_Icc hμs
  have hα1 : 0 < 1 + α := by positivity
  have : IsProbabilityMeasure ((markedPoissonSumLaw (β / (1 + α)) μ).map ENNReal.toReal) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hcf := charFun_map_toReal_markedPoissonSumLaw hβ hα1 h0 h1
  rw [hA.eq_map_inv hα hκ hβ hμs hμ0 hμm hcf, poissonRowOperator_eq_map_inv hα1 hβ h0 h1 hcf]

/-- The Poisson operator `A` of (7.9) has the approximation property (7.82), for `β ≤ α₀ / 160` and
every law on `[0, 1]` with mean at least `α₀ / 4`. The constants depend only on `α`, `α₀`
and `κ`. -/
theorem exists_isRowRatioLimitLaw_poissonRowOperator (α₀ κ : ℝ) (hα : 0 < α) (hα₀ : 0 < α₀)
    (hκ : 1 + α ≤ κ) :
    ∃ K₁ L₁ L₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ L₁ ∧ 0 ≤ L₂ ∧ ∀ {β : ℝ}, 0 < β → β ≤ α₀ / 160 →
      ∀ {μ : Measure ℝ} [IsProbabilityMeasure μ], μ (Icc (0 : ℝ) 1) = 1 → α₀ / 4 ≤ ∫ x, x ∂μ →
        IsRowRatioLimitLaw α α₀ κ β K₁ L₁ L₂ μ (poissonRowOperator α β μ) := by
  obtain ⟨K₁, L₁, L₂, C₄, hK₁, hL₁, hL₂, -, h⟩ := exists_isRowRatioLimitLaw α α₀ κ hα hα₀ hκ
  refine ⟨K₁, L₁, L₂, hK₁, hL₁, hL₂, fun {β} hβ0 hβ {μ} _ hμs hμm => ?_⟩
  obtain ⟨ν, _, -, -, hA⟩ := (h hβ0 hβ).1 hμs hμm
  rwa [← hA.eq_poissonRowOperator hα hκ hβ0 hμs (by linarith) hμm]

/-! ### Theorem 7.1.2 -/

/-- **Talagrand, Theorem 7.1.2, with the operators `A` and `B` of (7.9) and (7.10).** For every
`α > 0` there is `β₀ > 0` such that the following holds for every `β ∈ (0, β₀]`, with
`M(N) = ⌊N(1 + α)⌋` and the weights `a(i, j) = exp (-β N c(i, j))`.

1. There are a probability measure `μ` on `[0, 1]` and a probability measure `ν` on `[0, ∞)` with
   `∫ x dμ = α / (1 + α)`, `μ = B(ν)` and `ν = A(μ)`, which is (7.11). Here `A` and `B` are
   `poissonRowOperator α β` and `poissonColumnOperator β`.
2. The pair is unique. A second solution `(μ₂, ν₂)` is compared without any condition on supports or
   moments: these follow from the equations.
3. The laws of the cavity ratios converge, which is (7.12): `L(u_{N, M(N)}(j)) → μ` uniformly in
   the column `j`, and `L(w_{N, M(N)}(i)) → ν` uniformly in the row `i`. The suprema are over
   finitely many columns (rows), and they are `0` if there are none. The limit for one column, or
   for any selection `j(N)` of columns, follows with `le_iSup`.

Differences from the book:
* The book writes `β ≤ β(α)`. The range has to exclude `β ≤ 0`. There the sum in (7.9) is infinite
  for every `μ ≠ δ₀`, so `ν = A(μ) = δ₀` and `B(ν) = δ₁`, which has mean `1`; hence (7.11) has no
  solution.
* The Poisson sums are computed in `[0, ∞]` with `1 / ∞ = 0`, because for some laws `η` on `[0, ∞)`
  the sum in (7.10) is infinite. `A(δ₀)`, which the book leaves undefined, is set to `δ₀`. Neither
  convention matters at a solution of (7.11), where both sums are finite and that in (7.9) is
  positive.
* The convergence is in the quadratic transport cost, which is stronger than the convergence in law
  of (7.12). The book states it for the last column and the last row.

The proof transfers `existsUnique_assignment_fixedPoint_and_tendsto`, where `A` and `B` are given by
(7.82) and (7.87). For the uniqueness, (7.82) holds for the Poisson operator `A` at `μ₂`. This gives
`ν₂ = A(μ₂)` a finite second moment, so that (7.87) holds for the Poisson operator `B` at `ν₂`. -/
theorem existsUnique_poissonOperator_fixedPoint_and_tendsto (hα : 0 < α) :
    ∃ β₀ > 0, ∀ β ∈ Ioc 0 β₀, ∃ μ ν : Measure ℝ,
      IsProbabilityMeasure μ ∧ μ (Icc (0 : ℝ) 1) = 1 ∧
      IsProbabilityMeasure ν ∧ ν (Ici (0 : ℝ)) = 1 ∧
      ∫ x, x ∂μ = α / (1 + α) ∧ μ = poissonColumnOperator β ν ∧ ν = poissonRowOperator α β μ ∧
      (∀ μ₂ ν₂ : Measure ℝ, IsProbabilityMeasure ν₂ → ∫ x, x ∂μ₂ = α / (1 + α) →
        μ₂ = poissonColumnOperator β ν₂ → ν₂ = poissonRowOperator α β μ₂ → μ₂ = μ ∧ ν₂ = ν) ∧
      Tendsto (fun N : ℕ => ⨆ j : Fin ⌊(N : ℝ) * (1 + α)⌋₊,
        transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
          (weightMatrixLaw[Fin N, Fin ⌊(N : ℝ) * (1 + α)⌋₊, β * N].map fun a =>
            colRatio[a](Finset.univ, Finset.univ, j)) μ) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ => ⨆ i : Fin N, transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
        (weightMatrixLaw[Fin N, Fin ⌊(N : ℝ) * (1 + α)⌋₊, β * N].map fun a =>
          rowRatio[a](Finset.univ, Finset.univ, i)) ν) atTop (𝓝 0) := by
  have hα₀ : 0 < min α 1 := lt_min hα one_pos
  have hmean := (min_one_div_four_lt_div_one_add hα).le
  obtain ⟨K₀, L₀, L₀', -, -, -, β₁, hβ₁, hfix⟩ := existsUnique_assignment_fixedPoint_and_tendsto hα
  obtain ⟨K, L, L', -, -, -, hP⟩ :=
    exists_isRowRatioLimitLaw_poissonRowOperator (min α 1) (1 + α) hα hα₀ le_rfl
  refine ⟨min β₁ (min α 1 / 160), by positivity, fun β ⟨hβ0, hβ⟩ => ?_⟩
  obtain ⟨hβ1, hβ160⟩ := le_min_iff.1 hβ
  obtain ⟨μ, ν, hμp, hμs, hμm, hνp, hνs, hν2, hA, hB, huniq, -, -, hu, hw⟩ := hfix β ⟨hβ0, hβ1⟩
  refine ⟨μ, ν, hμp, hμs, hνp, hνs, hμm, hB.eq_poissonColumnOperator hβ0 hνs hν2.ne,
    hA.eq_poissonRowOperator hα le_rfl hβ0 hμs (hμm ▸ by positivity) (hμm ▸ hmean),
    fun μ₂ ν₂ _ hμ₂m hμ₂ hν₂ => ?_, hu, hw⟩
  -- The supports follow from the equations, and the second moment of `ν₂` from (7.82) at `μ₂`.
  have hμ₂p : IsProbabilityMeasure μ₂ := hμ₂ ▸ inferInstance
  have hμ₂s : μ₂ (Icc (0 : ℝ) 1) = 1 := hμ₂ ▸ poissonColumnOperator_Icc β ν₂
  have hν₂s : ν₂ (Ici (0 : ℝ)) = 1 := hν₂ ▸ poissonRowOperator_Ici α β μ₂
  have hA₂ : IsRowRatioLimitLaw α (min α 1) (1 + α) β K L L' μ₂ ν₂ := by
    rw [hν₂]; exact hP hβ0 hβ160 hμ₂s (hμ₂m ▸ hmean)
  have hν₂2 := lintegral_enorm_sq_lt_top_of_isRowRatioLimitLaw
    ((min_le_right α 1).trans (by norm_num)) (by linarith) hβ0 hβ160 hμ₂s hA₂
  have hB₂ : IsColumnRatioLimitLaw β ν₂ μ₂ := by
    rw [hμ₂]; exact isColumnRatioLimitLaw_poissonColumnOperator hβ0 hν₂s hν₂2.ne
  exact huniq K L L' μ₂ ν₂ hμ₂p hμ₂s hμ₂m inferInstance hA₂ hB₂

end SpinGlasses
