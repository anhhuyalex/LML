/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.ColumnRatioLogLimit
import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.FixedPoint
import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.FreeEnergyAnnealedBound
public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.FreeEnergyTelescoping
import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.RatioSmallBall
import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.RowRatioLimitLaw
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.JensenLog
import LeanMachineLearning.ForMathlib.Topology.Order.TendstoISupBot
public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.CavityOperators
public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.CavityRatios
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.LintegralPowJensen

/-!
# Free energy of the assignment problem (Talagrand, Theorem 7.1.4)

Let `M(N) = ⌊N(1 + α)⌋` and let `Z_N` be the partition function at the scale `β N`. Talagrand's
(7.13) states that `(1 / N) E log Z_N` tends to `-(1 + α) ∫ log dμ - ∫ log dν` for the pair `(μ, ν)`
of Theorem 7.1.2. This file proves that the printed formula is false, and it reduces the corrected
formula to one limit, the limit of the mean energy. `EnergyLimit.lean` proves that limit.

1. **The printed formula is false.** The printed right-hand side is at least `A(α, β) + 2 - m E_ν x`
   with `m = α / β` and `A(α, β) = (1 + α) log (1 + α) - α log α - 1 - log β`. The first moment of
   `ν = A(μ)` satisfies `m E_ν x ≤ 4/3 + m e^{-3m/4} / (m/2 - 1)`, so for `β ≤ α / 4` the printed
   value exceeds the annealed upper bound `A(α, β)` by a positive constant.
2. **The corrected formula.** The telescoping sum over `N` has a third term, which comes from the
   change of the weight scale from `β n` to `β (n + 1)`. The book drops this term.

## Main statements

* `SpinGlasses.add_two_sub_mul_integral_le_neg_mul_integral_log_sub_integral_log`: the lower bound
  for the printed right-hand side.
* `SpinGlasses.not_tendsto_freeEnergy_of_isRowRatioLimitLaw`: the printed formula fails for every
  `μ` on `(0, 1]` with mean `α / (1 + α)` and `ν = A(μ)`.
* `SpinGlasses.not_tendsto_freeEnergy_of_fixedPoint`,
  `SpinGlasses.not_tendsto_freeEnergy_fixedPoint`:
  the printed formula fails for the pair of Theorem 7.1.2.
* `SpinGlasses.tendsto_assignment_freeEnergy_of_fixedPoint_and_energy_limit`: the corrected formula
  if `β` times the mean total cost converges at the scales `β n` and `β (n + 1)`.

The other parts of the proof are in `FreeEnergyAnnealedBound.lean` (the upper bound),
`RowSumNegativeMoment.lean` and `RowRatioLimitLaw.lean` (the first moment of `ν`),
`FreeEnergyTelescoping.lean` (the telescoping sum), `RatioSmallBall.lean` and
`ColumnRatioLogLimit.lean` (the limits of `E log u` and `E log w`).

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Theorem 7.1.4 and
  Section 7.6.
-/

public section

open TauCeti

open Finset MeasureTheory ProbabilityTheory Real Filter Topology
open scoped EmbeddingSum ENNReal SpinGlasses.Assignment

namespace SpinGlasses

variable {α α₀ κ β K₁ L₁ L₂ : ℝ} {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-! ### The printed formula (7.13) is false -/

/-- **A lower bound for the printed right-hand side of (7.13).** Let `α, β > 0`. Let `μ` have the
mean `α / (1 + α)`, let `μ` and `ν` be carried by `(0, ∞)`, and let `x` and `log x` be integrable
for both. Then, with `A(α, β) = (1 + α) log (1 + α) - α log α - 1 - log β`,
`-(1 + α) ∫ log x dμ - ∫ log x dν ≥ A(α, β) + 2 - (α / β) ∫ x dν`. The proof uses the tangent line
of `log` at the mean of `μ` and at `β / α`. -/
theorem add_two_sub_mul_integral_le_neg_mul_integral_log_sub_integral_log
    (hα : 0 < α) (hβ : 0 < β)
    (hμ_pos : ∀ᵐ x ∂μ, 0 < x) (hμ_int : Integrable (fun x : ℝ => x) μ)
    (hμ_log : Integrable (fun x : ℝ => log x) μ) (hμ_mean : ∫ x, x ∂μ = α / (1 + α))
    (hν_pos : ∀ᵐ x ∂ν, 0 < x) (hν_int : Integrable (fun x : ℝ => x) ν)
    (hν_log : Integrable (fun x : ℝ => log x) ν) :
    ((1 + α) * log (1 + α) - α * log α - 1 - log β) + 2 - (α / β) * (∫ x, x ∂ν) ≤
      -(1 + α) * (∫ x, log x ∂μ) - ∫ x, log x ∂ν := by
  have hp : 0 < α / (1 + α) := by positivity
  have hm : 0 < α / β := by positivity
  have h1 := integral_log_le_log_add_integral_div_sub_one hp hμ_pos hμ_int hμ_log
  rw [hμ_mean, div_self hp.ne', add_sub_cancel_right, log_div hα.ne' (by positivity)] at h1
  have h2 := integral_log_le_log_add_integral_div_sub_one (inv_pos.2 hm) hν_pos hν_int hν_log
  rw [log_inv, div_inv_eq_mul, log_div hα.ne' hβ.ne'] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 + α by positivity)
  linarith

/-- **The printed formula (7.13) fails under a bound on the first moment of `ν`.** Let
`0 < β ≤ α / 4`, let `μ` and `ν` be as in
`add_two_sub_mul_integral_le_neg_mul_integral_log_sub_integral_log`, and let
`(α / β) ∫ x dν ≤ 4/3 + (α / β) e^{-3α/(4β)} / (α/(2β) - 1)`. Then the printed right-hand side
exceeds the annealed upper bound by more than `1/4`, so it is not the limit of
`(1 / N) E log Z_{N, M(N)}`. -/
theorem not_tendsto_freeEnergy_of_moment_le (hβ : 0 < β) (hβα : β ≤ α / 4)
    (hμ_pos : ∀ᵐ x ∂μ, 0 < x) (hμ_int : Integrable (fun x : ℝ => x) μ)
    (hμ_log : Integrable (fun x : ℝ => log x) μ) (hμ_mean : ∫ x, x ∂μ = α / (1 + α))
    (hν_pos : ∀ᵐ x ∂ν, 0 < x) (hν_int : Integrable (fun x : ℝ => x) ν)
    (hν_log : Integrable (fun x : ℝ => log x) ν)
    (hν_moment : (α / β) * (∫ x, x ∂ν) ≤
      4 / 3 + (α / β) * exp (-(3 * (α / β) / 4)) / ((α / β) / 2 - 1)) :
    ¬ Tendsto (fun N : ℕ =>
        (N : ℝ)⁻¹ * ∫ a : Fin N → Fin ⌊(N : ℝ) * (1 + α)⌋₊ → ℝ,
          log (Z[a](Finset.univ, Finset.univ))
          ∂weightMatrixLaw[Fin N, Fin ⌊(N : ℝ) * (1 + α)⌋₊, β * N])
      atTop (𝓝 (-(1 + α) * (∫ x, log x ∂μ) - ∫ x, log x ∂ν)) := by
  have hα : 0 < α := by linarith
  intro hlim
  have hlb := add_two_sub_mul_integral_le_neg_mul_integral_log_sub_integral_log hα hβ hμ_pos
    hμ_int hμ_log hμ_mean hν_pos hν_int hν_log
  set m := α / β with hm_def
  have hm4 : 4 ≤ m := by rw [hm_def, le_div_iff₀ hβ]; linarith
  have hexp : (13 : ℝ) ≤ exp (3 * m / 4) := by
    have h1 := sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h1
    exact h1.trans (exp_le_exp.2 (by linarith))
  have herr : m * exp (-(3 * m / 4)) / (m / 2 - 1) ≤ 4 / 13 := by
    have hdiv : m * exp (-(3 * m / 4)) / (m / 2 - 1) = m / (m / 2 - 1) / exp (3 * m / 4) := by
      rw [exp_neg]; ring
    rw [hdiv]
    exact div_le_div₀ (by norm_num) ((div_le_iff₀ (by linarith)).2 (by linarith)) (by norm_num) hexp
  obtain ⟨N, hN1, hN2⟩ := ((eventually_freeEnergy_le_annealed_add hα hβ
    (show (0 : ℝ) < 1 / 8 by norm_num)).and (hlim.eventually (Ioi_mem_nhds (show
      (1 + α) * log (1 + α) - α * log α - 1 - log β + 1 / 8 <
        -(1 + α) * (∫ x, log x ∂μ) - ∫ x, log x ∂ν by linarith)))).exists
  exact (Set.mem_Ioi.1 hN2).not_ge hN1

/-- **The printed formula (7.13) is false for every row-ratio limit law `ν = A(μ)`.** Let
`0 < β ≤ α / 4`. Let `μ` be a probability measure on `(0, 1]` with mean `α / (1 + α)` such that
`log x` is integrable, and let `ν = A(μ)` (`IsRowRatioLimitLaw α α₀ κ β K₁ L₁ L₂ μ ν`). Then
`-(1 + α) ∫ log x dμ - ∫ log x dν` is not the limit of `(1 / N) E log Z_{N, M(N)}`. Nothing is
assumed about `ν`: its positivity and integrability follow from `ν = A(μ)`. -/
theorem not_tendsto_freeEnergy_of_isRowRatioLimitLaw (hβ0 : 0 < β) (hβα : β ≤ α / 4)
    (hα₀ : α₀ / 4 < α / (1 + α)) (hκ : 1 + α ≤ κ)
    (hμ_supp : μ (Set.Icc (0 : ℝ) 1) = 1) (hμ_pos : ∀ᵐ x ∂μ, 0 < x)
    (hμ_log : Integrable (fun x : ℝ => log x) μ) (hμ_mean : ∫ x, x ∂μ = α / (1 + α))
    (hA : IsRowRatioLimitLaw α α₀ κ β K₁ L₁ L₂ μ ν) :
    ¬ Tendsto (fun N : ℕ =>
        (N : ℝ)⁻¹ * ∫ a : Fin N → Fin ⌊(N : ℝ) * (1 + α)⌋₊ → ℝ,
          log (Z[a](Finset.univ, Finset.univ))
          ∂weightMatrixLaw[Fin N, Fin ⌊(N : ℝ) * (1 + α)⌋₊, β * N])
      atTop (𝓝 (-(1 + α) * (∫ x, log x ∂μ) - ∫ x, log x ∂ν)) := by
  have hα : 0 < α := by linarith
  obtain ⟨hν_pos, hν_int, hν_log⟩ := ae_pos_and_integrable_of_isRowRatioLimitLaw hβ0
    (by linarith) hα₀ hκ hμ_supp hμ_mean hA
  exact not_tendsto_freeEnergy_of_moment_le hβ0 hβα hμ_pos (integrable_id_of_measure_Icc hμ_supp)
    hμ_log hμ_mean hν_pos hν_int hν_log
    (mul_integral_le_of_isRowRatioLimitLaw hβ0 (by linarith) hα₀ hκ hμ_supp hμ_mean hA)

/-- **The printed formula (7.13) is false for a limit pair of Theorem 7.1.2.** Let
`0 < β ≤ α / 32`. Let `μ` be the limit in `Δ` of the laws of one column ratio `u_{N, M(N)}(j(N))`,
let `μ` have the mean `α / (1 + α)`, and let `ν = A(μ)`. Then:
1. `μ` and `ν` are carried by `(0, ∞)`, and `log x` is integrable for both;
2. `-(1 + α) ∫ log x dμ - ∫ log x dν` is not the limit of `(1 / N) E log Z_{N, M(N)}`. -/
theorem not_tendsto_freeEnergy_of_fixedPoint (hβ0 : 0 < β) (hβ : β ≤ α / 32)
    (hα₀ : α₀ / 4 < α / (1 + α)) (hκ : 1 + α ≤ κ) (hμ_mean : ∫ x, x ∂μ = α / (1 + α))
    (hA : IsRowRatioLimitLaw α α₀ κ β K₁ L₁ L₂ μ ν)
    {j : ∀ n : ℕ, Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊}
    (hlim_u : Tendsto (fun n : ℕ => transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
      (weightMatrixLaw[Fin (n + 1), Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊, β * ((n + 1 : ℕ) : ℝ)].map
        fun a => colRatio[a](Finset.univ, Finset.univ, j n)) μ) atTop (𝓝 0)) :
    (∀ᵐ x ∂μ, 0 < x) ∧ Integrable (fun x : ℝ => log x) μ ∧
    (∀ᵐ x ∂ν, 0 < x) ∧ Integrable (fun x : ℝ => log x) ν ∧
    ¬ Tendsto (fun N : ℕ =>
        (N : ℝ)⁻¹ * ∫ a : Fin N → Fin ⌊(N : ℝ) * (1 + α)⌋₊ → ℝ,
          log (Z[a](Finset.univ, Finset.univ))
          ∂weightMatrixLaw[Fin N, Fin ⌊(N : ℝ) * (1 + α)⌋₊, β * N])
      atTop (𝓝 (-(1 + α) * (∫ x, log x ∂μ) - ∫ x, log x ∂ν)) := by
  have hα : 0 < α := by linarith
  obtain ⟨hμ_supp, hμ_pos, hμ_log⟩ :=
    measure_Icc_eq_one_and_integrable_log_of_tendsto_transportCost_colRatio hβ0 hβ hlim_u
  obtain ⟨hν_pos, -, hν_log⟩ := ae_pos_and_integrable_of_isRowRatioLimitLaw hβ0 (by linarith)
    hα₀ hκ hμ_supp hμ_mean hA
  exact ⟨hμ_pos, hμ_log, hν_pos, hν_log, not_tendsto_freeEnergy_of_isRowRatioLimitLaw hβ0
    (by linarith) hα₀ hκ hμ_supp hμ_pos hμ_log hμ_mean hA⟩

/-- **The printed free-energy formula (7.13) of Talagrand, Theorem 7.1.4, is false.** For every
`α > 0` there is `β₀ > 0` such that for every `β ∈ (0, β₀]` the pair `(μ, ν)` of Theorem 7.1.2,
which is the only solution of (7.11), has positive values and integrable logarithms, but
`(1 / N) E log Z_N` does not converge to `-(1 + α) ∫ log dμ - ∫ log dν`. -/
theorem not_tendsto_freeEnergy_fixedPoint {α : ℝ} (hα : 0 < α) :
    ∃ (K₁ L₁ L₂ : ℝ), ∃ β₀ > 0, ∀ β ∈ Set.Ioc 0 β₀, ∃ μ ν : Measure ℝ,
      IsProbabilityMeasure μ ∧ μ (Set.Icc (0 : ℝ) 1) = 1 ∧ ∫ x, x ∂μ = α / (1 + α) ∧
      IsProbabilityMeasure ν ∧ ν (Set.Ici (0 : ℝ)) = 1 ∧
      IsRowRatioLimitLaw α (min α 1) (1 + α) β K₁ L₁ L₂ μ ν ∧
      IsColumnRatioLimitLaw β ν μ ∧
      (∀ (K L L' : ℝ) (μ₂ ν₂ : Measure ℝ), IsProbabilityMeasure μ₂ →
        μ₂ (Set.Icc (0 : ℝ) 1) = 1 → ∫ x, x ∂μ₂ = α / (1 + α) → IsProbabilityMeasure ν₂ →
        IsRowRatioLimitLaw α (min α 1) (1 + α) β K L L' μ₂ ν₂ →
        IsColumnRatioLimitLaw β ν₂ μ₂ → μ₂ = μ ∧ ν₂ = ν) ∧
      (∀ᵐ x ∂μ, 0 < x) ∧ Integrable (fun x : ℝ => log x) μ ∧
      (∀ᵐ x ∂ν, 0 < x) ∧ Integrable (fun x : ℝ => log x) ν ∧
      ¬ Tendsto (fun N : ℕ =>
        (N : ℝ)⁻¹ * ∫ a : Fin N → Fin ⌊(N : ℝ) * (1 + α)⌋₊ → ℝ,
          log (Z[a](Finset.univ, Finset.univ))
          ∂weightMatrixLaw[Fin N, Fin ⌊(N : ℝ) * (1 + α)⌋₊, β * N])
      atTop (𝓝 (-(1 + α) * (∫ x, log x ∂μ) - ∫ x, log x ∂ν)) := by
  obtain ⟨K₁, L₁, L₂, -, -, -, β₀, hβ₀, H⟩ := existsUnique_assignment_fixedPoint_and_tendsto hα
  refine ⟨K₁, L₁, L₂, min β₀ (α / 32), lt_min hβ₀ (by positivity), fun β hβ => ?_⟩
  obtain ⟨μ, ν, hμp, hμs, hμm, hνp, hνs, -, hA, hB, huniq, -, -, hu, -⟩ :=
    H β ⟨hβ.1, hβ.2.trans (min_le_left _ _)⟩
  have hM (n : ℕ) : 0 < ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ :=
    Nat.floor_pos.2 (one_le_mul_of_one_le_of_one_le (mod_cast n.succ_pos) (by linarith))
  exact ⟨μ, ν, hμp, hμs, hμm, hνp, hνs, hA, hB, huniq, not_tendsto_freeEnergy_of_fixedPoint hβ.1
    (hβ.2.trans (min_le_right _ _)) (min_one_div_four_lt_div_one_add hα) le_rfl hμm hA
    (hu.apply_of_iSup_bot (tendsto_add_atTop_nat 1) fun n => ⟨0, hM n⟩)⟩

/-! ### The corrected formula -/


/-- **The corrected Theorem 7.1.4 from the energy limit.** Let `0 < β ≤ α / 32`, and let `μ` and `ν`
be the limits in `Δ` of the laws of one column ratio and of the last row ratio (Theorem 7.1.2,
`existsUnique_assignment_fixedPoint_and_tendsto`). If `β` times the mean total cost tends to `e` at
the two weight scales `βn` and `β(n+1)`, then
`(1 / N) E log Z_{N, M(N)} → -(1 + α) ∫ log dμ - ∫ log dν - e`.
The two logarithmic limits (H1a) and (H1b) are proved from the small-ball bounds. The two limits of
the energy are proved in `EnergyLimit.lean`. -/
theorem tendsto_assignment_freeEnergy_of_fixedPoint_and_energy_limit {e : ℝ} (hβ0 : 0 < β)
    (hβ : β ≤ α / 32) {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {j : ∀ n : ℕ, Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊}
    (hlim_u : Tendsto (fun n : ℕ => transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
      (weightMatrixLaw[Fin (n + 1), Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊, β * ((n + 1 : ℕ) : ℝ)].map
        fun a => colRatio[a](Finset.univ, Finset.univ, j n)) μ) atTop (𝓝 0))
    (hlim_w : Tendsto (fun n : ℕ => transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
      (weightMatrixLaw[Fin (n + 1), Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊, β * ((n + 1 : ℕ) : ℝ)].map
        fun a => rowRatio[a](Finset.univ, Finset.univ, Fin.last n)) ν) atTop (𝓝 0))
    (h₀ : Tendsto (fun n : ℕ => β * meanCost[n, ⌊(n : ℝ) * (1 + α)⌋₊, β * n]) atTop (𝓝 e))
    (h₁ : Tendsto (fun n : ℕ =>
      β * meanCost[n, ⌊(n : ℝ) * (1 + α)⌋₊, β * ((n + 1 : ℕ) : ℝ)]) atTop (𝓝 e)) :
    Tendsto (fun N : ℕ =>
      (N : ℝ)⁻¹ * ∫ a : Fin N → Fin ⌊(N : ℝ) * (1 + α)⌋₊ → ℝ,
        log (Z[a](Finset.univ, Finset.univ))
        ∂weightMatrixLaw[Fin N, Fin ⌊(N : ℝ) * (1 + α)⌋₊, β * N])
      atTop (𝓝 (-(1 + α) * (∫ x, log x ∂μ) - (∫ x, log x ∂ν) - e)) := by
  have hα : 0 ≤ α := by linarith
  exact tendsto_assignment_freeEnergy_of_cavity_and_scale_limits hα
    (tendsto_neg_integral_log_rowRatio_of_tendsto_transportCost hβ0 (by linarith) hlim_w)
    (tendsto_neg_integral_log_colRatio_steps_of_tendsto_transportCost hβ0 hβ hlim_u)
    (tendsto_scaleShift_of_tendsto_meanCost hα h₀ h₁)

end SpinGlasses
