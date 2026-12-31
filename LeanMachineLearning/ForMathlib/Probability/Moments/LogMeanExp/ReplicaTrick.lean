/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.CGFQuotient
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Moments.IntegrableExpMul

/-!
# The replica trick for finite partition functions in a random environment

Krzakala--Zdeborová, Section 2.2: for a positive random variable `Z`,
`log Z = lim_{n → 0} (Z ^ n - 1) / n`, hence `𝔼 log Z = lim_{n → 0} (𝔼 Z ^ n - 1) / n` *if* the
limit and the expectation can be exchanged. For a finite partition function
`Z ω = ∑ a, exp (f a ω)` whose exponents satisfy `|f a ω| ≤ C + R |Y ω|` for a random variable `Y`
with an exponential moment `𝔼 exp (ε |Y|) < ∞`, the exchange is justified: the moment
`t ↦ 𝔼 Z ^ t` is analytic at `0` (Mathlib's `mgf` of `log Z`), with derivative `𝔼 log Z`.

The random field models are the case `ω = h`, `Y h = ∑ i, |h i|` with independent fields `h i`; the
exponential moment of `Y` then comes from those of the fields
(`ProbabilityTheory.integrable_exp_mul_abs_sum_norm_pi`).

* `ProbabilityTheory.zero_mem_interior_integrableExpSet_log_sum_exp`: `Z ^ t` is integrable for
  all `t` near `0` (any measure).
* `ProbabilityTheory.tendsto_integral_sum_exp_rpow_sub_one_div`: `(𝔼 Z ^ t - 1) / t → 𝔼 log Z`.
* `ProbabilityTheory.tendsto_log_integral_sum_exp_rpow_div`: `t⁻¹ log 𝔼 Z ^ t → 𝔼 log Z`.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace ProbabilityTheory

/-- If the independent coordinates `h i ∼ μ i` have an exponential moment `𝔼 exp (ε ‖h i‖) < ∞`,
then so does the sum of their norms. The coordinates may lie in different normed groups. -/
theorem integrable_exp_mul_abs_sum_norm_pi {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, MeasurableSpace (E i)] [∀ i, NormedAddCommGroup (E i)] {μ : ∀ i, Measure (E i)}
    [∀ i, SigmaFinite (μ i)] {ε : ℝ}
    (hμ : ∀ i, Integrable (fun x => Real.exp (ε * ‖x‖)) (μ i)) :
    Integrable (fun h : ∀ i, E i => Real.exp (ε * |∑ i, ‖h i‖|)) (Measure.pi μ) := by
  simp_rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _), Finset.mul_sum,
    Real.exp_sum]
  exact Integrable.fintype_prod_dep hμ

variable {α Ω : Type*} [Fintype α] [Nonempty α] [MeasurableSpace Ω] {μ : Measure Ω}
  {f : α → Ω → ℝ} {Y : Ω → ℝ} {C R ε : ℝ}

/-- If the exponents satisfy `|f a| ≤ C + R |Y|` almost everywhere and `exp (ε |Y|)` is integrable
for some `ε > 0`, then `Z ^ t` is integrable for all `t` near `0`, where `Z ω = ∑ a, exp (f a ω)`.
-/
theorem zero_mem_interior_integrableExpSet_log_sum_exp (hf : ∀ a, AEMeasurable (f a) μ)
    (hb : ∀ a, ∀ᵐ ω ∂μ, |f a ω| ≤ C + R * |Y ω|) (hε : 0 < ε)
    (hY : Integrable (fun ω => Real.exp (ε * |Y ω|)) μ) :
    0 ∈ interior (integrableExpSet (fun ω => Real.log (∑ a, Real.exp (f a ω))) μ) := by
  refine zero_mem_interior_integrableExpSet_of_abs_le (C := C + Real.log (Fintype.card α))
    (R := R) (by fun_prop) ?_ hε hY
  filter_upwards [ae_all_iff.2 hb] with ω hω
  linarith [abs_log_sum_exp_le_of_forall (fun a => f a ω) hω]

variable [IsProbabilityMeasure μ]

/-- **The replica trick**, exact form: `(𝔼 Z ^ t - 1) / t → 𝔼 log Z` as `t → 0`, for
`Z ω = ∑ a, exp (f a ω)` with exponents dominated by a variable having an exponential moment. -/
theorem tendsto_integral_sum_exp_rpow_sub_one_div (hf : ∀ a, AEMeasurable (f a) μ)
    (hb : ∀ a, ∀ᵐ ω ∂μ, |f a ω| ≤ C + R * |Y ω|) (hε : 0 < ε)
    (hY : Integrable (fun ω => Real.exp (ε * |Y ω|)) μ) :
    Tendsto (fun t : ℝ => ((∫ ω, (∑ a, Real.exp (f a ω)) ^ t ∂μ) - 1) / t)
      (𝓝[≠] 0) (𝓝 (∫ ω, Real.log (∑ a, Real.exp (f a ω)) ∂μ)) :=
  tendsto_integral_rpow_sub_one_div_zero
    (Eventually.of_forall fun _ => Finset.sum_pos (fun _ _ => Real.exp_pos _)
      Finset.univ_nonempty)
    (zero_mem_interior_integrableExpSet_log_sum_exp hf hb hε hY)

/-- **The replica trick**, logarithmic form: `t⁻¹ log 𝔼 Z ^ t → 𝔼 log Z` as `t → 0+`. This is
the step "`log 𝔼 X ^ n ≈ n 𝔼 log X`" of Krzakala--Zdeborová, Section 2.2.2 (d). -/
theorem tendsto_log_integral_sum_exp_rpow_div (hf : ∀ a, AEMeasurable (f a) μ)
    (hb : ∀ a, ∀ᵐ ω ∂μ, |f a ω| ≤ C + R * |Y ω|) (hε : 0 < ε)
    (hY : Integrable (fun ω => Real.exp (ε * |Y ω|)) μ) :
    Tendsto (fun t : ℝ => Real.log (∫ ω, (∑ a, Real.exp (f a ω)) ^ t ∂μ) / t)
      (𝓝[>] 0) (𝓝 (∫ ω, Real.log (∑ a, Real.exp (f a ω)) ∂μ)) :=
  tendsto_log_integral_rpow_div_zero_pos
    (Eventually.of_forall fun _ => Finset.sum_pos (fun _ _ => Real.exp_pos _)
      Finset.univ_nonempty)
    (zero_mem_interior_integrableExpSet_log_sum_exp hf hb hε hY)

end ProbabilityTheory
