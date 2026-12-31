/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.InformationTheory.KullbackLeibler.Convex

/-!
# Entropy bounds for equivalent laws are enough

Let `F` be a weakly lower semicontinuous functional of a probability measure, for example a power of
the Wasserstein distance to `μ`. If `F ν ≤ c D (ν ‖ μ)` for every law `ν` with the same null sets as
`μ`, then the inequality holds for every law `ν ≪ μ`: mix `ν` with a little of `μ`, and use that the
relative entropy is convex and vanishes at `μ`. This allows to assume that the density of `ν` is
strictly positive in the proof of a transport-entropy inequality.

## Main results

* `InformationTheory.le_mul_klDiv_of_forall_equivalent`: the reduction.
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace InformationTheory

/-- **Entropy bounds for equivalent laws are enough.** If a lower semicontinuous functional `F` of
a law is at most `c D (ν ‖ μ)` for the laws `ν` with the same null sets as `μ`, then the same bound
holds for all laws `ν ≪ μ`. -/
theorem le_mul_klDiv_of_forall_equivalent {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {F : ProbabilityMeasure X → ℝ≥0∞} (hF : LowerSemicontinuous F) {c : ℝ≥0∞}
    (h : ∀ ν : ProbabilityMeasure X, (ν : Measure X) ≪ μ → μ ≪ ν → F ν ≤ c * klDiv ν μ)
    {ν : ProbabilityMeasure X} (hν : (ν : Measure X) ≪ μ) : F ν ≤ c * klDiv ν μ := by
  let b (n : ℕ) : ℝ≥0 := ((n : ℝ≥0) + 1)⁻¹
  have hb1 (n : ℕ) : b n ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  have hab (n : ℕ) : 1 - b n + b n = 1 := tsub_add_cancel_of_le (hb1 n)
  have hb0 : Tendsto (fun n ↦ (b n : ℝ)) atTop (𝓝 0) := by
    simpa only [b, one_div, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
      using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let ρ (n : ℕ) : ProbabilityMeasure X := ⟨(1 - b n) • (ν : Measure X) + b n • μ, ⟨by
    simp only [add_apply, smul_apply, measure_univ, ENNReal.smul_def,
      smul_eq_mul, mul_one, ← ENNReal.coe_add, hab, ENNReal.coe_one]⟩⟩
  have hρ (n : ℕ) : (ρ n : Measure X) = (1 - b n) • (ν : Measure X) + b n • μ := rfl
  have hle (n : ℕ) : F (ρ n) ≤ c * klDiv ν μ := by
    refine (h (ρ n) ?_ ?_).trans (mul_le_mul_right ?_ c)
    · exact (hν.smul_left _).add_left (Measure.AbsolutelyContinuous.rfl.smul_left _)
    · exact (Measure.absolutelyContinuous_smul (by positivity)).add_right' _
    · rw [hρ]
      refine (TauCeti.klDiv_smul_add_smul_le (hab n)).trans ?_
      rw [klDiv_self, mul_zero, add_zero]
      exact mul_le_of_le_one_left zero_le (ENNReal.coe_le_one_iff.2 tsub_le_self)
  have hlim : Tendsto ρ atTop (𝓝 ν) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f ↦ ?_
    have he (n : ℕ) : ∫ x, f x ∂(ρ n : Measure X) =
        (1 - (b n : ℝ)) * ∫ x, f x ∂(ν : Measure X) + b n * ∫ x, f x ∂μ := by
      rw [hρ, integral_add_measure ((f.integrable _).smul_measure_nnreal)
          ((f.integrable μ).smul_measure_nnreal),
        integral_smul_nnreal_measure, integral_smul_nnreal_measure]
      rw [NNReal.smul_def, NNReal.smul_def, NNReal.coe_sub (hb1 n)]
      rfl
    simp only [he]
    simpa using ((hb0.const_sub 1).mul_const (∫ x, f x ∂(ν : Measure X))).add
      (hb0.mul_const (∫ x, f x ∂μ))
  exact le_of_forall_lt fun a ha ↦
    let ⟨n, hn⟩ := (hlim.eventually (hF ν a ha)).exists
    hn.trans_le (hle n)

end InformationTheory
