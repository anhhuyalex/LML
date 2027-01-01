/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Empirical
public import Mathlib.Probability.HasLaw
import TauCeti.Probability.Moments.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Moments.Variance
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# The variance of the empirical mass of a set

Let `X k`, `k ∈ κ`, be `n = |κ|` pairwise independent random points with the same law `μ`, and let
`μₙ` be their empirical measure. The empirical mass `μₙ(s)` of a measurable set is an average of
pairwise independent indicators, so its mean is `μ(s)` and its variance is `μ(s) (1 - μ(s)) / n`.
Its mean deviation is at most the square root of the variance.

## Main results

* `MeasureTheory.integral_sq_measureReal_empiricalFiniteMeasure_sub`: the variance.
* `MeasureTheory.lintegral_enorm_measureReal_empiricalFiniteMeasure_sub_le`: the mean deviation.
* `Real.sqrt_mul_one_sub_div_le`: the standard deviation is at most `1 / (2 √n)`.

## References

* R. van Handel, *Probability in High Dimension*, Example 5.15.
-/

public section

open ProbabilityTheory Set TauCeti.Probability

namespace MeasureTheory

variable {Ω Y κ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Y] [Fintype κ] [Nonempty κ]
  {P : Measure Ω} {μ : Measure Y} [IsProbabilityMeasure μ] {X : κ → Ω → Y} {s : Set Y}

/-- The standard deviation `√(x (1 - x) / n)` of the mean of `n` independent Bernoulli variables is
at most `1 / (2 √n)`. -/
theorem _root_.Real.sqrt_mul_one_sub_div_le (x : ℝ) {n : ℝ} (hn : 0 ≤ n) :
    √(x * (1 - x) / n) ≤ (2 * √n)⁻¹ := by
  rw [Real.sqrt_div' _ hn, mul_inv, div_eq_mul_inv]
  gcongr
  exact Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith [sq_nonneg (x - 1 / 2)]⟩

omit [Nonempty κ] [IsProbabilityMeasure μ] in
/-- The empirical mass of a measurable set is a measurable function of the sample. -/
theorem aemeasurable_measureReal_empiricalFiniteMeasure (hX : ∀ k, HasLaw (X k) μ P)
    (hs : MeasurableSet s) :
    AEMeasurable (fun ω ↦ (empiricalFiniteMeasure fun k ↦ X k ω : Measure Y).real s) P := by
  simp_rw [measureReal_def, empiricalFiniteMeasure_apply_toReal _ hs]
  exact (Finset.aemeasurable_fun_sum _ fun k _ ↦
    (measurable_one.indicator hs).comp_aemeasurable (hX k).aemeasurable).const_mul _

/-- **Variance of the empirical mass of a set.** For `n` pairwise independent random points with law
`μ` and a measurable set `s`, `E (μₙ(s) - μ(s))² = μ(s) (1 - μ(s)) / n`. -/
theorem integral_sq_measureReal_empiricalFiniteMeasure_sub (hX : ∀ k, HasLaw (X k) μ P)
    (hind : Pairwise fun k l ↦ X k ⟂ᵢ[P] X l) (hs : MeasurableSet s) :
    ∫ ω, ((empiricalFiniteMeasure fun k ↦ X k ω : Measure Y).real s - μ.real s) ^ 2 ∂P =
      μ.real s * (1 - μ.real s) / Fintype.card κ := by
  have := (hX (Classical.arbitrary κ)).isProbabilityMeasure
  have hn : (Fintype.card κ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hm : Measurable (s.indicator (1 : Y → ℝ)) := measurable_one.indicator hs
  have hL (k : κ) : MemLp (s.indicator (1 : Y → ℝ) ∘ X k) 2 P :=
    (hX k).memLp_comp (memLp_indicator_const 2 hs.nullMeasurableSet 1 (.inr (measure_ne_top μ s)))
  have hmean (k : κ) : ∫ ω, (s.indicator (1 : Y → ℝ) ∘ X k) ω ∂P = μ.real s := by
    rw [(hX k).integral_comp hm.aestronglyMeasurable, integral_indicator_one hs]
  have hvar (k : κ) : Var[s.indicator (1 : Y → ℝ) ∘ X k; P] = μ.real s * (1 - μ.real s) := by
    rw [(hX k).variance_comp hm.aemeasurable, TauCeti.variance_indicator_one hs]
  have hsum : Var[∑ k, s.indicator (1 : Y → ℝ) ∘ X k; P] =
      Fintype.card κ * (μ.real s * (1 - μ.real s)) := by
    rw [IndepFun.variance_sum (fun k _ ↦ hL k)
      fun k _ l _ hkl ↦ (hind hkl).comp hm hm, Finset.sum_congr rfl fun k _ ↦ hvar k]
    simp
  have hE : ∫ ω, (∑ k, s.indicator (1 : Y → ℝ) ∘ X k) ω ∂P = Fintype.card κ * μ.real s := by
    simp_rw [Finset.sum_apply]
    rw [integral_finsetSum _ fun k _ ↦ (hL k).integrable (by norm_num),
      Finset.sum_congr rfl fun k _ ↦ hmean k]
    simp
  rw [variance_eq_integral (memLp_finsetSum' _ fun k _ ↦ hL k).aemeasurable, hE] at hsum
  calc ∫ ω, ((empiricalFiniteMeasure fun k ↦ X k ω : Measure Y).real s - μ.real s) ^ 2 ∂P
    _ = ∫ ω, ((Fintype.card κ : ℝ) ^ 2)⁻¹ *
        ((∑ k, s.indicator (1 : Y → ℝ) ∘ X k) ω - Fintype.card κ * μ.real s) ^ 2 ∂P := by
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      simp only [measureReal_def, empiricalFiniteMeasure_apply_toReal _ hs, Finset.sum_apply,
        Function.comp_apply]
      field_simp
    _ = _ := by
      rw [integral_const_mul, hsum]
      field_simp

/-- **Mean deviation of the empirical mass of a set.** For `n` pairwise independent random points
with law `μ` and a measurable set `s`, `E |μₙ(s) - μ(s)| ≤ √(μ(s) (1 - μ(s)) / n)`. -/
theorem lintegral_enorm_measureReal_empiricalFiniteMeasure_sub_le (hX : ∀ k, HasLaw (X k) μ P)
    (hind : Pairwise fun k l ↦ X k ⟂ᵢ[P] X l) (hs : MeasurableSet s) :
    ∫⁻ ω, ‖(empiricalFiniteMeasure fun k ↦ X k ω : Measure Y).real s - μ.real s‖ₑ ∂P ≤
      ENNReal.ofReal √(μ.real s * (1 - μ.real s) / Fintype.card κ) := by
  have := (hX (Classical.arbitrary κ)).isProbabilityMeasure
  rw [← integral_sq_measureReal_empiricalFiniteMeasure_sub hX hind hs]
  have hL : MemLp (fun ω ↦ (empiricalFiniteMeasure fun k ↦ X k ω : Measure Y).real s - μ.real s)
      2 P := by
    refine MemLp.of_bound ((aemeasurable_measureReal_empiricalFiniteMeasure hX hs).sub_const
      _).aestronglyMeasurable 1 (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_sub_le_iff]
    constructor <;> linarith [measureReal_nonneg (μ := μ) (s := s),
      measureReal_le_one (μ := μ) (s := s),
      measureReal_le_one (μ := (empiricalFiniteMeasure fun k ↦ X k ω : Measure Y)) (s := s),
      measureReal_nonneg (μ := (empiricalFiniteMeasure fun k ↦ X k ω : Measure Y)) (s := s)]
  rw [← ofReal_integral_norm_eq_lintegral_eNorm (hL.integrable one_le_two)]
  refine ENNReal.ofReal_le_ofReal ((le_abs_self _).trans
    ((hL.norm.integrable_sq.abs_integral_le_sqrt_integral_sq prob_le_one).trans_eq ?_))
  simp_rw [Real.norm_eq_abs, sq_abs]

end MeasureTheory
