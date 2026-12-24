/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.RpowTsum
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.JensenLog
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Expected log-sum-exp of sub-Gaussian families

These bounds apply to finite families of dependent real random variables over any probability
space, with a uniform bound on their sub-Gaussian parameters.

## Main results

* `ProbabilityTheory.integral_log_sum_exp_le_of_hasSubgaussianMGF` bounds the log-sum-exp of
  sub-Gaussian variables.
* `ProbabilityTheory.integral_log_sum_exp_le_of_hasSubgaussianMGF_sub_integral` allows
  sub-Gaussian fluctuations around unequal means.
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped NNReal

namespace ProbabilityTheory

/-- **The expected log-sum-exp of sub-Gaussian variables.**  If `Y k`, `k` in a finite set `κ`, are
sub-Gaussian with parameter `v`, then for every `t ∈ (0, 1]`,
`𝔼 log ∑ₖ exp (Y k) ≤ log |κ| / t + v t / 2`.  The variables may be dependent.  Since
`(∑ₖ xₖ) ^ t ≤ ∑ₖ xₖ ^ t`, this is Jensen's inequality for `∑ₖ exp (t Y k)`. -/
theorem integral_log_sum_exp_le_of_hasSubgaussianMGF {κ Ω : Type*} [Fintype κ] [Nonempty κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {Y : κ → Ω → ℝ} {v : ℝ≥0}
    (hY : ∀ k, HasSubgaussianMGF (Y k) v P) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∫ ω, Real.log (∑ k, Real.exp (Y k ω)) ∂P ≤ Real.log (Fintype.card κ) / t + v * t / 2 := by
  have hpos (f : κ → ℝ) : 0 < ∑ k, Real.exp (f k) := by positivity
  have hcard : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have hZ (s : ℝ) : Integrable (fun ω => Real.log (∑ k, Real.exp (s * Y k ω))) P :=
    integrable_log_sum_exp fun k => (hY k).integrable.const_mul s
  have hpt (ω : Ω) : Real.log (∑ k, Real.exp (Y k ω)) ≤
      t⁻¹ * Real.log (∑ k, Real.exp (t * Y k ω)) := by
    rw [le_inv_mul_iff₀ ht0, ← Real.log_rpow (hpos _)]
    refine Real.log_le_log (Real.rpow_pos_of_pos (hpos _) _) ?_
    simpa only [← Real.exp_mul, mul_comm _ t] using Real.rpow_sum_le_sum_rpow Finset.univ
      (f := fun k => Real.exp (Y k ω)) (fun _ _ => (Real.exp_pos _).le) ht0 ht1
  have hmean : ∫ ω, ∑ k, Real.exp (t * Y k ω) ∂P ≤
      Fintype.card κ * Real.exp (v * t ^ 2 / 2) := by
    rw [integral_finsetSum _ fun k _ => (hY k).integrable_exp_mul t]
    exact (Finset.sum_le_sum fun k _ => (hY k).mgf_le t).trans_eq (by simp)
  calc ∫ ω, Real.log (∑ k, Real.exp (Y k ω)) ∂P
      ≤ ∫ ω, t⁻¹ * Real.log (∑ k, Real.exp (t * Y k ω)) ∂P :=
        integral_mono (by simpa only [one_mul] using hZ 1) ((hZ t).const_mul _) hpt
    _ = t⁻¹ * ∫ ω, Real.log (∑ k, Real.exp (t * Y k ω)) ∂P := integral_const_mul _ _
    _ ≤ t⁻¹ * Real.log (Fintype.card κ * Real.exp (v * t ^ 2 / 2)) := by
        gcongr
        exact integral_log_le_log_of_integral_le (ae_of_all _ fun ω => hpos _)
          (integrable_finsetSum _ fun k _ => (hY k).integrable_exp_mul t) (hZ t) hmean
    _ = Real.log (Fintype.card κ) / t + v * t / 2 := by
        rw [Real.log_mul hcard.ne' (Real.exp_pos _).ne', Real.log_exp]
        field_simp

/-- Upper bound for the expected log-sum-exp of a finite family with sub-Gaussian fluctuations
and means at most `B`. The variables may be dependent. -/
theorem integral_log_sum_exp_le_of_hasSubgaussianMGF_sub_integral
    {κ Ω : Type*} [Fintype κ] [Nonempty κ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : κ → Ω → ℝ} {v : ℝ≥0} {B : ℝ}
    (hY : ∀ k, HasSubgaussianMGF (fun ω => Y k ω - ∫ z, Y k z ∂P) v P)
    (hB : ∀ k, ∫ z, Y k z ∂P ≤ B) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∫ ω, Real.log (∑ k, Real.exp (Y k ω)) ∂P ≤
      B + (Real.log (Fintype.card κ) / t + v * t / 2) := by
  let X (k : κ) (ω : Ω) := Y k ω - ∫ z, Y k z ∂P
  have hXi : Integrable (fun ω => Real.log (∑ k, Real.exp (X k ω))) P :=
    integrable_log_sum_exp fun k => (hY k).integrable
  have hYi (k : κ) : Integrable (Y k) P := by
    convert (hY k).integrable.add (integrable_const (∫ z, Y k z ∂P)) using 1
    ext ω
    exact (sub_add_cancel _ _).symm
  calc
    ∫ ω, Real.log (∑ k, Real.exp (Y k ω)) ∂P
        ≤ ∫ ω, B + Real.log (∑ k, Real.exp (X k ω)) ∂P := by
          refine integral_mono (integrable_log_sum_exp hYi) ((integrable_const B).add hXi)
            fun ω => ?_
          rw [← Real.log_exp B, ← Real.log_mul (Real.exp_pos _).ne' (by positivity),
            Finset.mul_sum]
          refine Real.log_le_log (by positivity) (Finset.sum_le_sum fun k _ => ?_)
          rw [← Real.exp_add, Real.exp_le_exp, ← sub_le_iff_le_add']
          exact sub_le_sub_left (hB k) _
    _ = B + ∫ ω, Real.log (∑ k, Real.exp (X k ω)) ∂P := by
          rw [integral_add (integrable_const _) hXi, integral_const, probReal_univ, one_smul]
    _ ≤ B + (Real.log (Fintype.card κ) / t + v * t / 2) :=
          add_le_add_right (integral_log_sum_exp_le_of_hasSubgaussianMGF hY ht0 ht1) B

end ProbabilityTheory
