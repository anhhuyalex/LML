/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Hypoexponential.Basic
import LeanMachineLearning.ForMathlib.Probability.Distributions.ExponentialOrderStatistics
import LeanMachineLearning.ForMathlib.Probability.MaximumDistributionFunction
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Hypoexponential.Operations
import TauCeti.Probability.Distributions.Hypoexponential.Transforms

/-!
# The maximum of independent exponential variables

The largest of `n` independent exponential variables with rate `r` has the same law as
`∑ k ≤ n, E k / k`, where the `E k` are independent with the same exponential law. This is the case
of the last order statistic in Rényi's representation. Both laws have the distribution function
`(1 - exp (-r t)) ^ n` for `t ≥ 0`.

## Main results

* `ProbabilityTheory.cdf_hypoexponentialMeasure_add_one_mul`: the distribution function of a sum of
  independent exponential variables with the rates `r, 2 r, …, n r`.
* `ProbabilityTheory.iIndepFun.hasLaw_iSup_expMeasure`: the law of the maximum.
* `ProbabilityTheory.iIndepFun.integral_and_variance_iSup_expMeasure`: its mean and its variance.

## References

* A. Rényi, *On the theory of order statistics*, Acta Math. Acad. Sci. Hungar. 4 (1953).
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 11.2.
-/

open MeasureTheory Set Real TauCeti TauCeti.Probability

public section

namespace ProbabilityTheory

variable {r : ℝ}

/-- The distribution function of a sum of independent exponential variables with rates
`r, 2 r, …, n r`. -/
theorem cdf_hypoexponentialMeasure_add_one_mul (hr : 0 < r) (n : ℕ) (t : ℝ) :
    cdf (hypoexponentialMeasure fun k : Fin n ↦ (k + 1) * r) t =
      if 0 ≤ t then (1 - exp (-(r * t))) ^ n else 0 := by
  rcases n with _ | n
  · rw [hypoexponentialMeasure_of_isEmpty, cdf_eq_real]
    by_cases h : 0 ≤ t <;> simp [measureReal_def, h]
  have := isProbabilityMeasure_expMeasure hr
  have h1 : (fun x : Fin (n + 1) → ℝ ↦ ⨆ i, x i) = orderStatistic (Fin.last n) := by
    ext x
    rw [orderStatistic_last, Finset.sup'_univ_eq_ciSup]
  let e : Finset.Iic (Fin.last n) ≃ Fin (n + 1) :=
    (Equiv.subtypeUnivEquiv fun i ↦ Finset.mem_Iic.2 (Fin.le_last i)).trans Fin.revPerm
  have h2 : hypoexponentialMeasure (fun k : Fin (n + 1) ↦ ((k : ℝ) + 1) * r) =
      (Measure.pi fun _ : Fin (n + 1) ↦ expMeasure r).map fun x ↦ ⨆ i, x i := by
    rw [h1, map_orderStatistic_pi_expMeasure hr, ← hypoexponentialMeasure_reindex _ e]
    congr 1
    ext i
    have hi : ((n - (i : Fin (n + 1)) : ℕ) : ℝ) = n - (i : Fin (n + 1)) :=
      Nat.cast_sub (Nat.le_of_lt_succ (i : Fin (n + 1)).is_lt)
    simp only [e, Function.comp_apply, Equiv.trans_apply, Equiv.subtypeUnivEquiv_apply,
      Fin.revPerm_apply, Fin.val_rev, Nat.reduceSubDiff, hi]
    push_cast
    ring
  rw [h2, cdf_map_iSup_pi, cdf_expMeasure_eq hr, Fintype.card_fin]
  split_ifs <;> simp

/-- **Rényi's representation of the maximum**: the largest of `n` independent exponential variables
with rate `r` has the law of a sum of independent exponential variables with the rates
`r, 2 r, …, n r`. -/
theorem iIndepFun.hasLaw_iSup_expMeasure {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [Fintype ι] {X : ι → Ω → ℝ} (hX : iIndepFun X P) (hr : 0 < r)
    (hlaw : ∀ i, HasLaw (X i) (expMeasure r) P) :
    HasLaw (fun ω ↦ ⨆ i, X i ω)
      (hypoexponentialMeasure fun k : Fin (Fintype.card ι) ↦ (k + 1) * r) P := by
  have := hX.isProbabilityMeasure
  have := isProbabilityMeasure_hypoexponentialMeasure
    fun k : Fin (Fintype.card ι) ↦ (by positivity : 0 < ((k : ℝ) + 1) * r)
  have hm : AEMeasurable (fun ω ↦ ⨆ i, X i ω) P := .iSup fun i ↦ (hlaw i).aemeasurable
  refine ⟨hm, ?_⟩
  have : IsProbabilityMeasure (P.map fun ω ↦ ⨆ i, X i ω) :=
    (Measure.isProbabilityMeasure_map_iff hm).2 inferInstance
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun t ↦ ?_)
  rw [cdf_hypoexponentialMeasure_add_one_mul hr, cdf_eq_real,
    map_measureReal_apply_of_aemeasurable hm measurableSet_Iic]
  rcases isEmpty_or_nonempty ι with h | h
  · by_cases h0 : 0 ≤ t <;> simp [h0]
  have hpre : (fun ω ↦ ⨆ i, X i ω) ⁻¹' Iic t = ⋂ i ∈ Finset.univ, X i ⁻¹' Iic t := by
    ext ω
    simp [ciSup_le_iff (finite_range fun i ↦ X i ω).bddAbove]
  rw [hpre, measureReal_def, hX.measure_inter_preimage_eq_mul _ fun _ _ ↦ measurableSet_Iic,
    ENNReal.toReal_prod]
  have hi (i : ι) : (P (X i ⁻¹' Iic t)).toReal = if 0 ≤ t then 1 - exp (-(r * t)) else 0 := by
    have := isProbabilityMeasure_expMeasure hr
    have h1 := map_measureReal_apply_of_aemeasurable (hlaw i).aemeasurable
      (measurableSet_Iic (a := t))
    rw [(hlaw i).map_eq, ← cdf_eq_real, cdf_expMeasure_eq hr] at h1
    exact h1.symm
  simp only [hi, Finset.prod_const, Finset.card_univ]
  split_ifs
  · rfl
  · exact zero_pow Fintype.card_ne_zero

/-- **The mean and the variance of the largest of `n` independent exponential variables** with rate
`r` are `∑ k ≤ n, 1 / k / r` and `∑ k ≤ n, 1 / k ^ 2 / r ^ 2` (Boucheron, Lugosi and Massart,
Exercise 11.2, hint). -/
theorem iIndepFun.integral_and_variance_iSup_expMeasure {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [Fintype ι] {X : ι → Ω → ℝ} (hX : iIndepFun X P) (hr : 0 < r)
    (hlaw : ∀ i, HasLaw (X i) (expMeasure r) P) :
    ∫ ω, ⨆ i, X i ω ∂P = harmonic (Fintype.card ι) / r ∧
      Var[fun ω ↦ ⨆ i, X i ω; P] =
        (∑ k ∈ Finset.range (Fintype.card ι), ((k + 1 : ℝ) ^ 2)⁻¹) / r ^ 2 := by
  have hp (k : Fin (Fintype.card ι)) : 0 < ((k : ℝ) + 1) * r := by positivity
  have h := hX.hasLaw_iSup_expMeasure hr hlaw
  rw [h.integral_eq, h.variance_eq, integral_id_hypoexponentialMeasure hp,
    variance_id_hypoexponentialMeasure hp]
  constructor
  · rw [harmonic]
    push_cast
    rw [Finset.sum_div, ← Fin.sum_univ_eq_sum_range (fun k ↦ ((k : ℝ) + 1)⁻¹ / r)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_inv, div_eq_mul_inv]
  · rw [Finset.sum_div, ← Fin.sum_univ_eq_sum_range (fun k ↦ (((k : ℝ) + 1) ^ 2)⁻¹ / r ^ 2)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, mul_inv, div_eq_mul_inv]

end ProbabilityTheory
