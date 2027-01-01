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
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Hypoexponential.Operations
import TauCeti.Probability.Distributions.Hypoexponential.Transforms

/-!
# The maximum of independent exponential variables

The largest of `n` independent exponential variables with rate `r` has the same law as
`∑ k ≤ n, E k / k`, where the `E k` are independent with the same exponential law. The proof
compares the distribution functions: both are `(1 - exp (-r t)) ^ n` for `t ≥ 0`.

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

open MeasureTheory Set Real TauCeti.Probability

public section

namespace ProbabilityTheory

variable {r : ℝ}

/-- The convolution integral behind the induction step. -/
private theorem intervalIntegral_mul_exp_mul_one_sub_exp_pow (n : ℕ) (t : ℝ) :
    ∫ s in 0..t, (n + 1) * r * exp (-((n + 1) * r * s)) * (1 - exp (-(r * (t - s)))) ^ n =
      (1 - exp (-(r * t))) ^ (n + 1) := by
  have hd (s : ℝ) : HasDerivAt (fun s ↦ -(exp (-(r * s)) - exp (-(r * t))) ^ (n + 1))
      ((n + 1) * r * exp (-((n + 1) * r * s)) * (1 - exp (-(r * (t - s)))) ^ n) s := by
    have h1 : HasDerivAt (fun s ↦ exp (-(r * s)) - exp (-(r * t))) (exp (-(r * s)) * -r) s := by
      simpa using (((hasDerivAt_id s).const_mul r).neg.exp).sub_const (exp (-(r * t)))
    convert (h1.pow (n + 1)).neg using 1
    have h2 : exp (-((n + 1) * r * s)) = exp (-(r * s)) ^ n * exp (-(r * s)) := by
      rw [← pow_succ, ← exp_natCast_mul]
      push_cast
      ring_nf
    have h3 : exp (-(r * s)) * (1 - exp (-(r * (t - s)))) = exp (-(r * s)) - exp (-(r * t)) := by
      rw [mul_sub, mul_one, ← exp_add]
      ring_nf
    rw [h2, ← h3, mul_pow]
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp

/-- The distribution function of a sum of independent exponential variables with rates
`r, 2 r, …, n r`. -/
theorem cdf_hypoexponentialMeasure_add_one_mul (hr : 0 < r) (n : ℕ) (t : ℝ) :
    cdf (hypoexponentialMeasure fun k : Fin n ↦ (k + 1) * r) t =
      if 0 ≤ t then (1 - exp (-(r * t))) ^ n else 0 := by
  induction n generalizing t with
  | zero =>
    rw [hypoexponentialMeasure_of_isEmpty, cdf_eq_real]
    by_cases h : 0 ≤ t <;> simp [measureReal_def, h]
  | succ n ih =>
    have hp (m : ℕ) (k : Fin m) : 0 < ((k : ℝ) + 1) * r := by positivity
    have (m : ℕ) (k : Fin m) : IsProbabilityMeasure (expMeasure (((k : ℝ) + 1) * r)) :=
      isProbabilityMeasure_expMeasure (hp m k)
    have := isProbabilityMeasure_hypoexponentialMeasure (hp n)
    have hn : 0 < ((n : ℝ) + 1) * r := by positivity
    have := isProbabilityMeasure_expMeasure hn
    have hconv : hypoexponentialMeasure (fun k : Fin (n + 1) ↦ ((k : ℝ) + 1) * r) =
        expMeasure ((n + 1) * r) ∗ hypoexponentialMeasure (fun k : Fin n ↦ ((k : ℝ) + 1) * r) := by
      rw [Measure.conv_comm, ← hypoexponentialMeasure_of_unique (fun _ : Fin 1 ↦ ((n : ℝ) + 1) * r),
        hypoexponentialMeasure_conv_hypoexponentialMeasure,
        ← hypoexponentialMeasure_reindex _ finSumFinEquiv]
      congr 1
      ext (k | k) <;> simp
    rw [hconv, Measure.cdf_conv, integral_expMeasure_eq_integral_Ioi hn]
    simp only [ih, smul_eq_mul]
    split_ifs with h
    · rw [← intervalIntegral_mul_exp_mul_one_sub_exp_pow, intervalIntegral.integral_of_le h,
        ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
      by_cases h1 : 0 < s <;> by_cases h2 : s ≤ t <;> simp [indicator, h1, h2]
    · refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      rw [ite_eq_right (by linarith [mem_Ioi.1 hs]), mul_zero]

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
