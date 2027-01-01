/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Log.OneAddPow
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Slutsky
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Dirichlet.Marginal
import TauCeti.Probability.Distributions.Dirichlet.Spacing
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.OrderStatistic.Basic
import TauCeti.Probability.Distributions.OrderStatistic.Independent

/-!
# Variances and gaps of the order statistics of a uniform sample

The `k`-th order statistic of `n` independent uniform variables on `[0, 1]` has a beta law, and the
gaps have a Dirichlet law. So every gap has the beta law with the parameters `1` and `n`, and `n`
times a gap converges in distribution to an exponential variable.

The Efron-Stein inequality bounds the variance of `X₍ₖ₎` by the mean of
`(k + 1) (X₍ₖ₊₁₎ - X₍ₖ₎) ^ 2`, which is the jackknife estimate of the variance
(`ProbabilityTheory.memLp_and_variance_orderStatistic_le`). For uniform variables and
`(k + 1) / n → p`, the variance times `n` tends to `p (1 - p)`, the mean of the estimate times `n`
tends to `2 p`, and the estimate times `n` converges in distribution to `p E ^ 2` with an
exponential variable `E`. So the estimate is not consistent.

## Main results

* `ProbabilityTheory.variance_orderStatistic_pi_uniformMeasure`: the variance.
* `ProbabilityTheory.map_orderStatistic_sub_pi_uniformMeasure`,
  `ProbabilityTheory.integral_orderStatistic_sub_sq_pi_uniformMeasure`: the law and the mean square
  of a gap.
* `ProbabilityTheory.tendstoInDistribution_natCast_mul_orderStatistic_sub`,
  `ProbabilityTheory.tendstoInDistribution_jackknife_orderStatistic`,
  `ProbabilityTheory.tendsto_natCast_mul_variance_orderStatistic`: the limits.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercises 3.3 and 3.6.
-/

open MeasureTheory TauCeti TauCeti.Probability Filter
open scoped Topology

public section

namespace ProbabilityTheory

variable {n : ℕ}

/-- **The variance of an order statistic of a uniform sample**: for the `k`-th smallest of `n`
variables, counted from `0`, it is `(k + 1) (n - k) / ((n + 1) ^ 2 (n + 2))`. -/
theorem variance_orderStatistic_pi_uniformMeasure (k : Fin n) :
    Var[orderStatistic k; Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1] =
      (k + 1) * (n - k) / ((n + 1) ^ 2 * (n + 2)) := by
  have hk : 0 < (n : ℝ) - k := sub_pos.2 (Nat.cast_lt.2 k.is_lt)
  have h : HasLaw (orderStatistic k) (betaMeasure ((k : ℝ) + 1) ((n : ℝ) - k))
      (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1) :=
    ⟨(measurable_orderStatistic k).aemeasurable, map_orderStatistic_pi_uniformMeasure k⟩
  rw [h.variance_eq, variance_id_betaMeasure (by positivity) hk]
  congr 1
  ring

/-- **The law of a gap of a uniform sample**: the difference between two consecutive order
statistics of `n` variables has the beta law with the parameters `1` and `n`, at every position. -/
theorem map_orderStatistic_sub_pi_uniformMeasure {k : ℕ} (hk : k + 1 < n) :
    (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1).map (fun x ↦ orderStatistic ⟨k + 1, hk⟩ x -
      orderStatistic ⟨k, k.lt_succ_self.trans hk⟩ x) = betaMeasure 1 n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : Measurable fun x : Fin (m + 1) → ℝ ↦ (EuclideanSpace.equiv (Fin (m + 1 + 1)) ℝ).symm
      (tupleSpacings 0 1 fun i ↦ orderStatistic i x) :=
    (EuclideanSpace.equiv (Fin (m + 1 + 1)) ℝ).symm.continuous.measurable.comp
      ((measurable_tupleSpacings 0 1).comp measurable_orderStatistics)
  have hd := map_eval_dirichletMeasure (a := fun _ : Fin (m + 1 + 1) ↦ (1 : ℝ))
    (fun _ ↦ one_pos) (⟨k, by omega⟩ : Fin m).castSucc.succ
  rw [← map_tupleSpacings_orderStatistics_pi_uniformMeasure, Measure.map_map (by fun_prop) hm] at hd
  convert hd using 2
  · ext x
    exact (tupleSpacings_castSucc_succ 0 1 (fun i ↦ orderStatistic i x) ⟨k, by omega⟩).symm
  · simp [Finset.filter_ne']

/-- **The mean square of a gap of a uniform sample** is `2 / ((n + 1) (n + 2))`. -/
theorem integral_orderStatistic_sub_sq_pi_uniformMeasure {k : ℕ} (hk : k + 1 < n) :
    ∫ x, (orderStatistic ⟨k + 1, hk⟩ x - orderStatistic ⟨k, k.lt_succ_self.trans hk⟩ x) ^ 2
      ∂Measure.pi (fun _ : Fin n ↦ uniformMeasure 0 1) = 2 / ((n + 1) * (n + 2)) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have h : HasLaw (fun x ↦ orderStatistic ⟨k + 1, hk⟩ x -
      orderStatistic ⟨k, k.lt_succ_self.trans hk⟩ x) (betaMeasure 1 n)
      (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1) :=
    ⟨((measurable_orderStatistic _).sub (measurable_orderStatistic _)).aemeasurable,
      map_orderStatistic_sub_pi_uniformMeasure hk⟩
  refine (h.integral_comp (f := fun t ↦ t ^ 2) (by fun_prop)).trans ?_
  rw [integral_pow_betaMeasure_eq_prod one_pos hn, Finset.prod_range_succ, Finset.prod_range_one]
  push_cast
  field_simp
  ring

/-- The distribution function of the beta law with the parameters `1` and `n`, the law of the
smallest of `n` uniform variables. -/
theorem cdf_betaMeasure_one_natCast {n : ℕ} (hn : n ≠ 0) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    cdf (betaMeasure 1 n) t = 1 - (1 - t) ^ n := by
  have : NeZero n := ⟨hn⟩
  have := isProbabilityMeasure_uniformMeasure (zero_lt_one' ℝ)
  have hc : cdf (uniformMeasure 0 1) t = t := by
    rw [cdf_uniformMeasure zero_lt_one]
    split_ifs <;> simp_all <;> linarith
  rw [← map_orderStatistic_zero_pi_uniformMeasure, cdf_map_orderStatistic_zero_pi, hc]
  simp

/-- **The limit law of a gap of a uniform sample**: `N` times a gap of a sample of size `N`
converges in distribution to an exponential variable with rate `1`, whatever the positions of the
gaps are. -/
theorem tendstoInDistribution_natCast_mul_orderStatistic_sub {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {N k : ι → ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {E : Ω → ℝ}
    (hE : HasLaw E (expMeasure 1) P) (hk : ∀ i, k i + 1 < N i) (hN : Tendsto N l atTop) :
    TendstoInDistribution (fun i (x : Fin (N i) → ℝ) ↦ N i * (orderStatistic ⟨k i + 1, hk i⟩ x -
      orderStatistic ⟨k i, (k i).lt_succ_self.trans (hk i)⟩ x)) l E
      (fun i ↦ Measure.pi fun _ : Fin (N i) ↦ uniformMeasure 0 1) P := by
  have := isProbabilityMeasure_uniformMeasure (zero_lt_one' ℝ)
  have hm (i : ι) : Measurable fun x : Fin (N i) → ℝ ↦ orderStatistic ⟨k i + 1, hk i⟩ x -
      orderStatistic ⟨k i, (k i).lt_succ_self.trans (hk i)⟩ x :=
    (measurable_orderStatistic _).sub (measurable_orderStatistic _)
  refine .of_tendsto_cdf (fun i ↦ ((hm i).const_mul _).aemeasurable) hE.aemeasurable fun t ↦ ?_
  have hN0 (i : ι) : 0 < (N i : ℝ) := Nat.cast_pos.2 (by have := hk i; omega)
  have hcdf (i : ι) : cdf ((Measure.pi fun _ : Fin (N i) ↦ uniformMeasure 0 1).map fun x ↦ N i *
      (orderStatistic ⟨k i + 1, hk i⟩ x -
        orderStatistic ⟨k i, (k i).lt_succ_self.trans (hk i)⟩ x)) t =
      cdf (betaMeasure 1 (N i)) (t / N i) := by
    rw [← map_orderStatistic_sub_pi_uniformMeasure (hk i), cdf_eq_real, cdf_eq_real]
    rw [map_measureReal_apply ((hm i).const_mul _) measurableSet_Iic,
      map_measureReal_apply (hm i) measurableSet_Iic]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, le_div_iff₀' (hN0 i)]
  simp only [hcdf, hE.map_eq, cdf_expMeasure_eq one_pos, one_mul]
  have hNt : Tendsto (fun i ↦ (N i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  split_ifs with ht
  · have h1 : Tendsto (fun i ↦ 1 - (1 + -(t / N i)) ^ N i) l (𝓝 (1 - Real.exp (-t))) := by
      refine (Real.tendsto_one_add_pow_exp_of_tendsto_mul hN ?_).const_sub 1
      refine tendsto_const_nhds.congr fun i ↦ ?_
      have := (hN0 i).ne'
      field_simp
    refine h1.congr' ?_
    filter_upwards [hNt.eventually_ge_atTop t] with i hi
    rw [cdf_betaMeasure_one_natCast (by have := hk i; omega) (by have := hN0 i; positivity)
      ((div_le_one (hN0 i)).2 hi), sub_eq_add_neg 1 (t / _)]
  · refine tendsto_const_nhds.congr fun i ↦ ?_
    have hb := isProbabilityMeasureBeta one_pos (hN0 i)
    refine (le_antisymm ?_ (cdf_nonneg _ _)).symm
    refine (monotone_cdf _ (div_nonpos_of_nonpos_of_nonneg (not_le.1 ht).le (hN0 i).le)).trans ?_
    rw [cdf_betaMeasure_one_natCast (by have := hk i; omega) le_rfl zero_le_one]
    simp

/-- **The limit law of the jackknife estimate of the variance of a uniform quantile.** Let
`(k + 1) / N → p`. The estimate `(k + 1) (X₍ₖ₊₁₎ - X₍ₖ₎) ^ 2` of the variance of `X₍ₖ₎`, multiplied
by `N`, converges in distribution to `p E ^ 2`, where `E` is exponential with rate `1`. The limit is
not constant. -/
theorem tendstoInDistribution_jackknife_orderStatistic {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {N k : ι → ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {E : Ω → ℝ}
    (hE : HasLaw E (expMeasure 1) P) (hk : ∀ i, k i + 1 < N i) (hN : Tendsto N l atTop)
    {p : ℝ} (hp : Tendsto (fun i ↦ ((k i : ℝ) + 1) / N i) l (𝓝 p)) :
    TendstoInDistribution (fun i (x : Fin (N i) → ℝ) ↦ N i * ((k i + 1) *
      (orderStatistic ⟨k i + 1, hk i⟩ x -
        orderStatistic ⟨k i, (k i).lt_succ_self.trans (hk i)⟩ x) ^ 2)) l (fun ω ↦ p * E ω ^ 2)
      (fun i ↦ Measure.pi fun _ : Fin (N i) ↦ uniformMeasure 0 1) P := by
  have h := ((tendstoInDistribution_natCast_mul_orderStatistic_sub hE hk hN).continuous_comp
    (continuous_pow 2)).smul_of_tendsto hp
  refine h.congr (fun i ↦ .of_forall fun x ↦ ?_) (.of_forall fun e ↦ ?_)
  · have hN0 : (N i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := hk i; omega)
    simp only [Function.comp_apply, smul_eq_mul]
    field_simp
  · simp

/-- **The two sides of the jackknife bound for a uniform quantile.** If `(k + 1) / N → p`, then `N`
times the variance of `X₍ₖ₎` tends to `p (1 - p)`, and `N` times the bound
`(k + 1) E (X₍ₖ₊₁₎ - X₍ₖ₎) ^ 2` tends to `2 p`. -/
theorem tendsto_natCast_mul_variance_orderStatistic {ι : Type*} {l : Filter ι} {N k : ι → ℕ}
    (hk : ∀ i, k i + 1 < N i) (hN : Tendsto N l atTop) {p : ℝ}
    (hp : Tendsto (fun i ↦ ((k i : ℝ) + 1) / N i) l (𝓝 p)) :
    Tendsto (fun i ↦ N i * Var[orderStatistic ⟨k i, (k i).lt_succ_self.trans (hk i)⟩;
      Measure.pi fun _ : Fin (N i) ↦ uniformMeasure 0 1]) l (𝓝 (p * (1 - p))) ∧
    Tendsto (fun i ↦ N i * ((k i + 1) * ∫ x, (orderStatistic ⟨k i + 1, hk i⟩ x -
      orderStatistic ⟨k i, (k i).lt_succ_self.trans (hk i)⟩ x) ^ 2
        ∂Measure.pi fun _ : Fin (N i) ↦ uniformMeasure 0 1)) l (𝓝 (2 * p)) := by
  have hinv : Tendsto (fun i ↦ ((N i : ℝ))⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hN0 (i : ι) : (N i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := hk i; omega)
  have h1 := (hinv.const_add 1)
  have h2 := (hinv.const_mul 2).const_add 1
  constructor
  · have h := (hp.mul ((hp.const_sub 1).add hinv)).div ((h1.pow 2).mul h2) (by norm_num)
    simp only [add_zero, mul_zero, one_pow, mul_one, div_one] at h
    refine h.congr fun i ↦ ?_
    have := hN0 i
    rw [variance_orderStatistic_pi_uniformMeasure, Pi.div_apply]
    field_simp
    ring
  · have h := (hp.const_mul 2).div (h1.mul h2) (by norm_num)
    simp only [add_zero, mul_zero, mul_one, div_one] at h
    refine h.congr fun i ↦ ?_
    have := hN0 i
    rw [integral_orderStatistic_sub_sq_pi_uniformMeasure, Pi.div_apply]
    field_simp

end ProbabilityTheory
