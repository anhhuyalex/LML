/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Chernoff bounds and moment bounds

For a random variable `X` and `t > 0`, Markov's inequality bounds the probability of `t ≤ X` by
`E (X⁺) ^ p / t ^ p` for every `p > 0`, and by `exp (-s t) E exp (s X)` for every `s ≥ 0`. The best
bound of the first kind is never worse than the best one of the second kind. For integers `p ≥ 1`
together with the probability of `0 < X`, which is the limit for `p → 0`, this follows from the
power series of the exponential function.

## Main results

* `ProbabilityTheory.measureReal_ge_le_integral_posPart_rpow_div`: the moment bound.
* `ProbabilityTheory.le_exp_mul_mgf_of_forall_le_moment`: a lower bound of all integer moment bounds
  is a lower bound of every Chernoff bound.
* `ProbabilityTheory.iInf_moment_le_exp_mul_mgf`: the infimum over all real exponents.
* `ProbabilityTheory.forall_two_le_moment_and_exp_mul_mgf_lt_two`: the integers `p ≥ 1` alone are
  not enough. This is a counterexample to Exercise 2.5 of the book of Boucheron, Lugosi and Massart.

## References

* R. van Handel, *Probability in High Dimension*, Problem 3.3.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 2.5.
-/

open Filter MeasureTheory Real Set
open scoped Topology Nat

public section

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
  {m p s t : ℝ}

/-- **The moment bound for the upper tail**, by Markov's inequality. -/
theorem measureReal_ge_le_integral_posPart_rpow_div [IsFiniteMeasure μ] (hp : 0 ≤ p)
    (hint : Integrable (fun ω ↦ max (X ω) 0 ^ p) μ) (ht : 0 < t) :
    μ.real {ω | t ≤ X ω} ≤ (∫ ω, max (X ω) 0 ^ p ∂μ) / t ^ p := by
  rw [le_div_iff₀' (rpow_pos_of_pos ht p)]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω ↦ ?_) (by positivity)).trans
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ by positivity) hint (t ^ p))
  exact rpow_le_rpow ht.le (le_max_of_le_left hω) hp

/-- **Integer moments are at least as good as the Chernoff bound.** If `m` is at most the measure of
`0 < X` and at most `E (X⁺) ^ k / t ^ k` for all integers `k ≥ 1`, then `m` is at most
`exp (-s t) E exp (s X)` for all `s ≥ 0`. -/
theorem le_exp_mul_mgf_of_forall_le_moment (hX : AEMeasurable X μ) (hs : 0 ≤ s) (ht : 0 < t)
    (hint : Integrable (fun ω ↦ exp (s * X ω)) μ) (h0 : m ≤ μ.real {ω | 0 < X ω})
    (h : ∀ k : ℕ, k ≠ 0 → m ≤ (∫ ω, max (X ω) 0 ^ k ∂μ) / t ^ k) :
    m ≤ exp (-(s * t)) * mgf X μ s := by
  have hS : NullMeasurableSet {ω | 0 < X ω} μ := hX.nullMeasurableSet_preimage measurableSet_Ioi
  have hbound (k : ℕ) (ω : Ω) :
      {ω | 0 < X ω}.indicator (fun ω ↦ (s * X ω) ^ k / k !) ω ≤ exp (s * X ω) :=
    indicator_apply_le' (fun hω ↦ pow_div_factorial_le_exp _ (mul_nonneg hs (le_of_lt hω)) k)
      fun _ ↦ (exp_pos _).le
  have hnn (k : ℕ) (ω : Ω) : 0 ≤ {ω | 0 < X ω}.indicator (fun ω ↦ (s * X ω) ^ k / k !) ω :=
    indicator_nonneg (fun ω (hω : 0 < X ω) ↦ by positivity) ω
  have hi (k : ℕ) : Integrable ({ω | 0 < X ω}.indicator fun ω ↦ (s * X ω) ^ k / k !) μ :=
    hint.mono' ((AEMeasurable.aestronglyMeasurable (by fun_prop)).indicator₀ hS)
      (ae_of_all _ fun ω ↦ by
        rw [norm_of_nonneg (hnn k ω)]
        exact hbound k ω)
  have hterm (k : ℕ) : (s * t) ^ k / k ! * m ≤
      ∫ ω, {ω | 0 < X ω}.indicator (fun ω ↦ (s * X ω) ^ k / k !) ω ∂μ := by
    rcases eq_or_ne k 0 with rfl | hk
    · simpa [integral_indicator₀ hS] using h0
    have hk' : (fun ω ↦ {ω | 0 < X ω}.indicator (fun ω ↦ (s * X ω) ^ k / k !) ω) =
        fun ω ↦ s ^ k / k ! * max (X ω) 0 ^ k := by
      funext ω
      by_cases hω : 0 < X ω
      · rw [indicator_of_mem (by exact hω), max_eq_left hω.le]
        ring
      · rw [indicator_of_notMem (by exact hω), max_eq_right (not_lt.1 hω), zero_pow hk, mul_zero]
    rw [hk', integral_const_mul]
    calc (s * t) ^ k / k ! * m ≤ (s * t) ^ k / k ! * ((∫ ω, max (X ω) 0 ^ k ∂μ) / t ^ k) := by
          gcongr
          exact h k hk
      _ = s ^ k / k ! * ∫ ω, max (X ω) 0 ^ k ∂μ := by
          rw [mul_pow]
          field
  have hsum : HasSum (fun k : ℕ ↦ (s * t) ^ k / k ! * m) (exp (s * t) * m) := by
    rw [exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (s * t)).mul_right m
  rw [exp_neg, ← div_eq_inv_mul, le_div_iff₀' (exp_pos _)]
  refine le_of_tendsto hsum.tendsto_sum_nat (.of_forall fun n ↦ ?_)
  refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans ?_
  rw [← integral_finsetSum _ fun k _ ↦ hi k]
  refine integral_mono (integrable_finsetSum _ fun k _ ↦ hi k) hint fun ω ↦ ?_
  by_cases hω : 0 < X ω
  · simp only [indicator_of_mem (show ω ∈ {ω | 0 < X ω} from hω)]
    exact sum_le_exp_of_nonneg (by positivity) n
  · simp only [indicator_of_notMem (show ω ∉ {ω | 0 < X ω} from hω), Finset.sum_const_zero]
    exact (exp_pos _).le

/-- A small power of the positive part is bounded by an exponential function. -/
private theorem posPart_rpow_le (hs : 0 < s) (hp : 0 ≤ p) (hp1 : p ≤ 1) (x : ℝ) :
    max x 0 ^ p ≤ 1 + exp (s * x) / s := by
  have hx : max x 0 ≤ exp (s * x) / s := by
    refine max_le ?_ (by positivity)
    rw [le_div_iff₀' hs]
    linarith [add_one_le_exp (s * x)]
  rcases le_total (max x 0) 1 with h | h
  · linarith [rpow_le_one (le_max_right x 0) h hp, div_nonneg (exp_pos (s * x)).le hs.le]
  · refine (rpow_le_rpow_of_exponent_le h hp1).trans ?_
    rw [rpow_one]
    linarith

/-- **The best moment bound is at least as good as the Chernoff bound.** -/
theorem iInf_moment_le_exp_mul_mgf [IsFiniteMeasure μ] (hX : AEMeasurable X μ) (hs : 0 < s)
    (ht : 0 < t) (hint : Integrable (fun ω ↦ exp (s * X ω)) μ) :
    ⨅ p : Ioi (0 : ℝ), (∫ ω, max (X ω) 0 ^ (p : ℝ) ∂μ) / t ^ (p : ℝ) ≤
      exp (-(s * t)) * mgf X μ s := by
  have hbdd : BddBelow (range fun p : Ioi (0 : ℝ) ↦
      (∫ ω, max (X ω) 0 ^ (p : ℝ) ∂μ) / t ^ (p : ℝ)) :=
    ⟨0, forall_mem_range.2 fun p ↦ div_nonneg (integral_nonneg fun ω ↦ by positivity)
      (by positivity)⟩
  refine le_exp_mul_mgf_of_forall_le_moment hX hs.le ht hint ?_ fun k hk ↦ ?_
  · have hS : NullMeasurableSet {ω | 0 < X ω} μ := hX.nullMeasurableSet_preimage measurableSet_Ioi
    have hlim : Tendsto (fun p : ℝ ↦ (∫ ω, max (X ω) 0 ^ p ∂μ) / t ^ p) (𝓝[>] 0)
        (𝓝 (μ.real {ω | 0 < X ω})) := by
      have h1 : Tendsto (fun p : ℝ ↦ t ^ p) (𝓝[>] 0) (𝓝 1) := by
        simpa using ((continuous_const_rpow ht.ne').tendsto 0).mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun p : ℝ ↦ ∫ ω, max (X ω) 0 ^ p ∂μ) (𝓝[>] 0)
          (𝓝 (∫ ω, {ω | 0 < X ω}.indicator 1 ω ∂μ)) := by
        refine tendsto_integral_filter_of_dominated_convergence
          (fun ω ↦ 1 + exp (s * X ω) / s) (.of_forall fun p ↦
            AEMeasurable.aestronglyMeasurable (by fun_prop)) ?_
          ((integrable_const 1).add (hint.div_const s)) (ae_of_all _ fun ω ↦ ?_)
        · filter_upwards [Ioo_mem_nhdsGT one_pos] with p hp
          refine ae_of_all _ fun ω ↦ ?_
          rw [norm_of_nonneg (by positivity)]
          exact posPart_rpow_le hs hp.1.le hp.2.le (X ω)
        · by_cases hω : 0 < X ω
          · rw [indicator_of_mem (by exact hω), max_eq_left hω.le]
            simpa using ((continuous_const_rpow hω.ne').tendsto 0).mono_left nhdsWithin_le_nhds
          · rw [indicator_of_notMem (by exact hω), max_eq_right (not_lt.1 hω)]
            exact tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun p hp ↦
              (zero_rpow (ne_of_gt hp)).symm)
      rw [integral_indicator₀ hS] at h2
      simpa [Pi.div_def] using h2.div h1 one_ne_zero
    exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun p hp ↦ ciInf_le hbdd ⟨p, hp⟩)
  · simpa only [rpow_natCast] using
      ciInf_le hbdd ⟨(k : ℝ), mem_Ioi.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hk))⟩

/-- **The exponent `0` is needed** in `le_exp_mul_mgf_of_forall_le_moment`: for the constant `X = 2`
and `t = 1` every moment bound with an integer exponent `q ≥ 1` is at least `2`, but a Chernoff
bound is less than `2`. -/
theorem forall_two_le_moment_and_exp_mul_mgf_lt_two :
    (∀ q : ℕ, q ≠ 0 → 2 ≤ (∫ y, y ^ q ∂Measure.dirac (2 : ℝ)) / 1 ^ q) ∧
      exp (-(1 / 4 * 1)) * mgf id (Measure.dirac (2 : ℝ)) (1 / 4) < 2 := by
  refine ⟨fun q hq ↦ ?_, ?_⟩
  · rw [integral_dirac, one_pow, div_one]
    exact le_self_pow₀ one_le_two hq
  · rw [mgf, integral_dirac, ← exp_add, ← lt_log_iff_exp_lt two_pos]
    norm_num
    linarith [log_two_gt_d9]

end ProbabilityTheory
