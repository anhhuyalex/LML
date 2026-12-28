/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Topology.MetricSpace.CoveringNumbers
import LeanMachineLearning.ForMathlib.Probability.Moments.ContinuousProcessChaining

/-!
# The excess risk of a minimizer of a random criterion

Let `R` be a function on a space `T`, for example the risk in a statistical problem, and suppose
that it is minimized through a random approximation. If `t` minimizes the approximation, then
`R t - R t₀ ≤ σ (Z t - Z t₀)`, where `σ Z` is the difference between `R` and the approximation. So
the excess risk `R t - R t₀` is bounded by an increment of the process `Z`.

If `Z` has continuous paths and sub-Gaussian increments, then chaining bounds the increment, and the
excess risk is of the order `σ`. This is improved if `R` satisfies the *margin condition*
`(dist t t₀ / c₁) ^ α ≤ R t - R t₀`: then a small excess risk forces `t` to be close to `t₀`, where
the increments of `Z` are smaller. If the entropy integral up to `δ` is at most `c₂ δ ^ β`, then the
excess risk is of the order `σ ^ (α / (α - β))`.

All bounds hold simultaneously for all `t` with `R t - R t₀ ≤ σ (Z t - Z t₀)`, so no measurable
choice of the minimizer is needed.

## Main results

* `Real.le_rpow_of_le_mul_rpow_of_div_rpow_le`: the margin condition and a modulus of continuity
  bound the excess risk.
* `ProbabilityTheory.measure_exists_le_le_tsum_slices`: the slicing inequality.
* `ProbabilityTheory.measure_exists_excess_lt_le`, `ProbabilityTheory.lintegral_excess_le`: the
  excess risk is of the order `σ`.
* `ProbabilityTheory.measure_exists_rpow_lt_excess_le`: the rate under the margin condition.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problems 5.12 and 5.13.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

/-- **The margin condition and a modulus of continuity** (van Handel, Problem 5.13(c)): if
`r ≤ a d ^ β` and `(d / c) ^ α ≤ r` with `β < α`, then `r ≤ (a c ^ β) ^ (α / (α - β))`. -/
theorem Real.le_rpow_of_le_mul_rpow_of_div_rpow_le {r d a c α β : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hc : 0 < c) (hβ : 0 ≤ β) (hαβ : β < α) (h1 : r ≤ a * d ^ β) (h2 : (d / c) ^ α ≤ r) :
    r ≤ (a * c ^ β) ^ (α / (α - β)) := by
  have hα : 0 < α := hβ.trans_lt hαβ
  have hγ : 0 < α - β := sub_pos.2 hαβ
  have hr0 : 0 ≤ r := (by positivity : 0 ≤ (d / c) ^ α).trans h2
  rcases hr0.eq_or_lt with rfl | hr
  · positivity
  have hd' : d ≤ c * r ^ α⁻¹ :=
    (div_le_iff₀' hc).1 ((Real.le_rpow_inv_iff_of_pos (by positivity) hr0 hα).2 h2)
  have h3 : r ≤ a * c ^ β * r ^ (β / α) := by
    refine h1.trans ((mul_le_mul_of_nonneg_left (rpow_le_rpow hd hd' hβ) ha).trans_eq ?_)
    rw [mul_rpow hc.le (by positivity), ← rpow_mul hr0, inv_mul_eq_div, mul_assoc]
  have h4 : r ^ ((α - β) / α) ≤ a * c ^ β := by
    rw [sub_div, div_self hα.ne', rpow_sub hr, rpow_one]
    exact (div_le_iff₀ (by positivity)).2 h3
  calc r = (r ^ ((α - β) / α)) ^ (α / (α - β)) := by
        rw [← rpow_mul hr0, div_mul_div_cancel₀ hα.ne', div_self hγ.ne', rpow_one]
    _ ≤ _ := rpow_le_rpow (by positivity) h4 (by positivity)

namespace ProbabilityTheory

variable {T Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **The slicing inequality** (van Handel, Problem 5.12(c)). If some `t` satisfies
`δ ≤ r t ≤ Y t`, then it lies in one of the slices `δ 2 ^ k ≤ r t ≤ δ 2 ^ (k + 1)`, where `Y t` is
at least `δ 2 ^ k`. -/
theorem measure_exists_le_le_tsum_slices (r : T → ℝ) (Y : T → Ω → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    μ {ω | ∃ t, δ ≤ r t ∧ r t ≤ Y t ω} ≤
      ∑' k : ℕ, μ {ω | ∃ t, r t ≤ δ * 2 ^ (k + 1) ∧ δ * 2 ^ k ≤ Y t ω} := by
  refine (measure_mono fun ω => ?_).trans (measure_iUnion_le _)
  rintro ⟨t, h1, h2⟩
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near ((one_le_div hδ).2 h1) one_lt_two
  rw [le_div_iff₀' hδ] at hk1
  rw [div_lt_iff₀' hδ] at hk2
  exact mem_iUnion.2 ⟨k, t, hk2.le, hk1.trans h2⟩

variable [PseudoMetricSpace T] {R : T → ℝ} {Z : T → Ω → ℝ} {t₀ : T} {σ : ℝ≥0}

/-- The square root of the logarithm of the external covering number at the radius `ε`. -/
local notation "sqrtLogN(" ε ")" => EReal.toENNReal
  (ENNReal.log (externalCoveringNumber (Real.toNNReal ε) (univ : Set T) : ℝ≥0∞)) ^ (2⁻¹ : ℝ)

/-- **The tail of the excess risk** (van Handel, Problem 5.12(d)). Let `Z` be a process with
continuous paths and sub-Gaussian increments on a space within the distance `D` of `t₀`. For
`x ≥ 1`, with probability at least `1 - exp (-x²)`, every `t` with `R t - R t₀ ≤ σ (Z t - Z t₀)`
satisfies `R t - R t₀ ≤ σ (60 ∫ √(log N(ε)) dε + 15 x D)`. -/
theorem measure_exists_excess_lt_le (hcont : ∀ᵐ ω ∂μ, Continuous fun t => Z t ω) {D x : ℝ≥0}
    (hD : ∀ t, nnDist t t₀ ≤ D) (hx : 1 ≤ x)
    (h : ∀ a b, HasSubgaussianMGF (fun ω => Z a ω - Z b ω) (nnDist a b ^ 2) μ) :
    μ {ω | ∃ t, R t - R t₀ ≤ σ * (Z t ω - Z t₀ ω) ∧
      σ * (60 * (∫⁻ ε in Ioi (0 : ℝ), sqrtLogN(ε)) + 15 * x * D) < ENNReal.ofReal (R t - R t₀)} ≤
        ENNReal.ofReal (Real.exp (-(x : ℝ) ^ 2)) := by
  refine (measure_mono fun ω => ?_).trans
    (measure_exists_lintegral_coveringNumber_lt_sub_le_of_continuous hcont hD hx h)
  rintro ⟨t, h1, h2⟩
  refine ⟨t, lt_of_mul_lt_mul_left' (h2.trans_le ((ENNReal.ofReal_le_ofReal h1).trans_eq ?_))⟩
  rw [ENNReal.ofReal_mul σ.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- **The expected excess risk** (van Handel, Problem 5.13(b)): if `τ ω` satisfies
`R (τ ω) - R t₀ ≤ σ (Z (τ ω) ω - Z t₀ ω)` almost surely, then the mean of `R (τ ω) - R t₀` is at
most `9 σ ∫ √(log N(ε)) dε`. -/
theorem lintegral_excess_le [IsZeroOrProbabilityMeasure μ]
    (hcont : ∀ᵐ ω ∂μ, Continuous fun t => Z t ω)
    (h : ∀ a b, HasSubgaussianMGF (fun ω => Z a ω - Z b ω) (nnDist a b ^ 2) μ) {τ : Ω → T}
    (hτ : ∀ᵐ ω ∂μ, R (τ ω) - R t₀ ≤ σ * (Z (τ ω) ω - Z t₀ ω)) :
    ∫⁻ ω, ENNReal.ofReal (R (τ ω) - R t₀) ∂μ ≤
      σ * (9 * ∫⁻ ε in Ioi (0 : ℝ), sqrtLogN(ε)) := by
  refine (lintegral_mono_ae ?_).trans ((lintegral_const_mul' _ _ ENNReal.coe_ne_top).trans_le
    (mul_le_mul_right
      (lintegral_iSup_ofReal_sub_le_lintegral_coveringNumber_of_continuous hcont h t₀) _))
  filter_upwards [hτ] with ω hω
  refine (ENNReal.ofReal_le_ofReal hω).trans ?_
  rw [ENNReal.ofReal_mul σ.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  exact mul_le_mul_right (le_iSup (fun t => ENNReal.ofReal (Z t ω - Z t₀ ω)) (τ ω)) _

/-- **The excess risk under the margin condition** (van Handel, Problems 5.12(e) and 5.13(d)).
Suppose that `(dist t t₀ / c₁) ^ α ≤ R t - R t₀` for all `t`, and that
`∫₀^δ √(log N(ε)) dε ≤ c₂ δ ^ β` for every distance `δ = dist t t₀`, where `β < α`. For `x ≥ 1`,
with probability at least `1 - exp (-x²)`, every `t` with `R t - R t₀ ≤ σ (Z t - Z t₀)` satisfies
`R t - R t₀ ≤ (σ (360 + 60 x) c₂ c₁ ^ β) ^ (α / (α - β))`. -/
theorem measure_exists_rpow_lt_excess_le (hcont : ∀ᵐ ω ∂μ, Continuous fun t => Z t ω)
    (h : ∀ a b, HasSubgaussianMGF (fun ω => Z a ω - Z b ω) (nnDist a b ^ 2) μ)
    {c₁ α β : ℝ} {c₂ x : ℝ≥0} (hc₁ : 0 < c₁) (hβ : 0 ≤ β) (hαβ : β < α)
    (hR : ∀ t, (dist t t₀ / c₁) ^ α ≤ R t - R t₀)
    (hI : ∀ t, ∫⁻ ε in Ioc (0 : ℝ) (nnDist t t₀), sqrtLogN(ε) ≤ (c₂ * nnDist t t₀ ^ β : ℝ≥0))
    (hx : 1 ≤ x) :
    μ {ω | ∃ t, R t - R t₀ ≤ σ * (Z t ω - Z t₀ ω) ∧
      (σ * ((360 + 60 * x) * c₂) * c₁ ^ β) ^ (α / (α - β)) < R t - R t₀} ≤
        ENNReal.ofReal (Real.exp (-(x : ℝ) ^ 2)) := by
  refine (measure_mono fun ω => ?_).trans (measure_exists_mul_lt_sub_le_of_continuous hcont
    (w := fun t => c₂ * nnDist t t₀ ^ β) ?_ hI hx h)
  · rintro ⟨t, h1, h2⟩
    refine ⟨t, not_le.1 fun hle => h2.not_ge ?_⟩
    refine Real.le_rpow_of_le_mul_rpow_of_div_rpow_le (by positivity) dist_nonneg hc₁ hβ hαβ
      (h1.trans ((mul_le_mul_of_nonneg_left hle σ.coe_nonneg).trans_eq ?_)) (hR t)
    push_cast
    ring
  · exact continuous_const.mul
      ((NNReal.continuous_rpow_const hβ).comp (continuous_id.nnDist continuous_const))

end ProbabilityTheory

end
