/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import TauCeti.Statistics.Samples.EmpiricalMean
import LeanMachineLearning.ForMathlib.Probability.ExcessRisk
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.HoeffdingLogSumExp
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Empirical risk minimization

Let `f t`, `t : T`, be real functions on a probability space `(Y, μ)`. The risk of `t` is the
integral of `f t`. It is estimated by the mean of `f t` over a sample `y 1, …, y n` of independent
points with the law `μ`, and `t` is chosen as a minimizer of this empirical mean. We bound the
excess risk `∫ f t - ∫ f t₀` over a point `t₀`, for example a minimizer of the risk.

The space `T` carries a pseudometric with `|f s y - f t y| ≤ dist s t` for all `y`, for example the
uniform distance. By Hoeffding's lemma the process `√n (∫ f t - mean of f t)` is sub-Gaussian for
this distance, so the results on the excess risk of a random criterion apply. The bounds hold for
all `t` whose empirical mean is at most that of `t₀`, in particular for every minimizer.

## Main results

* `ProbabilityTheory.hasSubgaussianMGF_sqrt_mul_integral_sub_empiricalMean`: the increments of the
  empirical process.
* `ProbabilityTheory.measure_pi_exists_excessRisk_lt_le`: the excess risk is of the order `n⁻¹ᐟ²`.
* `ProbabilityTheory.lintegral_excessRisk_le`: the same for its expectation.
* `ProbabilityTheory.measure_pi_exists_rpow_lt_excessRisk_le`: the rate `n ^ (-α / (2 (α - β)))`
  under the margin condition.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problems 5.12 and 5.13.
-/

public section

open MeasureTheory Metric Set
open TauCeti (empiricalMean)
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {T Y : Type*} [PseudoMetricSpace T] {mY : MeasurableSpace Y} {μ : Measure Y}
  [IsProbabilityMeasure μ] {f : T → Y → ℝ} {t₀ : T} {n : ℕ}

/-- The square root of the logarithm of the external covering number at the radius `ε`. -/
local notation "sqrtLogN(" ε ")" => EReal.toENNReal
  (ENNReal.log (externalCoveringNumber (Real.toNNReal ε) (univ : Set T) : ℝ≥0∞)) ^ (2⁻¹ : ℝ)

omit [PseudoMetricSpace T] in
private lemma empiricalMean_sub (s t : T) (y : Fin n → Y) :
    empiricalMean (fun z => f s z - f t z) y = empiricalMean (f s) y - empiricalMean (f t) y := by
  simp only [TauCeti.empiricalMean_def, Finset.sum_sub_distrib, sub_div]

/-- **The increments of the empirical process are sub-Gaussian** (van Handel, Problem 5.12(b)) for
every distance which dominates the uniform distance of the functions. -/
theorem hasSubgaussianMGF_sqrt_mul_integral_sub_empiricalMean (hf : ∀ t, Integrable (f t) μ)
    (hd : ∀ s t y, |f s y - f t y| ≤ dist s t) (s t : T) :
    HasSubgaussianMGF (fun y : Fin n → Y => √n * (∫ z, f s z ∂μ - empiricalMean (f s) y) -
      √n * (∫ z, f t z ∂μ - empiricalMean (f t) y)) (nnDist s t ^ 2)
        (Measure.pi fun _ : Fin n => μ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := (hasSubgaussianMGF_sum_comp_pi (ι := Fin n) μ (ψ := fun z => f s z - f t z)
    ((hf s).sub (hf t)).aemeasurable (lo := -dist s t) (hi := dist s t)
      (.of_forall fun y => abs_le.1 (hd s t y))).const_mul (-(√n)⁻¹)
  refine (h.congr (.of_forall fun y => ?_)).mono (le_of_eq ?_)
  · have hsq : √(n : ℝ) * √n = n := Real.mul_self_sqrt hn'.le
    have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn').ne'
    simp only [Fintype.card_fin, TauCeti.empiricalMean_def, integral_sub (hf s) (hf t),
      Finset.sum_sub_distrib]
    field_simp
    rw [Real.sq_sqrt hn'.le]
    ring
  · refine NNReal.coe_injective ?_
    change (-(√(n : ℝ))⁻¹) ^ 2 * (Fintype.card (Fin n) *
      (‖dist s t - -dist s t‖ / 2) ^ 2) = dist s t ^ 2
    rw [Fintype.card_fin, Real.norm_of_nonneg (by linarith [dist_nonneg (x := s) (y := t)])]
    field_simp
    rw [Real.sq_sqrt hn'.le]
    ring

/-- The paths of the empirical process are continuous. -/
private lemma continuous_sqrt_mul_integral_sub_empiricalMean (hf : ∀ t, Integrable (f t) μ)
    (hd : ∀ s t y, |f s y - f t y| ≤ dist s t) (y : Fin n → Y) :
    Continuous fun t => √n * (∫ z, f t z ∂μ - empiricalMean (f t) y) := by
  refine continuous_const.mul (LipschitzWith.of_dist_le_mul (K := 2) fun s t => ?_).continuous
  have h := TauCeti.abs_empiricalMean_sub_integral_le (hd s t) μ y
  rw [empiricalMean_sub, integral_sub (hf s) (hf t)] at h
  rw [Real.dist_eq, abs_sub_comm]
  exact (le_of_eq (congrArg abs (by ring))).trans h

omit [PseudoMetricSpace T] [IsProbabilityMeasure μ] in
/-- If the empirical mean of `f t` is at most that of `f t₀`, then the excess risk of `t` is at most
an increment of the empirical process. -/
private lemma integral_sub_integral_le (hn : n ≠ 0) {t : T} {y : Fin n → Y}
    (h : empiricalMean (f t) y ≤ empiricalMean (f t₀) y) :
    ∫ z, f t z ∂μ - ∫ z, f t₀ z ∂μ ≤ ((NNReal.sqrt n)⁻¹ : ℝ≥0) *
      (√n * (∫ z, f t z ∂μ - empiricalMean (f t) y) -
        √n * (∫ z, f t₀ z ∂μ - empiricalMean (f t₀) y)) := by
  have hs : √(n : ℝ) ≠ 0 := by positivity
  rw [← mul_sub, NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_natCast]
  rw [inv_mul_cancel_left₀ hs]
  linarith

/-- **The excess risk is of the order `n⁻¹ᐟ²`** (van Handel, Problem 5.12(d)). For `x ≥ 1`, with
probability at least `1 - exp (-x²)`, every `t` whose empirical risk is at most that of `t₀` has the
excess risk at most `n⁻¹ᐟ² (60 ∫ √(log N(ε)) dε + 15 x D)`, where `D` bounds the distances from
`t₀`. -/
theorem measure_pi_exists_excessRisk_lt_le (hf : ∀ t, Integrable (f t) μ)
    (hd : ∀ s t y, |f s y - f t y| ≤ dist s t) (hn : n ≠ 0) {D x : ℝ≥0}
    (hD : ∀ t, nnDist t t₀ ≤ D) (hx : 1 ≤ x) :
    Measure.pi (fun _ : Fin n => μ) {y | ∃ t, empiricalMean (f t) y ≤ empiricalMean (f t₀) y ∧
      ((NNReal.sqrt n)⁻¹ : ℝ≥0) * (60 * (∫⁻ ε in Ioi (0 : ℝ), sqrtLogN(ε)) + 15 * x * D) <
        ENNReal.ofReal (∫ z, f t z ∂μ - ∫ z, f t₀ z ∂μ)} ≤
      ENNReal.ofReal (Real.exp (-(x : ℝ) ^ 2)) := by
  refine (measure_mono fun y => ?_).trans
    (measure_exists_excess_lt_le (R := fun t => ∫ z, f t z ∂μ) (σ := (NNReal.sqrt n)⁻¹)
      (.of_forall (continuous_sqrt_mul_integral_sub_empiricalMean hf hd)) hD hx
        (hasSubgaussianMGF_sqrt_mul_integral_sub_empiricalMean hf hd))
  rintro ⟨t, h1, h2⟩
  exact ⟨t, integral_sub_integral_le hn h1, h2⟩

/-- **The expected excess risk is of the order `n⁻¹ᐟ²`** (van Handel, Problem 5.13(b)) for every
rule `τ` which almost surely chooses a point with an empirical risk at most that of `t₀`. -/
theorem lintegral_excessRisk_le (hf : ∀ t, Integrable (f t) μ)
    (hd : ∀ s t y, |f s y - f t y| ≤ dist s t) (hn : n ≠ 0) {τ : (Fin n → Y) → T}
    (hτ : ∀ᵐ y ∂Measure.pi fun _ : Fin n => μ,
      empiricalMean (f (τ y)) y ≤ empiricalMean (f t₀) y) :
    ∫⁻ y, ENNReal.ofReal (∫ z, f (τ y) z ∂μ - ∫ z, f t₀ z ∂μ) ∂Measure.pi (fun _ : Fin n => μ) ≤
      ((NNReal.sqrt n)⁻¹ : ℝ≥0) * (9 * ∫⁻ ε in Ioi (0 : ℝ), sqrtLogN(ε)) :=
  lintegral_excess_le (R := fun t => ∫ z, f t z ∂μ)
    (.of_forall (continuous_sqrt_mul_integral_sub_empiricalMean hf hd))
    (hasSubgaussianMGF_sqrt_mul_integral_sub_empiricalMean hf hd)
    (hτ.mono fun _ h => integral_sub_integral_le hn h)

/-- **The rate under the margin condition** (van Handel, Problems 5.12(e) and 5.13(d)). Suppose that
`(dist t t₀ / c₁) ^ α ≤ ∫ f t - ∫ f t₀` for all `t`, and that `∫₀^δ √(log N(ε)) dε ≤ c₂ δ ^ β` for
every distance `δ = dist t t₀`, where `β < α`. For `x ≥ 1`, with probability at least
`1 - exp (-x²)`, every `t` whose empirical risk is at most that of `t₀` has the excess risk at most
`((360 + 60 x) c₂ c₁ ^ β) ^ (α / (α - β)) * n ^ (-α / (2 (α - β)))`. -/
theorem measure_pi_exists_rpow_lt_excessRisk_le (hf : ∀ t, Integrable (f t) μ)
    (hd : ∀ s t y, |f s y - f t y| ≤ dist s t) (hn : n ≠ 0) {c₁ α β : ℝ} {c₂ x : ℝ≥0}
    (hc₁ : 0 < c₁) (hβ : 0 ≤ β) (hαβ : β < α)
    (hR : ∀ t, (dist t t₀ / c₁) ^ α ≤ ∫ z, f t z ∂μ - ∫ z, f t₀ z ∂μ)
    (hI : ∀ t, ∫⁻ ε in Ioc (0 : ℝ) (nnDist t t₀), sqrtLogN(ε) ≤ (c₂ * nnDist t t₀ ^ β : ℝ≥0))
    (hx : 1 ≤ x) :
    Measure.pi (fun _ : Fin n => μ) {y | ∃ t, empiricalMean (f t) y ≤ empiricalMean (f t₀) y ∧
      ((360 + 60 * x) * c₂ * c₁ ^ β) ^ (α / (α - β)) * (n : ℝ) ^ (-(α / (2 * (α - β)))) <
        ∫ z, f t z ∂μ - ∫ z, f t₀ z ∂μ} ≤
      ENNReal.ofReal (Real.exp (-(x : ℝ) ^ 2)) := by
  refine (measure_mono fun y => ?_).trans
    (measure_exists_rpow_lt_excess_le (R := fun t => ∫ z, f t z ∂μ) (σ := (NNReal.sqrt n)⁻¹)
      (.of_forall (continuous_sqrt_mul_integral_sub_empiricalMean hf hd))
      (hasSubgaussianMGF_sqrt_mul_integral_sub_empiricalMean hf hd) hc₁ hβ hαβ hR hI hx)
  rintro ⟨t, h1, h2⟩
  refine ⟨t, integral_sub_integral_le hn h1, lt_of_eq_of_lt ?_ h2⟩
  rw [mul_assoc, mul_comm, Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  rw [NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_natCast, Real.sqrt_eq_rpow]
  rw [← Real.rpow_neg (by positivity), ← Real.rpow_mul (by positivity)]
  congr 1
  field_simp

end ProbabilityTheory

end
