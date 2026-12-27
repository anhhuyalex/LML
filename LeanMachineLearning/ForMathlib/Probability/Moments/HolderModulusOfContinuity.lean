/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Topology.MetricSpace.CoveringExponent
public import Mathlib.Topology.MetricSpace.Snowflaking
import LeanMachineLearning.ForMathlib.Probability.Moments.ModulusOfContinuity
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.EntropyIntegralCoveringExponent
import TauCeti.Analysis.Real.Sqrt

/-!
# The modulus of continuity on a set with a covering exponent

Let `X` be a real process on a pseudometric space whose increments `X a - X b` are sub-Gaussian with
variance proxy `dist a b ^ (2 α)`, `0 < α ≤ 1`, and let `A` be a set whose covering numbers are at
most `c ε ^ (-d)`. Then, with `δ = dist t u`, the increments over `A` are of order
`δ ^ α √(log (c δ ^ (-d)))`, for all pairs at once. For Brownian motion `α = 1 / 2` and `d = 1`.

The proof applies the modulus of continuity in terms of the entropy integral to the space with the
distance `dist ^ α`, Mathlib's `Metric.Snowflaking`.

## Main results

* `ProbabilityTheory.measure_exists_rpow_mul_sqrt_log_lt_sub_le`: the bound with a sub-Gaussian
  tail.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Theorem 5.32 and
  Example 5.37.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace Metric.Snowflaking

variable {T : Type*} [PseudoMetricSpace T] {α : ℝ} {hα₀ : 0 < α} {hα₁ : α ≤ 1}

/-- Covering numbers at the radius `ε` for the distance `dist ^ α` are at most those at the radius
`ε ^ α⁻¹` for `dist`. -/
theorem externalCoveringNumber_image_toSnowflaking_le (A : Set T) (ε : ℝ≥0) :
    externalCoveringNumber ε ((toSnowflaking : T → Snowflaking T α hα₀ hα₁) '' A) ≤
      externalCoveringNumber (ε ^ α⁻¹) A := by
  refine le_iInf₂ fun C hC ↦ ?_
  refine le_trans (IsCover.externalCoveringNumber_le_encard
    (C := (toSnowflaking : T → Snowflaking T α hα₀ hα₁) '' C) ?_) (encard_image_le _ _)
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨c, hc, hac⟩ := hC ha
  refine ⟨_, mem_image_of_mem _ hc, ?_⟩
  change edist (toSnowflaking a) (toSnowflaking c) ≤ _
  change edist a c ≤ _ at hac
  rw [edist_toSnowflaking_toSnowflaking]
  refine (ENNReal.rpow_le_rpow hac hα₀.le).trans_eq ?_
  rw [← ENNReal.coe_rpow_of_nonneg _ hα₀.le, NNReal.rpow_inv_rpow hα₀.ne']

end Metric.Snowflaking

namespace ProbabilityTheory

variable {T Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : T → Ω → ℝ}
variable [PseudoMetricSpace T] {A s : Set T} {c : ℝ≥0} {d α : ℝ}

/-- The entropy integral for the distance `dist ^ α` up to the distance of two points of `A`. -/
private theorem setLIntegral_sqrt_log_image_toSnowflaking_le (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hd : 0 ≤ d) (hA : HasCoveringExponent A c d) (hsA : s ⊆ A) {t u : T} (ht : t ∈ s)
    (hu : u ∈ s) :
    ∫⁻ ε in Ioc (0 : ℝ) (nnDist t u ^ α : ℝ≥0), (ENNReal.log (externalCoveringNumber ε.toNNReal
        ((Snowflaking.toSnowflaking : T → Snowflaking T α hα₀ hα₁) '' s) :
          ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ) ≤
      ENNReal.ofReal (dist t u ^ α * (√(Real.log (c * dist t u ^ (-d))) + √(d / α))) := by
  have hpow : ((nnDist t u ^ α : ℝ≥0) : ℝ) ^ (-(d / α)) = dist t u ^ (-d) := by
    rw [NNReal.coe_rpow, coe_nnDist, ← Real.rpow_mul dist_nonneg]
    congr 1
    field_simp
  refine (setLIntegral_sqrt_log_externalCoveringNumber_le_of_le_rpow (C := c) (p := d / α)
    ⟨_, mem_image_of_mem _ ht⟩ (by positivity) fun ε hε hεδ ↦ ?_).trans ?_
  · have hle : ε ^ α⁻¹ ≤ nnDist t u := by
      rwa [NNReal.rpow_inv_le_iff hα₀]
    have hdiam : ((ε ^ α⁻¹ : ℝ≥0) : ℝ≥0∞) ≤ ediam A :=
      (ENNReal.coe_le_coe.2 hle).trans
        ((eDist_nnDist t u).ge.trans (edist_le_ediam_of_mem (hsA ht) (hsA hu)))
    have hcov : externalCoveringNumber ε
        ((Snowflaking.toSnowflaking : T → Snowflaking T α hα₀ hα₁) '' s) ≤
          coveringNumber (ε ^ α⁻¹) A :=
      (Snowflaking.externalCoveringNumber_image_toSnowflaking_le s ε).trans
        ((externalCoveringNumber_mono_set hsA).trans (externalCoveringNumber_le_coveringNumber _ _))
    refine (ENat.toENNReal_mono hcov).trans ((hA.coveringNumber_le _ hdiam).trans_eq ?_)
    have hε' : ε ^ α⁻¹ ≠ 0 := (NNReal.rpow_pos hε).ne'
    rw [← ENNReal.coe_inv hε', ← ENNReal.coe_rpow_of_nonneg _ hd, ← ENNReal.coe_mul,
      ← ENNReal.ofReal_coe_nnreal]
    congr 1
    push_cast
    rw [← Real.rpow_neg_one, ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
    congr 2
    field_simp
  · rw [hpow, NNReal.coe_rpow, coe_nnDist]
    gcongr
    exact Real.sqrt_add_le_add_sqrt _ _

/-- **The modulus of continuity on a set with a covering exponent.** Let the increments
`X a - X b` be sub-Gaussian with variance proxy `dist a b ^ (2 α)`, `0 < α ≤ 1`, and let the
covering numbers of `A` be at most `c ε ^ (-d)`. Then for `x ≥ 1`, with probability at least
`1 - exp (-x²)`, all `t, u` in a countable subset `s` of `A` satisfy
`X t - X u ≤ δ ^ α (360 (√(log (c δ ^ (-d))) + √(d / α)) + 6 x)` with `δ = dist t u`. -/
theorem measure_exists_rpow_mul_sqrt_log_lt_sub_le (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hd : 0 ≤ d)
    (hA : HasCoveringExponent A c d) (hs : s.Countable) (hsA : s ⊆ A) {x : ℝ≥0} (hx : 1 ≤ x)
    (h : ∀ a b, HasSubgaussianMGF (fun ω ↦ X a ω - X b ω) (nnDist a b ^ (2 * α)) μ) :
    μ {ω | ∃ t ∈ s, ∃ u ∈ s, dist t u ^ α *
      (360 * (√(Real.log (c * dist t u ^ (-d))) + √(d / α)) + 6 * x) < X t ω - X u ω} ≤
        ENNReal.ofReal (Real.exp (-(x : ℝ) ^ 2)) := by
  let f : T → Snowflaking T α hα₀ hα₁ := Snowflaking.toSnowflaking
  have hdist (a b : T) : nnDist (f a) (f b) = nnDist a b ^ α := by
    ext
    rw [NNReal.coe_rpow, coe_nnDist, coe_nnDist]
    exact Snowflaking.dist_toSnowflaking_toSnowflaking a b
  refine (measure_mono fun ω hω ↦ ?_).trans (measure_exists_setLIntegral_coveringNumber_lt_sub_le
    (X := fun a ↦ X (Snowflaking.ofSnowflaking a)) (hs.image f) hx fun a b ↦ ?_)
  · obtain ⟨t, ht, u, hu, hlt⟩ := hω
    refine ⟨f t, mem_image_of_mem f ht, f u, mem_image_of_mem f hu, ?_⟩
    have hδ : 0 ≤ dist t u ^ α := by positivity
    rw [hdist]
    refine (add_le_add_left (mul_le_mul_right (setLIntegral_sqrt_log_image_toSnowflaking_le
      hα₀ hα₁ hd hA hsA ht hu) 360) _).trans_lt ?_
    have hx' : (6 * x * (nnDist t u ^ α : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (6 * x * dist t u ^ α) := by
      have h : 6 * x * dist t u ^ α = ((6 * x * nnDist t u ^ α : ℝ≥0) : ℝ) := by push_cast; rfl
      rw [h, ENNReal.ofReal_coe_nnreal]
      push_cast
      rfl
    rw [hx', ← ENNReal.ofReal_ofNat 360, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 (lt_of_eq_of_lt ?_ hlt)
    ring
  · have := h (Snowflaking.ofSnowflaking a) (Snowflaking.ofSnowflaking b)
    convert this using 1
    rw [mul_comm, NNReal.rpow_mul, ← hdist]
    exact (NNReal.rpow_natCast _ 2).symm

end ProbabilityTheory
