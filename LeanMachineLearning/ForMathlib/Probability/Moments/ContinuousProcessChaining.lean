/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Topology.MetricSpace.CoveringNumbers
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtENNRealLog
import LeanMachineLearning.ForMathlib.Probability.Moments.DudleyEntropyIntegral
import LeanMachineLearning.ForMathlib.Probability.Moments.EntropyChaining
import LeanMachineLearning.ForMathlib.Probability.Moments.ModulusOfContinuity
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.EntropyIntegralDivergence

/-!
# Chaining for processes with continuous paths

The chaining bounds for a sub-Gaussian process are proved for countable sets of indices. If the
paths of the process are continuous, then they hold for all indices at the same time, because a
strict inequality between continuous functions holds at a point of a dense set if it holds anywhere.
The index set is separable as soon as the entropy integral is finite, so this is not assumed.

The third bound compares the process with a function `w` of the index. If `w t` is at least the
entropy integral up to `dist t t₀`, then `X t - X t₀` is at most a constant times `w t`, for all `t`
at the same time. In applications to minimizers `w t` is a power of `dist t t₀`.

## Main results

* `ProbabilityTheory.measure_exists_lintegral_coveringNumber_lt_sub_le_of_continuous`: the tail of
  the supremum.
* `ProbabilityTheory.lintegral_iSup_ofReal_sub_le_lintegral_coveringNumber_of_continuous`: the
  expected supremum.
* `ProbabilityTheory.measure_exists_mul_lt_sub_le_of_continuous`: the increments from a point.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Corollary 5.25, Theorems
  5.29 and 5.32, for processes with continuous paths.
-/

public section

open MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {T Ω : Type*} [PseudoMetricSpace T] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {X : T → Ω → ℝ} {t₀ : T}

/-- The square root of the logarithm of the external covering number at the radius `ε`. -/
local notation "sqrtLogN(" s ", " ε ")" =>
  EReal.toENNReal (ENNReal.log (externalCoveringNumber (Real.toNNReal ε) s : ℝ≥0∞)) ^ (2⁻¹ : ℝ)

/-- A separable space has a countable dense subset which contains a given point. -/
private lemma exists_countable_dense_mem [SeparableSpace T] (t₀ : T) :
    ∃ s : Set T, s.Countable ∧ Dense s ∧ t₀ ∈ s :=
  have : Nonempty T := ⟨t₀⟩
  ⟨insert t₀ (denseSeq T '' univ), (countable_univ.image _).insert t₀,
    (image_univ ▸ denseRange_denseSeq T : Dense (denseSeq T '' univ)).mono (subset_insert _ _),
    mem_insert _ _⟩

private lemma lintegral_sqrtLogN_le_univ (s : Set T) (ν : Measure ℝ) :
    ∫⁻ ε, sqrtLogN(s, ε) ∂ν ≤ ∫⁻ ε, sqrtLogN((univ : Set T), ε) ∂ν :=
  lintegral_mono fun _ => ENNReal.monotone_sqrt_log
    (by exact_mod_cast externalCoveringNumber_mono_set (subset_univ s))

private lemma separableSpace_of_setLIntegral_ne_top {r : ℝ} (hr : 0 < r)
    (h : ∫⁻ ε in Ioo 0 r, sqrtLogN((univ : Set T), ε) ≠ ∞) : SeparableSpace T :=
  isSeparable_univ_iff.1 (totallyBounded_of_setLIntegral_sqrt_log_ne_top hr h).isSeparable

/-- A strict inequality between continuous functions holds at a point of a dense set, if it holds
somewhere. -/
private lemma exists_mem_dense_lt {s : Set T} (hs : Dense s) {f g : T → ℝ≥0∞} (hf : Continuous f)
    (hg : Continuous g) {t : T} (h : f t < g t) : ∃ u ∈ s, f u < g u :=
  hs.exists_mem_open (isOpen_lt hf hg) ⟨t, h⟩

/-- **The chaining tail inequality for continuous paths** (van Handel, Theorem 5.29): if the space
lies within the distance `D` of `t₀`, then for `x ≥ 1` the probability that some `X t - X t₀`
exceeds `60 ∫ √(log N(ε)) dε + 15 x D` is at most `exp (-x²)`. -/
theorem measure_exists_lintegral_coveringNumber_lt_sub_le_of_continuous
    (hcont : ∀ᵐ ω ∂μ, Continuous fun t => X t ω) {D x : ℝ≥0} (hD : ∀ t, nnDist t t₀ ≤ D)
    (hx : 1 ≤ x) (h : ∀ a b, HasSubgaussianMGF (fun ω => X a ω - X b ω) (nnDist a b ^ 2) μ) :
    μ {ω | ∃ t, 60 * (∫⁻ ε in Ioi (0 : ℝ), sqrtLogN((univ : Set T), ε)) + 15 * x * D <
      ENNReal.ofReal (X t ω - X t₀ ω)} ≤ ENNReal.ofReal (Real.exp (-(x : ℝ) ^ 2)) := by
  rcases eq_or_ne (∫⁻ ε in Ioi (0 : ℝ), sqrtLogN((univ : Set T), ε)) ∞ with hI | hI
  · simp [hI]
  have : SeparableSpace T := separableSpace_of_setLIntegral_ne_top one_pos
    (ne_top_of_le_ne_top hI (lintegral_mono_set Ioo_subset_Ioi_self))
  obtain ⟨s, hs, hsd, ht₀⟩ := exists_countable_dense_mem t₀
  refine (measure_mono_ae ?_).trans (measure_exists_lintegral_coveringNumber_lt_sub_le hs ht₀
    (fun t _ => hD t) hx h)
  filter_upwards [hcont] with ω hω ⟨t, ht⟩
  obtain ⟨u, hu, hlt⟩ := exists_mem_dense_lt hsd continuous_const
    (ENNReal.continuous_ofReal.comp (hω.sub continuous_const)) ht
  refine ⟨u, hu, lt_of_le_of_lt ?_ hlt⟩
  exact add_le_add_left (mul_le_mul_right (lintegral_sqrtLogN_le_univ s _) _) _

/-- **Dudley's inequality for continuous paths** (van Handel, Corollary 5.25): the expected supremum
of the increments from `t₀` is at most `9 ∫ √(log N(ε)) dε`. -/
theorem lintegral_iSup_ofReal_sub_le_lintegral_coveringNumber_of_continuous
    [IsZeroOrProbabilityMeasure μ] (hcont : ∀ᵐ ω ∂μ, Continuous fun t => X t ω)
    (h : ∀ a b, HasSubgaussianMGF (fun ω => X a ω - X b ω) (nnDist a b ^ 2) μ) (t₀ : T) :
    ∫⁻ ω, ⨆ t, ENNReal.ofReal (X t ω - X t₀ ω) ∂μ ≤
      9 * ∫⁻ ε in Ioi (0 : ℝ), sqrtLogN((univ : Set T), ε) := by
  rcases eq_or_ne (∫⁻ ε in Ioi (0 : ℝ), sqrtLogN((univ : Set T), ε)) ∞ with hI | hI
  · simp [hI]
  have : SeparableSpace T := separableSpace_of_setLIntegral_ne_top one_pos
    (ne_top_of_le_ne_top hI (lintegral_mono_set Ioo_subset_Ioi_self))
  obtain ⟨s, hs, hsd, ht₀⟩ := exists_countable_dense_mem t₀
  refine (lintegral_mono_ae ?_).trans
    ((lintegral_iSup_ofReal_sub_le_lintegral_coveringNumber hs ht₀ h).trans ?_)
  · filter_upwards [hcont] with ω hω
    refine iSup_le fun t => le_of_forall_lt fun c hc => ?_
    obtain ⟨u, hu, hlt⟩ := exists_mem_dense_lt hsd continuous_const
      (ENNReal.continuous_ofReal.comp (hω.sub continuous_const)) hc
    exact hlt.trans_le (le_iSup₂_of_le u hu le_rfl)
  · exact mul_le_mul_right (lintegral_sqrtLogN_le_univ s _) _

/-- **The increments from a point for continuous paths** (van Handel, Theorem 5.32). Let `w` be a
continuous function on the space such that `∫₀^δ √(log N(ε)) dε ≤ w t` for `δ = dist t t₀`. Then for
`x ≥ 1`, with probability at least `1 - exp (-x²)`, all `t` satisfy
`X t - X t₀ ≤ (360 + 60 x) w t`. -/
theorem measure_exists_mul_lt_sub_le_of_continuous (hcont : ∀ᵐ ω ∂μ, Continuous fun t => X t ω)
    {w : T → ℝ≥0} (hw : Continuous w)
    (hwI : ∀ t, ∫⁻ ε in Ioc (0 : ℝ) (nnDist t t₀), sqrtLogN((univ : Set T), ε) ≤ w t)
    {x : ℝ≥0} (hx : 1 ≤ x)
    (h : ∀ a b, HasSubgaussianMGF (fun ω => X a ω - X b ω) (nnDist a b ^ 2) μ) :
    μ {ω | ∃ t, (360 + 60 * x) * w t < X t ω - X t₀ ω} ≤
      ENNReal.ofReal (Real.exp (-(x : ℝ) ^ 2)) := by
  have hsep : SeparableSpace T := by
    by_cases h0 : ∀ t : T, dist t t₀ = 0
    · refine ⟨{t₀}, countable_singleton t₀, fun t => Metric.mem_closure_iff.2 fun ε hε => ?_⟩
      exact ⟨t₀, rfl, (h0 t).trans_lt hε⟩
    · push Not at h0
      obtain ⟨t, ht⟩ := h0
      exact separableSpace_of_setLIntegral_ne_top (r := nnDist t t₀) (dist_nonneg.lt_of_ne' ht)
        (ne_top_of_le_ne_top ENNReal.coe_ne_top
          ((lintegral_mono_set Ioo_subset_Ioc_self).trans (hwI t)))
  obtain ⟨s, hs, hsd, ht₀⟩ := exists_countable_dense_mem t₀
  refine (measure_mono_ae ?_).trans
    (measure_exists_mul_setLIntegral_coveringNumber_lt_sub_le hs hx h)
  filter_upwards [hcont] with ω hω ⟨t, ht⟩
  obtain ⟨u, hu, hlt⟩ := hsd.exists_mem_open (isOpen_lt (f := fun t => ((360 + 60 * x) * w t : ℝ))
    (by fun_prop) (hω.sub continuous_const)) ⟨t, ht⟩
  have hlt' : (((360 + 60 * x) * w u : ℝ≥0) : ℝ≥0∞) < ENNReal.ofReal (X u ω - X t₀ ω) := by
    rw [ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top, ENNReal.coe_toReal]
    push_cast
    exact hlt
  refine ⟨u, hu, t₀, ht₀, lt_of_le_of_lt ?_ hlt'⟩
  push_cast
  exact mul_le_mul_right ((lintegral_sqrtLogN_le_univ s _).trans (hwI u)) _

end ProbabilityTheory

end
