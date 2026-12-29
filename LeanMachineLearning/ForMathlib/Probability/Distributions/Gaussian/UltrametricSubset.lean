/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SuperSudakov
public import LeanMachineLearning.ForMathlib.Topology.MetricSpace.UltrametricSubset
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.MajorizingMeasure
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.RandomField.GaussianField.Basic
public import LeanMachineLearning.ForMathlib.Probability.Moments.ExpectedSup
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import TauCeti.Probability.RandomField.CanonicalDist

/-!
# The supremum of a Gaussian process is attained on a tree

The expected supremum of a centred Gaussian process is, up to a universal constant, the supremum of
the expected suprema over the finite sets `U` of indices on which the canonical distance is
comparable with an ultrametric. An ultrametric space is the set of the leaves of a tree, so the
size of a Gaussian process always comes from a subset of the indices with the structure of a tree.

If the expected supremum is finite, then one finite set `U` is enough. If it is infinite, then no
finite set `U` is enough, because the expected supremum over a finite set is finite; so in general
we state the bound for every number below the expected supremum.

## Main results

* `ProbabilityTheory.IsGaussianProcess.expectedSup_le_iSup_hasUltrametricDistortion`: the bound with
  the supremum over all sets `U`.
* `ProbabilityTheory.IsGaussianProcess.exists_hasUltrametricDistortion_lt`,
  `ProbabilityTheory.IsGaussianProcess.exists_hasUltrametricDistortion_le`: the bounds with one
  set `U`.
* `ProbabilityTheory.iIndepFun.mul_expectedSup_finset_lt_expectedSup`: no finite set is enough for
  infinitely many independent standard Gaussian variables.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 6.13(c).
-/

open MeasureTheory Set
open TauCeti (canonicalDist)
open scoped ENNReal NNReal

public section

namespace ProbabilityTheory.IsGaussianProcess

variable {Ω T : Type*} [PseudoMetricSpace T] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : T → Ω → ℝ}

/-- The chaining functional of the canonical distance of a centred Gaussian process is at most a
constant times the supremum of the expected suprema over the finite sets of indices which embed with
distortion `1 / α` in an ultrametric space. -/
theorem chainingFunctional_le_iSup_hasUltrametricDistortion (hX : IsGaussianProcess X P)
    (h0 : ∀ t, P[X t] = 0) (hd : ∀ s t, dist s t = canonicalDist X P s t) {α : ℝ≥0} (hα0 : 0 < α)
    (hα : α ≤ 1 / 16) : Metric.chainingFunctional α T ≤ ENNReal.ofReal (64 + 128 / α) *
      ⨆ (U : Finset T) (_ : Metric.HasUltrametricDistortion (α : ℝ)⁻¹ (U : Set T)),
        expectedSup X P U := by
  have hα' : (α : ℝ) ≤ 1 / 16 := by exact_mod_cast hα
  have hα2 : α ≤ 1 / 4 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith
  refine (Metric.chainingFunctional_le_iSup_hasUltrametricDistortion expectedSup_mono
    (by norm_num : (0 : ℝ) < 1 / 16) hα0 hα2 fun ε hε =>
      hX.hasSeparatedGrowthAt_expectedSup h0 hd hε (by positivity) (by linarith)).trans_eq ?_
  congr 2
  ring

/-- **The supremum of a Gaussian process comes from subsets with the structure of a tree** (van
Handel, Problem 6.13(c)): the expected supremum of a centred Gaussian process is at most a universal
constant times the supremum of the expected suprema over the finite sets of indices which embed with
distortion `16` in an ultrametric space. -/
theorem expectedSup_le_iSup_hasUltrametricDistortion (hX : IsGaussianProcess X P)
    (h0 : ∀ t, P[X t] = 0) (hd : ∀ s t, dist s t = canonicalDist X P s t) :
    expectedSup X P univ ≤ 11264 * ⨆ (U : Finset T)
      (_ : Metric.HasUltrametricDistortion 16 (U : Set T)), expectedSup X P U := by
  have h := hX.chainingFunctional_le_iSup_hasUltrametricDistortion h0 hd (α := 1 / 16)
    (by positivity) le_rfl
  have h16 : (((1 / 16 : ℝ≥0) : ℝ))⁻¹ = 16 := by norm_num
  rw [h16] at h
  refine (hX.expectedSup_le_chainingFunctional h0 hd (α := 1 / 16)
    (by norm_num [div_lt_one]) univ).trans ((mul_le_mul_right h _).trans_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_ofNat 11264]
  norm_num

/-- For every number `b` below the expected supremum of a centred Gaussian process there is a finite
set `U` of indices which embeds with distortion `16` in an ultrametric space, such that `b` is less
than a universal constant times the expected supremum over `U`. -/
theorem exists_hasUltrametricDistortion_lt (hX : IsGaussianProcess X P)
    (h0 : ∀ t, P[X t] = 0) (hd : ∀ s t, dist s t = canonicalDist X P s t) {b : ℝ≥0∞}
    (hb : b < expectedSup X P univ) : ∃ U : Finset T, U.Nonempty ∧
      Metric.HasUltrametricDistortion 16 (U : Set T) ∧ b < 11264 * expectedSup X P U := by
  have h := hb.trans_le (hX.expectedSup_le_iSup_hasUltrametricDistortion h0 hd)
  simp only [ENNReal.mul_iSup, lt_iSup_iff] at h
  obtain ⟨U, hU, hbU⟩ := h
  refine ⟨U, Finset.ne_empty_iff_nonempty.1 ?_, hU, hbU⟩
  rintro rfl
  simp at hbU

/-- **A large subset with the structure of a tree** (van Handel, Problem 6.13(c)). If the expected
supremum of a centred Gaussian process is finite, then it is at most a universal constant times the
expected supremum over one finite set `U` of indices, which embeds with distortion `16` in an
ultrametric space. -/
theorem exists_hasUltrametricDistortion_le [Nonempty T] (hX : IsGaussianProcess X P)
    (h0 : ∀ t, P[X t] = 0) (hd : ∀ s t, dist s t = canonicalDist X P s t)
    (htop : expectedSup X P univ ≠ ∞) : ∃ U : Finset T, U.Nonempty ∧
      Metric.HasUltrametricDistortion 16 (U : Set T) ∧
        expectedSup X P univ ≤ 22528 * expectedSup X P U := by
  rcases eq_or_ne (expectedSup X P univ) 0 with h | h
  · obtain ⟨t⟩ := ‹Nonempty T›
    refine ⟨{t}, Finset.singleton_nonempty t, ?_, h.trans_le zero_le⟩
    rw [Finset.coe_singleton]
    exact subsingleton_singleton.hasUltrametricDistortion _
  · obtain ⟨U, hUne, hU, hbU⟩ :=
      hX.exists_hasUltrametricDistortion_lt h0 hd (ENNReal.half_lt_self h htop)
    refine ⟨U, hUne, hU, ?_⟩
    calc expectedSup X P univ = 2 * (expectedSup X P univ / 2) :=
          (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
      _ ≤ 2 * (11264 * expectedSup X P U) := mul_le_mul_right hbU.le 2
      _ = 22528 * expectedSup X P U := by
          rw [← mul_assoc]
          norm_num

/-- **A process for which no finite set is enough**: infinitely many independent standard Gaussian
variables. So the hypothesis of a finite expected supremum in
`ProbabilityTheory.IsGaussianProcess.exists_hasUltrametricDistortion_le` is necessary. -/
theorem _root_.ProbabilityTheory.iIndepFun.mul_expectedSup_finset_lt_expectedSup {T : Type*}
    [Infinite T] {X : T → Ω → ℝ} (hX : iIndepFun X P)
    (hlaw : ∀ t, HasLaw (X t) (gaussianReal 0 1) P) {K : ℝ≥0∞} (hK : K ≠ ∞) (U : Finset T) :
    K * expectedSup X P U < expectedSup X P univ := by
  have hgauss (t : T) : HasGaussianLaw (X t) P := (hlaw t).hasGaussianLaw
  have hmean (t : T) : P[X t] = 0 := by simp [(hlaw t).integral_eq]
  have hvar (t : T) : Var[X t; P] = 1 := by simp [(hlaw t).variance_eq]
  have := hX.isProbabilityMeasure
  have hG : IsGaussianProcess X P := iIndepFun.isGaussianProcess_of_hasGaussianLaw hgauss hX
  have hsep : (univ : Set T).Pairwise fun s t => 1 ≤ canonicalDist X P s t := fun s _ t _ hst => by
    refine le_of_sq_le_sq ?_ (TauCeti.canonicalDist_nonneg X P s t)
    have hcov (t : T) : cov[X t, X t; P] = 1 :=
      (covariance_self (hlaw t).aemeasurable).trans (hvar t)
    rw [hG.isSecondOrderField.canonicalDist_sq_of_integral_eq ((hmean s).trans (hmean t).symm),
      (hX.indepFun hst).covariance_eq_zero (hG.hasGaussianLaw_eval s).memLp_two
        (hG.hasGaussianLaw_eval t).memLp_two, hcov, hcov]
    norm_num
  rw [hG.expectedSup_eq_top_of_infinite hmean
    infinite_univ one_pos hsep]
  exact ENNReal.mul_lt_top hK.lt_top (expectedSup_ne_top_of_finite U.finite_toSet).lt_top

end ProbabilityTheory.IsGaussianProcess

end
