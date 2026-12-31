/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.ExpectedSup
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import TauCeti.Probability.RandomField.CanonicalDist
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SuperSudakov
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.WidthConvexHull
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.EntropyIteration
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Distributions.Chi.Gaussian

/-!
# Covering numbers from the local modulus of a Gaussian process

Let `X` be a centred Gaussian process on `T` with its canonical distance, and let
`ω r = sup_x E sup_{A ∩ B(x, r)} X`. Sudakov's inequality for the whole set `A` of diameter one
gives `log N(A, ε) ≲ ω(1)² / ε²`. The iteration of Sudakov's inequality over the scales gives the
sum of `(ω(2^(k+1) ε) / (2^k ε))²` over the scales `2^k ε` below the size of `A`, or the
corresponding integral of `ω(2 x)² / x³`.

For the unit ball of a Euclidean space of dimension `d`, the first bound is of order `d / ε²`,
because `ω(1)` is the mean norm of a standard Gaussian vector. Since `ω r ≤ r √d`, all terms of the
sum are of order `d`, and the second bound has the correct order `d log (1 / ε)`.

## Main results

* `ProbabilityTheory.IsGaussianProcess.log_externalCoveringNumber_le_sum_expectedSup` and
  `ProbabilityTheory.IsGaussianProcess.log_externalCoveringNumber_le_lintegral_expectedSup`: the
  entropy bounds in terms of the local modulus.
* `ProbabilityTheory.expectedSup_inner_stdGaussian_closedBall_le` and
  `ProbabilityTheory.expectedSup_inner_stdGaussian_closedBall_zero_one`: the expected supremum over
  a ball.
* `ProbabilityTheory.log_externalCoveringNumber_le_of_subset_closedBall`: the entropy of a bounded
  subset of a Euclidean space, by iteration.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.17.
-/

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

public section

namespace ProbabilityTheory

section Process

variable {Ω T : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : T → Ω → ℝ}
  [PseudoMetricSpace T]

/-- **Iteration of Sudakov's inequality** (van Handel, Problem 7.17(b), the sum): for a centred
Gaussian process with its canonical distance, and a set `A` in a ball of radius `2 ^ n ε`,
`log N(A, ε) ≤ ∑ k < n, (16 ω(2 ^ (k + 1) ε) / (2 ^ k ε))²`, where `ω r` is the largest expected
supremum over the part of `A` in a ball of radius `r`. -/
theorem IsGaussianProcess.log_externalCoveringNumber_le_sum_expectedSup (hX : IsGaussianProcess X P)
    (h0 : ∀ t, P[X t] = 0) (hd : ∀ s t, dist s t = TauCeti.canonicalDist X P s t) {A : Set T}
    {x₀ : T} {ε : ℝ≥0} (hε : 0 < ε) {n : ℕ} (hA : A ⊆ Metric.closedBall x₀ (2 ^ n * ε)) :
    (ENNReal.log (Metric.externalCoveringNumber ε A : ℕ∞)).toENNReal ≤
      ∑ k ∈ Finset.range n,
        ((⨆ x : T, expectedSup X P (A ∩ Metric.closedBall x (2 ^ (k + 1) * ε))) /
          ENNReal.ofReal (1 / 16 * (2 ^ k * ε))) ^ 2 :=
  Metric.log_externalCoveringNumber_le_sum_localModulus (α := 0)
    (fun _ hδ ↦ hX.hasSeparatedGrowthAt_expectedSup h0 hd hδ le_rfl (by norm_num)) (by norm_num) hε
    hA

/-- **Iteration of Sudakov's inequality** (van Handel, Problem 7.17(b), the integral): for a centred
Gaussian process with its canonical distance, and a set `A` in a ball of radius `R`,
`log N(A, ε) ≤ 2048 ∫ ω(2 x)² / x³ dx` over `(ε, 2 R]`, where `ω r` is the largest expected
supremum over the part of `A` in a ball of radius `r`. -/
theorem IsGaussianProcess.log_externalCoveringNumber_le_lintegral_expectedSup
    (hX : IsGaussianProcess X P) (h0 : ∀ t, P[X t] = 0)
    (hd : ∀ s t, dist s t = TauCeti.canonicalDist X P s t) {A : Set T} {x₀ : T} {R : ℝ}
    (hA : A ⊆ Metric.closedBall x₀ R) {ε : ℝ≥0} (hε : 0 < ε) :
    (ENNReal.log (Metric.externalCoveringNumber ε A : ℕ∞)).toENNReal ≤
      2048 * ∫⁻ x in Ioc (ε : ℝ) (2 * R),
        (⨆ y : T, expectedSup X P (A ∩ Metric.closedBall y (2 * x))) ^ 2 /
          ENNReal.ofReal (x ^ 3) := by
  refine (Metric.log_externalCoveringNumber_le_lintegral_localModulus (α := 0) expectedSup_mono
    (fun _ hδ ↦ hX.hasSeparatedGrowthAt_expectedSup h0 hd hδ le_rfl (by norm_num)) (c := 1 / 16)
    (by norm_num) hA hε).trans_eq ?_
  norm_num

end Process

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The expected supremum of `⟪u, g⟫` over a ball of radius `r` about any point is at most `r` times
the mean norm of the standard Gaussian vector `g`. -/
theorem expectedSup_inner_stdGaussian_closedBall_le (x : E) (r : ℝ) :
    expectedSup (fun u g : E ↦ ⟪u, g⟫) (stdGaussian E) (Metric.closedBall x r) ≤
      ENNReal.ofReal (r * ∫ g, ‖g‖ ∂stdGaussian E) := by
  have hint (u : E) : Integrable (fun g : E ↦ ⟪u, g⟫) (stdGaussian E) :=
    (innerSL ℝ u).integrable_comp IsGaussian.integrable_id
  have hn : Integrable (fun g : E ↦ r * ‖g‖) (stdGaussian E) :=
    IsGaussian.integrable_id.norm.const_mul r
  rw [expectedSup_def]
  refine iSup₂_le fun F hF ↦ iSup_le fun hFA ↦ ENNReal.ofReal_le_ofReal ?_
  calc ∫ g, F.sup' hF (fun u ↦ ⟪u, g⟫) ∂stdGaussian E
    _ ≤ ∫ g, (⟪x, g⟫ + r * ‖g‖) ∂stdGaussian E := by
        refine integral_mono (integrable_finset_sup' hF fun u _ ↦ hint u) ((hint x).add hn)
          fun g ↦ Finset.sup'_le _ _ fun u hu ↦ ?_
        have h1 : ⟪u - x, g⟫ ≤ r * ‖g‖ := (real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (mem_closedBall_iff_norm.1 (hFA hu)) (norm_nonneg _))
        rw [inner_sub_left] at h1
        linarith only [h1]
    _ = _ := by
        rw [integral_add (hint x) hn, integral_const_mul]
        have h2 : ∫ g : E, ⟪x, g⟫ ∂stdGaussian E = 0 :=
          integral_strongDual_stdGaussian (innerSL ℝ x)
        rw [h2, zero_add]

/-- The expected supremum over the unit ball is the mean norm of a standard Gaussian vector. It is
between `√(2 d / π)` and `√d` in dimension `d`, so Sudakov's inequality for the unit ball gives no
better bound of the entropy than a multiple of `d / ε²` (van Handel, Problem 7.17(a)). -/
theorem expectedSup_inner_stdGaussian_closedBall_zero_one :
    expectedSup (fun u g : E ↦ ⟪u, g⟫) (stdGaussian E) (Metric.closedBall 0 1) =
      ENNReal.ofReal (∫ g, ‖g‖ ∂stdGaussian E) := by
  refine le_antisymm ?_ ?_
  · simpa using expectedSup_inner_stdGaussian_closedBall_le (0 : E) 1
  · rw [← gaussianWidth_sphere, ← expectedSup_inner_stdGaussian Metric.isBounded_sphere]
    exact expectedSup_mono Metric.sphere_subset_closedBall

/-- **The iteration for a bounded subset of a Euclidean space** (van Handel, Problem 7.17(c)): a set
in a ball of radius `2 ^ n ε` in dimension `d` satisfies `log N(A, ε) ≤ 1024 d n`. For the unit
ball and `ε = 2 ^ (-n)` this is a bound by a multiple of `d log (1 / ε)`, which is the correct
order. -/
theorem log_externalCoveringNumber_le_of_subset_closedBall {A : Set E} {x₀ : E} {ε : ℝ≥0}
    (hε : 0 < ε) {n : ℕ} (hA : A ⊆ Metric.closedBall x₀ (2 ^ n * ε)) :
    (ENNReal.log (Metric.externalCoveringNumber ε A : ℕ∞)).toENNReal ≤
      ENNReal.ofReal (1024 * Module.finrank ℝ E * n) := by
  have hε' : (0 : ℝ) < ε := hε
  have hX := isGaussianProcess_inner_stdGaussian (id : E → E)
  refine (hX.log_externalCoveringNumber_le_sum_expectedSup
    (fun u ↦ integral_strongDual_stdGaussian (innerSL ℝ u))
    (fun s t ↦ (canonicalDist_inner_stdGaussian s t).symm) hε hA).trans ?_
  have hterm (k : ℕ) : ((⨆ x : E, expectedSup (fun u g : E ↦ ⟪u, g⟫) (stdGaussian E)
      (A ∩ Metric.closedBall x (2 ^ (k + 1) * ε))) / ENNReal.ofReal (1 / 16 * (2 ^ k * ε))) ^ 2 ≤
      ENNReal.ofReal (1024 * Module.finrank ℝ E) := by
    have h1 : (⨆ x : E, expectedSup (fun u g : E ↦ ⟪u, g⟫) (stdGaussian E)
        (A ∩ Metric.closedBall x (2 ^ (k + 1) * ε))) ≤
        ENNReal.ofReal (2 ^ (k + 1) * ε * √(Module.finrank ℝ E)) := by
      refine iSup_le fun x ↦ (expectedSup_mono inter_subset_right).trans
        ((expectedSup_inner_stdGaussian_closedBall_le x _).trans
          (ENNReal.ofReal_le_ofReal ?_))
      gcongr
      exact TauCeti.Probability.integral_norm_stdGaussian_le E
    refine (pow_le_pow_left (ENNReal.div_le_div_right h1 _) 2).trans_eq ?_
    rw [← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_pow (by positivity)]
    have h2 : 2 ^ (k + 1) * (ε : ℝ) * √(Module.finrank ℝ E) / (1 / 16 * (2 ^ k * ε)) =
        32 * √(Module.finrank ℝ E) := by
      rw [pow_succ]
      field_simp
      ring
    rw [h2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    norm_num
  refine (Finset.sum_le_card_nsmul _ _ _ fun k _ ↦ hterm k).trans_eq ?_
  rw [Finset.card_range, nsmul_eq_mul, mul_comm]
  rw [ENNReal.ofReal_mul (p := 1024 * (Module.finrank ℝ E : ℝ)) (by positivity),
    ENNReal.ofReal_natCast]

end Euclidean

end ProbabilityTheory

end
