/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SuperSudakov
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.AdmissiblePartitions
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.MajorizingMeasure
import TauCeti.Probability.RandomField.GaussianField.Dudley
public import LeanMachineLearning.ForMathlib.Probability.Moments.ExpectedSup
public import LeanMachineLearning.ForMathlib.Topology.MetricSpace.PackingTree
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import TauCeti.Probability.RandomField.CanonicalDist
import LeanMachineLearning.ForMathlib.Probability.Moments.LabelledChaining

/-!
# The majorizing measure theorem

The expected supremum of a centred Gaussian process is, up to universal constants, the chaining
functional `γ_α(T)` of its canonical distance (Fernique, Talagrand). So the supremum is determined
by the metric structure of `T` alone, and the union bounds of generic chaining lose only a
constant factor.

The upper bound holds for all sub-Gaussian processes. The lower bound is the partitioning scheme
applied to the expected supremum over subsets; the super-Sudakov inequality is its growth condition.
Together they give Talagrand's comparison theorem: among the centred processes which are
sub-Gaussian for a given distance, a Gaussian process with this canonical distance has the largest
expected supremum, up to a universal constant.

The index set carries a pseudometric with a hypothesis that it is the canonical distance of the
process, so that the results apply to a given metric as well as to
`TauCeti.IsSecondOrderField.canonicalPseudoMetricSpace`.

## Main results

* `ProbabilityTheory.IsGaussianProcess.hasSubgaussianMGF_fun_sub_nnDist`: the increments are
  sub-Gaussian for the canonical distance.
* `ProbabilityTheory.IsGaussianProcess.chainingFunctional_le_expectedSup` and
  `ProbabilityTheory.IsGaussianProcess.expectedSup_le_chainingFunctional`: the two bounds in the
  majorizing measure theorem.
* `ProbabilityTheory.IsGaussianProcess.packingFunctional_le_expectedSup`: the dual form, with
  packing trees.
* `ProbabilityTheory.IsGaussianProcess.exists_admissible_partitions_le_expectedSup`: the lower bound
  for partitions into fewer than `2 ^ 2 ^ n` pieces instead of the chaining functional.
* `ProbabilityTheory.IsGaussianProcess.expectedSup_le_of_hasSubgaussianMGF`: the comparison of
  sub-Gaussian processes with Gaussian processes.
* `ProbabilityTheory.IsGaussianProcess.iInf_iSup_lintegral_sqrt_log_measure_le_expectedSup`: the
  lower bound with a measure on the index set instead of partitions.

## References

* R. van Handel, *Probability in High Dimension*, lecture notes, Princeton University, 2016,
  Theorems 6.21 and 6.30, Corollary 6.26 and Problem 6.10.
* M. Talagrand, *Regularity of Gaussian processes*, Acta Mathematica 159, 1987, 99–149.
-/

open MeasureTheory Set
open TauCeti (canonicalDist)
open scoped ENNReal NNReal

public section

namespace ProbabilityTheory.IsGaussianProcess

variable {Ω T : Type*} [PseudoMetricSpace T] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : T → Ω → ℝ}

/-- The increments of a centred Gaussian process are sub-Gaussian for the canonical distance. -/
theorem hasSubgaussianMGF_fun_sub_nnDist (hX : IsGaussianProcess X P) (h0 : ∀ t, P[X t] = 0)
    (hd : ∀ s t, dist s t = canonicalDist X P s t) (s t : T) :
    HasSubgaussianMGF (fun ω => X s ω - X t ω) (nnDist s t ^ 2) P := by
  have h := hX.hasSubgaussianMGF_fun_sub (s := s) (t := t) ((h0 s).trans (h0 t).symm)
  rwa [← hd, ← coe_nnDist, ← NNReal.coe_pow, Real.toNNReal_coe] at h

/-- **The majorizing measure theorem, lower bound** (van Handel, Theorem 6.21): the chaining
functional of the canonical distance of a centred Gaussian process is at most a constant times the
expected supremum of the process. -/
theorem chainingFunctional_le_expectedSup (hX : IsGaussianProcess X P) (h0 : ∀ t, P[X t] = 0)
    (hd : ∀ s t, dist s t = canonicalDist X P s t) {α : ℝ≥0} (hα0 : 0 < α) (hα : α ≤ 1 / 4) :
    Metric.chainingFunctional α T ≤ ENNReal.ofReal (32 + 64 / α) * expectedSup X P univ := by
  have hα' : (α : ℝ) ≤ 1 / 4 := by exact_mod_cast hα
  have hα2 : α ≤ 1 / 2 := hα.trans (by norm_num [div_le_div_iff₀])
  refine (Metric.chainingFunctional_le_of_hasSeparatedGrowthAt expectedSup_mono
    (by norm_num : (0 : ℝ) < 1 / 16) hα0 hα2 fun ε hε =>
      hX.hasSeparatedGrowthAt_expectedSup h0 hd hε α.coe_nonneg hα').trans_eq ?_
  congr 2
  ring

/-- **The dual majorizing measure theorem, lower bound** (van Handel, Theorem 6.36): the value of
every packing tree is at most a constant times the expected supremum of a centred Gaussian process.
The upper bound is `ProbabilityTheory.expectedSup_le_packingFunctional`. -/
theorem packingFunctional_le_expectedSup (hX : IsGaussianProcess X P) (h0 : ∀ t, P[X t] = 0)
    (hd : ∀ s t, dist s t = canonicalDist X P s t) {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1 / 4)
    (A : Set T) : Metric.packingFunctional α A ≤ 16 * expectedSup X P A := by
  have h := Metric.mul_packingFunctional_le (by norm_num : (0 : ℝ) ≤ 1 / 16)
    (fun ε hε => hX.hasSeparatedGrowthAt_expectedSup h0 hd hε hα0 hα) A
  have h16 : (16 : ℝ≥0∞) * ENNReal.ofReal (1 / 16) = 1 := by
    rw [← ENNReal.ofReal_ofNat 16, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  calc _ = 16 * (ENNReal.ofReal (1 / 16) * Metric.packingFunctional α A) := by
        rw [← mul_assoc, h16, one_mul]
    _ ≤ _ := mul_le_mul_right h _

/-- **The majorizing measure theorem, upper bound** (van Handel, Theorem 6.21), for every
`α < 1`. -/
theorem expectedSup_le_chainingFunctional (hX : IsGaussianProcess X P) (h0 : ∀ t, P[X t] = 0)
    (hd : ∀ s t, dist s t = canonicalDist X P s t) {α : ℝ≥0} (hα : α < 1) (A : Set T) :
    expectedSup X P A ≤ ENNReal.ofReal (5 / (1 - α)) * Metric.chainingFunctional α T :=
  ProbabilityTheory.expectedSup_le_chainingFunctional hα (hX.hasSubgaussianMGF_fun_sub_nnDist h0 hd)
    h0 A

/-- **Talagrand's comparison theorem** (van Handel, Corollary 6.26): the expected supremum of a
centred process whose increments are sub-Gaussian for the canonical distance of a centred Gaussian
process is at most a universal constant times the expected supremum of the Gaussian process. The
two processes may live on different spaces. -/
theorem expectedSup_le_of_hasSubgaussianMGF (hX : IsGaussianProcess X P) (h0 : ∀ t, P[X t] = 0)
    (hd : ∀ s t, dist s t = canonicalDist X P s t) {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {μ : Measure Ω'} {Y : T → Ω' → ℝ}
    (hY : ∀ s t, HasSubgaussianMGF (fun ω => Y s ω - Y t ω) (nnDist s t ^ 2) μ)
    (hY0 : ∀ t, μ[Y t] = 0) :
    expectedSup Y μ univ ≤ 1920 * expectedSup X P univ := by
  have h1 := ProbabilityTheory.expectedSup_le_chainingFunctional (α := 1 / 4)
    (by norm_num [div_lt_one]) hY hY0 univ
  refine h1.trans ((mul_le_mul_right (hX.chainingFunctional_le_expectedSup h0 hd
    (by norm_num) le_rfl) _).trans ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
  gcongr
  refine ENNReal.ofReal_le_of_le_toReal ?_
  norm_num

/-- **The majorizing measure theorem for admissible partitions** (van Handel, Theorems 6.21 and
6.30): for a centred Gaussian process there are finer and finer partitions `p n` of the index set
into fewer than `2 ^ 2 ^ n` pieces such that `∑ n, √(2 ^ n) diam (A n t)`, where `A n t` is the
piece of `t` at the level `n`, is at most a universal constant times the expected supremum. The
converse is the generic chaining bound
`ProbabilityTheory.lintegral_iSup_ofReal_sub_le_of_admissible`. -/
theorem exists_admissible_partitions_le_expectedSup (hX : IsGaussianProcess X P)
    (h0 : ∀ t, P[X t] = 0) (hd : ∀ s t, dist s t = canonicalDist X P s t) :
    ∃ p : ℕ → T → ℕ, (∀ n t, p n t + 1 < 2 ^ 2 ^ n) ∧
      (∀ n s t, p (n + 1) s = p (n + 1) t → p n s = p n t) ∧
      ∀ t, ∑' n, (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * Metric.ediam {s | p n s = p n t} ≤
        12400 * expectedSup X P univ := by
  obtain ⟨p, hp, hpr, hpt⟩ := Metric.exists_admissible_partitions (T := T) (α := 1 / 4)
    (by norm_num [div_lt_one])
  refine ⟨p, hp, hpr, fun t => (hpt t).trans ?_⟩
  refine (mul_le_mul_right (hX.chainingFunctional_le_expectedSup h0 hd
    (by norm_num) le_rfl) _).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
  gcongr
  refine ENNReal.ofReal_le_of_le_toReal ?_
  norm_num

/-- **The majorizing measure theorem in its original form** (van Handel, Problem 6.10): for a
centred Gaussian process, the infimum over the probability measures `μ` on the index set of
`sup_t ∫₀^∞ √(log (1 / μ (B(t, ε)))) dε` is at most a universal constant times the expected
supremum. The upper bound for the expected supremum is
`ProbabilityTheory.expectedSup_le_iSup_lintegral_sqrt_log_measure`. -/
theorem iInf_iSup_lintegral_sqrt_log_measure_le_expectedSup [MeasurableSpace T] [Nonempty T]
    (hX : IsGaussianProcess X P) (h0 : ∀ t, P[X t] = 0)
    (hd : ∀ s t, dist s t = canonicalDist X P s t) :
    ⨅ (μ : Measure T) (_ : IsProbabilityMeasure μ), ⨆ t, ∫⁻ ε in Ioi (0 : ℝ),
      (ENNReal.log (μ (Metric.closedBall t ε))⁻¹).toENNReal ^ (2⁻¹ : ℝ) ≤
        864 * expectedSup X P univ := by
  refine (Metric.iInf_iSup_lintegral_sqrt_log_measure_le_chainingFunctional (α := 1 / 4)
    (by positivity) (by norm_num [div_lt_one])).trans ((mul_le_mul_right
      (hX.chainingFunctional_le_expectedSup h0 hd (by positivity) le_rfl) 3).trans_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_ofNat 864]
  norm_num

end ProbabilityTheory.IsGaussianProcess

end
