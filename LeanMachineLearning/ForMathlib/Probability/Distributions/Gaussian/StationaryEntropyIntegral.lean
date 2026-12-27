/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SuperSudakov
public import Mathlib.Topology.MetricSpace.CoveringNumbers
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ProcessComparison
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.EntropyIntegralLowerBound

/-!
# Fernique's theorem on stationary Gaussian processes

For a stationary centred Gaussian process the expected supremum is, up to universal constants, the
entropy integral `∫ √(log N(T, ε)) dε` of the canonical distance. The upper bound is Dudley's
inequality `ProbabilityTheory.expectedSup_le_lintegral_sqrt_log_externalCoveringNumber`, which holds
for every centred sub-Gaussian process. This file proves the lower bound.

Stationarity is used in one place: the expected supremum over a ball does not depend on the centre
of the ball. By the Sudakov–Fernique inequality the expected maximum over a finite set depends only
on the canonical distances, so it is enough that any point of `T` can be mapped to any other point
by a map which preserves distances.

## Main results

* `ProbabilityTheory.IsGaussianProcess.expectedSup_closedBall_eq`: the expected supremum over a ball
  does not depend on the centre.
* `ProbabilityTheory.IsGaussianProcess.lintegral_sqrt_log_externalCoveringNumber_le_expectedSup`:
  Fernique's theorem, lower bound.

## References

* R. van Handel, *Probability in High Dimension*, lecture notes, Princeton University, 2016,
  Theorem 6.16.
* X. Fernique, *Régularité des trajectoires des fonctions aléatoires gaussiennes*, Lecture Notes
  in Mathematics 480, Springer, 1975, 1–96.
-/

open MeasureTheory Set
open TauCeti (canonicalDist)
open scoped ENNReal NNReal

public section

namespace ProbabilityTheory.IsGaussianProcess

variable {Ω T : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : T → Ω → ℝ}
variable [PseudoMetricSpace T]

/-- **Stationarity.** If any point can be mapped to any other point by a map which preserves the
canonical distance of a centred Gaussian process, then the expected supremum over a ball does not
depend on the centre of the ball. -/
theorem expectedSup_closedBall_eq (hX : IsGaussianProcess X P) (h0 : ∀ t, P[X t] = 0)
    (hd : ∀ s t, dist s t = canonicalDist X P s t)
    (hT : ∀ s t : T, ∃ g : T → T, Isometry g ∧ g s = t) (s t : T) (r : ℝ) :
    expectedSup X P (Metric.closedBall s r) = expectedSup X P (Metric.closedBall t r) := by
  suffices h : ∀ s t : T, expectedSup X P (Metric.closedBall s r) ≤
      expectedSup X P (Metric.closedBall t r) from (h s t).antisymm (h t s)
  intro s t
  obtain ⟨g, hg, rfl⟩ := hT s t
  have hXg : IsGaussianProcess (fun t => X (g t)) P := hX.comp_right g
  refine (hX.expectedSup_le_of_canonicalDist_le hXg h0 (fun t => h0 _) fun a _ b _ => ?_).trans ?_
  · refine ((hd a b).symm.trans ((hg.dist_eq a b).symm.trans (hd _ _))).le.trans_eq ?_
    simp only [TauCeti.canonicalDist_def]
  · rw [← expectedSup_image g]
    exact expectedSup_mono (image_subset_iff.2 fun x hx => (hg.dist_eq x s).trans_le hx)

/-- **Fernique's theorem, lower bound** (van Handel, Theorem 6.16): the entropy integral of the
canonical distance of a stationary centred Gaussian process is at most a universal constant times
its expected supremum. The matching upper bound is Dudley's inequality. -/
theorem lintegral_sqrt_log_externalCoveringNumber_le_expectedSup (hX : IsGaussianProcess X P)
    (h0 : ∀ t, P[X t] = 0) (hd : ∀ s t, dist s t = canonicalDist X P s t)
    (hT : ∀ s t : T, ∃ g : T → T, Isometry g ∧ g s = t) :
    ∫⁻ ε in Ioi (0 : ℝ), (ENNReal.log (Metric.externalCoveringNumber ε.toNNReal
        (univ : Set T) : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ) ≤
      256 * expectedSup X P univ := by
  refine (Metric.lintegral_sqrt_log_externalCoveringNumber_le (α := 1 / 4) expectedSup_mono
    (by norm_num : (0 : ℝ) < 1 / 16) (by norm_num) (by norm_num [div_le_div_iff₀])
    (fun ε hε => hX.hasSeparatedGrowthAt_expectedSup h0 hd hε (by simp) (by simp))
    (hX.expectedSup_closedBall_eq h0 hd hT)).trans ?_
  gcongr
  refine ENNReal.ofReal_le_of_le_toReal ?_
  norm_num

end ProbabilityTheory.IsGaussianProcess

end
