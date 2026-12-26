/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SuperSudakov
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.EntropyIntegralLowerBound
import TauCeti.Data.Finset.Lattice.Fold
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess
import TauCeti.Probability.Distributions.Gaussian.SudakovFernique
import TauCeti.Probability.RandomField.GaussianField.Basic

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

* `ProbabilityTheory.IsGaussianProcess.integral_sup'_le_of_canonicalDist_le`: the Sudakov–Fernique
  inequality for Gaussian processes on a finite set of indices.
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

variable {Ω Ω' T : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
  {Q : Measure Ω'} {X : T → Ω → ℝ} {Y : T → Ω' → ℝ}

/-- The expected maximum of a centred Gaussian process over a finite set, as an integral for the
centred Gaussian law with the same covariance matrix. -/
private lemma integral_sup'_eq_multivariateGaussian [DecidableEq T] (hX : IsGaussianProcess X P)
    (h0 : ∀ t, P[X t] = 0) {F : Finset T} (hF : F.Nonempty) [Nonempty F] :
    ∫ ω, F.sup' hF (fun t => X t ω) ∂P =
      ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i => x i)
        ∂multivariateGaussian 0 (Matrix.of fun i j : F => cov[X i, X j; P]) := by
  have hmean : (WithLp.toLp 2 fun i : F => P[X i]) = 0 := by
    ext i
    simp [h0]
  have hmap := hX.map_toLp_eq_multivariateGaussian fun i : F => (i : T)
  rw [hmean] at hmap
  have hV : AEMeasurable (fun ω => WithLp.toLp 2 fun i : F => X i ω) P :=
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun i => hX.aemeasurable i)
  rw [← hmap, integral_map hV (Continuous.aestronglyMeasurable (by fun_prop))]
  exact integral_congr_ae (.of_forall fun ω => (Finset.sup'_coe_sort hF fun t => X t ω).symm)

/-- **The Sudakov–Fernique inequality** for Gaussian processes: if the canonical distances of a
centred Gaussian process are at most those of another one on a finite set, then so is the expected
maximum over this set. The processes may live on different probability spaces. -/
theorem integral_sup'_le_of_canonicalDist_le (hX : IsGaussianProcess X P)
    (hY : IsGaussianProcess Y Q) (hX0 : ∀ t, P[X t] = 0) (hY0 : ∀ t, Q[Y t] = 0) {F : Finset T}
    (hF : F.Nonempty) (h : ∀ s ∈ F, ∀ t ∈ F, canonicalDist X P s t ≤ canonicalDist Y Q s t) :
    ∫ ω, F.sup' hF (fun t => X t ω) ∂P ≤ ∫ ω, F.sup' hF (fun t => Y t ω) ∂Q := by
  classical
  have := hX.isProbabilityMeasure
  have := hY.isProbabilityMeasure
  have : Nonempty F := hF.to_subtype
  have hX2 := hX.isSecondOrderField
  have hY2 := hY.isSecondOrderField
  rw [hX.integral_sup'_eq_multivariateGaussian hX0 hF,
    hY.integral_sup'_eq_multivariateGaussian hY0 hF]
  refine (posSemidef_covariance fun i : F => hY2.memLp i).sudakov_fernique fun i j => ?_
  have h1 := hX2.canonicalDist_sq_of_integral_eq (s := (i : T)) (t := j) (by rw [hX0, hX0])
  have h2 := hY2.canonicalDist_sq_of_integral_eq (s := (i : T)) (t := j) (by rw [hY0, hY0])
  have h3 := pow_le_pow_left₀ (TauCeti.canonicalDist_nonneg ..)
    (h i (Finset.coe_mem i) j (Finset.coe_mem j)) 2
  rw [h1, h2] at h3
  simpa using h3

/-- **The Sudakov–Fernique inequality** for the expected supremum over any set of indices. -/
theorem expectedSup_le_of_canonicalDist_le (hX : IsGaussianProcess X P)
    (hY : IsGaussianProcess Y Q) (hX0 : ∀ t, P[X t] = 0) (hY0 : ∀ t, Q[Y t] = 0) {A : Set T}
    (h : ∀ s ∈ A, ∀ t ∈ A, canonicalDist X P s t ≤ canonicalDist Y Q s t) :
    expectedSup X P A ≤ expectedSup Y Q A :=
  iSup₂_mono fun _ hF => iSup_mono fun hFA => ENNReal.ofReal_le_ofReal <|
    hX.integral_sup'_le_of_canonicalDist_le hY hX0 hY0 hF fun s hs t ht =>
      h s (hFA hs) t (hFA ht)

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
      700000 * expectedSup X P univ := by
  refine (Metric.lintegral_sqrt_log_externalCoveringNumber_le (α := 1 / 500) expectedSup_mono
    (by norm_num : (0 : ℝ) < 1 / 300) (by norm_num) (by norm_num [div_le_div_iff₀])
    (fun ε hε => hX.hasSeparatedGrowthAt_expectedSup h0 hd hε (by simp) (by simp))
    (hX.expectedSup_closedBall_eq h0 hd hT)).trans ?_
  gcongr
  refine ENNReal.ofReal_le_of_le_toReal ?_
  norm_num

end ProbabilityTheory.IsGaussianProcess

end
