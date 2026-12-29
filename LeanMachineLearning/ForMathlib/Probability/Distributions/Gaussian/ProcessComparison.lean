/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.ExpectedSup
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import TauCeti.Probability.RandomField.CanonicalDist
import TauCeti.Data.Finset.Lattice.Fold
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gaussian.SudakovFernique
import TauCeti.Probability.RandomField.GaussianField.Basic

/-!
# The Sudakov–Fernique inequality for Gaussian processes

The expected supremum of a centred Gaussian process increases with its canonical distance. The two
processes which are compared may live on different probability spaces.

## Main results

* `ProbabilityTheory.IsGaussianProcess.integral_sup'_le_of_canonicalDist_le`: the inequality for a
  finite set of indices.
* `ProbabilityTheory.IsGaussianProcess.expectedSup_le_of_canonicalDist_le`: the inequality for the
  expected supremum over any set of indices.

## References

* R. van Handel, *Probability in High Dimension*, lecture notes, Princeton University, 2016,
  Theorem 6.8.
-/

open MeasureTheory Set
open TauCeti (canonicalDist)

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

end ProbabilityTheory.IsGaussianProcess

end
