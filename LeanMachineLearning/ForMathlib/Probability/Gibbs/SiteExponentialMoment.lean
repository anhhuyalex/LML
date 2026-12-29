/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.SiteDensity
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.LogLipschitzDensity
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEquivariance
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# One-site exponential moments of a Gibbs measure with Gaussian reference measure

If an energy `U ≤ C` changes by at most `L |y - x|` when the coordinate `j` changes from `x` to
`y`, the Gibbs measure `(⊗ 𝒩(0, w)).tilted U` has a log-Lipschitz density for the law of `σ j`
(`exists_pi_tilted_siteDensity`) and hence `⟨exp (a |σ j|)⟩ ≤ K exp (K L)` with `K` depending
only on `w` and `a` (`exists_integral_exp_mul_abs_pi_tilted_le`, from `LogLipschitzDensity.lean`).
`exists_integral_exp_mul_abs_pi_pi_tilted_le` is the same for arrays `σ i l` (sites and replicas).
This is the model-free core of Talagrand's Lemma 6.7.3 (and of its use for the tilted measure in
the proof of Lemma 6.7.7).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Real
open scoped NNReal ENNReal

namespace MeasureTheory


/-- **One-site exponential moment of a Gibbs measure with a Gaussian reference measure.** There is
a constant `K ≥ 0` depending only on the variance `w` and the exponent `a` such that for every
measurable energy `U ≤ C` that changes by at most `L |y - x|` when the coordinate `j` changes from
`x` to `y`, `⟨exp (a |σ j|)⟩ ≤ K exp (K L)`. -/
theorem exists_integral_exp_mul_abs_pi_tilted_le {w : ℝ≥0} (hw : w ≠ 0) {a : ℝ} (ha : 0 ≤ a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (J : Type*) [Fintype J] [DecidableEq J] (j : J)
      {U : (J → ℝ) → ℝ}, Measurable U → ∀ {C L : ℝ}, (∀ σ, U σ ≤ C) → 0 ≤ L →
      (∀ σ x y, U (update σ j y) ≤ U (update σ j x) + L * |y - x|) →
      Integrable (fun σ => exp (a * |σ j|)) ((Measure.pi fun _ : J => gaussianReal 0 w).tilted U) ∧
      ∫ σ, exp (a * |σ j|) ∂(Measure.pi fun _ : J => gaussianReal 0 w).tilted U ≤
        K * exp (K * L) := by
  obtain ⟨K, hK0, hK⟩ := exists_integral_exp_mul_abs_mul_le hw ha
  refine ⟨K, hK0, fun J _ _ j U hU C L hUC hL0 hL => ?_⟩
  obtain ⟨Y, hYm, hY0, hlaw, hlip⟩ := exists_pi_tilted_siteDensity (X := fun _ : J => ℝ)
    (fun _ => gaussianReal 0 w) j hU hUC (L := L) (ρ := fun x y => |y - x|) hL
  have hprob : IsProbabilityMeasure ((Measure.pi fun _ : J => gaussianReal 0 w).tilted U) :=
    isProbabilityMeasure_tilted_of_ae_le hU.aemeasurable (ae_of_all _ hUC)
  have hev : Measurable fun σ : J → ℝ => σ j := measurable_pi_apply j
  have hY1 : ∫ x, Y x ∂gaussianReal 0 w = 1 := by
    have hu : (gaussianReal 0 w).withDensity (fun x => ENNReal.ofReal (Y x)) Set.univ = 1 := by
      rw [← hlaw, Measure.map_apply hev MeasurableSet.univ]
      simp
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hY0) hYm.aestronglyMeasurable, hu]
    simp
  obtain ⟨hint, hle⟩ := hK hL0 hY1 (fun x y => by simpa [Real.dist_eq] using hlip x y)
  have hmeas : Measurable fun x : ℝ => exp (a * |x|) := by fun_prop
  have e : ∫ σ, exp (a * |σ j|) ∂(Measure.pi fun _ : J => gaussianReal 0 w).tilted U =
      ∫ x, exp (a * |x|) ∂((Measure.pi fun _ : J => gaussianReal 0 w).tilted U).map
        (fun σ => σ j) :=
    (integral_map hev.aemeasurable hmeas.aestronglyMeasurable).symm
  have hYe : Measurable fun x => ENNReal.ofReal (Y x) := ENNReal.measurable_ofReal.comp hYm
  refine ⟨?_, ?_⟩
  · have h1 : Integrable (fun x => exp (a * |x|))
        (((Measure.pi fun _ : J => gaussianReal 0 w).tilted U).map fun σ => σ j) := by
      rw [hlaw, integrable_withDensity_iff_integrable_smul' hYe
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simpa [ENNReal.toReal_ofReal (hY0 _), mul_comm] using hint
    exact (integrable_map_measure hmeas.aestronglyMeasurable hev.aemeasurable).1 h1
  · rw [e, hlaw, integral_withDensity_eq_integral_toReal_smul hYe
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simpa [ENNReal.toReal_ofReal (hY0 _), mul_comm] using hle

/-- **One-entry exponential moment of a Gibbs measure on Gaussian arrays.** The form of
`exists_integral_exp_mul_abs_pi_tilted_le` for configurations `σ : ι → κ → ℝ` (for instance the
sites and the replicas of a spin system): if the energy `U ≤ C` changes by at most `L |y - x|` when
the entry `σ i l` changes from `x` to `y`, then `⟨exp (a |σ i l|)⟩ ≤ K exp (K L)`. -/
theorem exists_integral_exp_mul_abs_pi_pi_tilted_le {w : ℝ≥0} (hw : w ≠ 0) {a : ℝ} (ha : 0 ≤ a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      (i : ι) (l : κ) {U : (ι → κ → ℝ) → ℝ}, Measurable U → ∀ {C L : ℝ}, (∀ σ, U σ ≤ C) → 0 ≤ L →
      (∀ σ x y, U (update σ i (update (σ i) l y)) ≤
        U (update σ i (update (σ i) l x)) + L * |y - x|) →
      Integrable (fun σ => exp (a * |σ i l|)) ((Measure.pi fun _ : ι => Measure.pi fun _ : κ =>
        gaussianReal 0 w).tilted U) ∧
      ∫ σ, exp (a * |σ i l|) ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ =>
        gaussianReal 0 w).tilted U ≤ K * exp (K * L) := by
  obtain ⟨K, hK0, hK⟩ := exists_integral_exp_mul_abs_pi_tilted_le hw ha
  refine ⟨K, hK0, fun ι κ _ _ _ _ i l U hU C L hUC hL0 hL => ?_⟩
  set e := MeasurableEquiv.curry ι κ ℝ
  have hmap := map_tilted_measurableEquiv e.symm
    (measurePreserving_curry_symm fun (_ : ι) (_ : κ) => gaussianReal 0 w) (e := U)
  have h := hK (ι × κ) (i, l) (hU.comp e.measurable) (fun τ => hUC (e τ)) hL0 fun τ x y => by
    simpa only [comp_apply, e, MeasurableEquiv.coe_curry, curry_update] using hL (curry τ) x y
  rw [show U ∘ e = U ∘ e.symm.symm from rfl, ← hmap, integrable_map_equiv,
    integral_map_equiv] at h
  exact h

end MeasureTheory
