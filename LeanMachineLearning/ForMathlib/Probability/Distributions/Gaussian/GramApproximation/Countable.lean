/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GramApproximation.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Hyperbolic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GramApproximation.LogAverageTruncation
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianExp

/-!
# Gram-matrix approximation for countably many atoms (Panchenko, Theorem 1.3)

The theorem of
`ForMathlib/Probability/Distributions/Gaussian/GramApproximation/ProbabilityMeasure.lean` for an
atomic measure `∑ i, w i δ_i` on a countable set, written with the series `∑' i, w i * ·`. The book
states Theorem 1.3 for such measures. It uses finitely many atoms for the Gibbs measures of finite
systems and countably many atoms for the Ruelle probability cascades.

## Main declarations

* `MeasureTheory.aemeasurable_uncurry_of_countable`: a family of random variables with a countable
  index set is jointly measurable.
* `MeasureTheory.exists_isProbabilityMeasure_integral_eq_tsum`: the atomic measure with given
  weights, and the integrals with respect to it and to its powers.
* `ProbabilityTheory.integral_log_integral_comp_eq_tsum`: the free energy for an atomic measure.
* `ProbabilityTheory.exists_continuousOn_gram_approx_countable`: Theorem 1.3 for atomic measures.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Function
open scoped NNReal Matrix

namespace MeasureTheory

/-- A family of almost everywhere measurable functions with a countable index set is almost
everywhere jointly measurable, for every product measure. -/
theorem aemeasurable_uncurry_of_countable {S Ω E : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace Ω] [MeasurableSpace E] {G : Measure S}
    {P : Measure Ω} {g : S → Ω → E} (hg : ∀ s, AEMeasurable (g s) P) :
    AEMeasurable (uncurry g) (G.prod P) := by
  refine ⟨uncurry fun s => (hg s).mk, measurable_from_prod_countable_right fun s =>
    (hg s).measurable_mk, ?_⟩
  have h := (Measure.quasiMeasurePreserving_snd (μ := G) (ν := P)).ae
    (ae_all_iff.2 fun s => (hg s).ae_eq_mk)
  filter_upwards [h] with p hp using hp p.1

/-- **The atomic probability measure with weights `w` on a countable set.** Integrals with respect
to it are the series `∑' i, w i * f i`, and integrals with respect to its `k`-th power are the
series with the product weights `∏ l, w (j l)`. -/
theorem exists_isProbabilityMeasure_integral_eq_tsum {ι : Type*} [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {w : ι → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hw : HasSum w 1) :
    ∃ G : Measure ι, IsProbabilityMeasure G ∧
      (∀ f : ι → ℝ, Integrable f G → ∫ i, f i ∂G = ∑' i, w i * f i) ∧
      ∀ (k : ℕ) (f : (Fin k → ι) → ℝ), Integrable f (Measure.pi fun _ => G) →
        ∫ j, f j ∂(Measure.pi fun _ => G) = ∑' j : Fin k → ι, (∏ l, w (j l)) * f j := by
  let q : PMF ι := ⟨fun i => ENNReal.ofReal (w i), by
    rw [← ENNReal.ofReal_one, ← hw.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hw0 hw.summable]
    exact CompleteLattice.summable.hasSum⟩
  have hq : ∀ i, q.toMeasure.real {i} = w i := fun i => by
    rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i)]
    exact ENNReal.toReal_ofReal (hw0 i)
  refine ⟨q.toMeasure, inferInstance, fun f hf => ?_, fun k f hf => ?_⟩
  · simp only [integral_countable hf, hq, smul_eq_mul]
  · rw [integral_countable hf]
    refine tsum_congr fun j => ?_
    simp only [Measure.real_def, Measure.pi_singleton, ENNReal.toReal_prod, smul_eq_mul]
    simp only [← Measure.real_def, hq]

end MeasureTheory

namespace ProbabilityTheory

/-- The free energy of a sub-Gaussian field under an atomic measure with weights `w` is the
expectation of the logarithm of a series. -/
theorem integral_log_integral_comp_eq_tsum {S Ω : Type*} {mS : MeasurableSpace S}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [SFinite P] {G : Measure S} [IsProbabilityMeasure G]
    {w : S → ℝ} (hG : ∀ f : S → ℝ, Integrable f G → ∫ s, f s ∂G = ∑' s, w s * f s)
    {g : S → Ω → ℝ} {v : ℝ≥0} {φ : ℝ → ℝ} {A B : ℝ} (hgm : AEMeasurable (uncurry g) (G.prod P))
    (hsub : ∀ s, HasSubgaussianMGF (g s) v P) (hφm : Measurable φ) (hφ : ∀ x, 0 < φ x)
    (hA : ∀ x, φ x ≤ A * Real.exp |x|) (hB : ∀ x, (φ x)⁻¹ ≤ B * Real.exp |x|) :
    ∫ ω, Real.log (∫ s, φ (g s ω) ∂G) ∂P = ∫ ω, Real.log (∑' s, w s * φ (g s ω)) ∂P :=
  integral_congr_ae <| (integrable_log_integral_comp hgm hsub hφm hφ hA hB).1.mono fun _ hω =>
    congrArg Real.log (hG _ hω.1)

universe u u'

/-- **Theorem 1.3 for countably many atoms (Panchenko Eq. (1.64)).** The theorem
`exists_continuousOn_gram_approx_two_cosh_exp_measure` for the atomic measure with weights `w` on a
countable set. The averages are the series `∑' i, w i * ·`, and the average over `m` replicas is a
convergent series over `Fin m → ι`. No measurability is assumed. -/
theorem exists_continuousOn_gram_approx_countable {X : Type*} [TopologicalSpace X]
    {Cz Cy : X → ℝ} (hCz : Continuous Cz) (hCy : Continuous Cy) (vz vy : ℝ≥0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (m : ℕ) (F : (Fin m → Fin m → X) → ℝ),
      ContinuousOn F {Q | (Matrix.of fun l l' => Cz (Q l l')).PosSemidef ∧
        (Matrix.of fun l l' => Cy (Q l l')).PosSemidef} ∧ (∃ M, ∀ Q, |F Q| ≤ M) ∧
      ∀ (ι : Type u) [Countable ι] (w : ι → ℝ) (q : ι → ι → X), (∀ i, 0 ≤ w i) → HasSum w 1 →
        ∀ (Ω : Type u') [MeasurableSpace Ω] (P : Measure Ω) (z : ι → Ω → ℝ)
          (Ω' : Type u') [MeasurableSpace Ω'] (P' : Measure Ω') (y : ι → Ω' → ℝ),
        IsGaussianProcess z P → (∀ i, ∫ ω, z i ω ∂P = 0) → (∀ i, ∫ ω, z i ω ^ 2 ∂P ≤ vz) →
        (∀ i j, ∫ ω, z i ω * z j ω ∂P = Cz (q i j)) →
        IsGaussianProcess y P' → (∀ i, ∫ ω, y i ω ∂P' = 0) → (∀ i, ∫ ω, y i ω ^ 2 ∂P' ≤ vy) →
        (∀ i j, ∫ ω, y i ω * y j ω ∂P' = Cy (q i j)) →
        |((∫ ω, Real.log (∑' i, w i * (2 * Real.cosh (z i ω))) ∂P) -
            ∫ ω, Real.log (∑' i, w i * Real.exp (y i ω)) ∂P') -
          ∑' j : Fin m → ι, (∏ l, w (j l)) * F (fun l l' => q (j l) (j l'))| ≤ ε := by
  obtain ⟨m, F, hFc, ⟨M, hM⟩, h⟩ :=
    exists_continuousOn_gram_approx_two_cosh_exp_measure.{u, u'} hCz hCy vz vy hε
  refine ⟨m, F, hFc, ⟨M, hM⟩, fun ι _ w q hw0 hw Ω _ P z Ω' _ P' y hz hz0 hzv hzc hy hy0 hyv
    hyc => ?_⟩
  have hP := hz.isProbabilityMeasure
  have hP' := hy.isProbabilityMeasure
  let _ : MeasurableSpace ι := ⊤
  have : MeasurableSingletonClass ι := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  obtain ⟨G, hG, hG1, hGk⟩ := exists_isProbabilityMeasure_integral_eq_tsum hw0 hw
  have hzm : AEMeasurable (uncurry z) (G.prod P) :=
    aemeasurable_uncurry_of_countable hz.aemeasurable
  have hym : AEMeasurable (uncurry y) (G.prod P') :=
    aemeasurable_uncurry_of_countable hy.aemeasurable
  have key := h ι G q Ω P z Ω' P' y hzm hz hz0 hzv hzc hym hy hy0 hyv hyc
  rwa [integral_log_integral_comp_eq_tsum (φ := fun x => 2 * Real.cosh x) hG1 hzm
      (fun i => by simpa using
        (hz.hasGaussianLaw_eval i).hasSubgaussianMGF_of_integral_sq_le (hz0 i) (hzv i))
      (by fun_prop) (fun x => by positivity) Real.two_cosh_le_exp_abs_mul
      Real.inv_two_cosh_le_exp_abs_mul,
    integral_log_integral_comp_eq_tsum hG1 hym
      (fun i => by simpa using
        (hy.hasGaussianLaw_eval i).hasSubgaussianMGF_of_integral_sq_le (hy0 i) (hyv i))
      Real.measurable_exp Real.exp_pos exp_le_exp_abs_mul inv_exp_le_exp_abs_mul,
    hGk m _ (Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable M
      (ae_of_all _ fun j => hM _))] at key

end ProbabilityTheory
