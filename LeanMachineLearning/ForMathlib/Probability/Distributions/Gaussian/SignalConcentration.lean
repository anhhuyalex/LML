/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianLogIntegralExpConcentration
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianPiLinearForm
public import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.LogSumExp
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IndependentCoordinates
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SignalChannel
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BoundedTilted

/-!
# Concentration for Gaussian signal channels

For additive independent standard Gaussian noise, centered log-partition functions
have sub-Gaussian bounds from the squared norm of the signal map.

## Main results

* `ProbabilityTheory.hasSubgaussianMGF_log_integral_exp_add_dotProduct_pi_gaussianReal` treats
  finite linear features with an integrable exponential bias.
* `ProbabilityTheory.hasSubgaussianMGF_log_integral_exp_gaussianSignalEnergy` applies the bound
  to the Gaussian signal log likelihood at a fixed deterministic observation plus noise.
* `ProbabilityTheory.integral_log_integral_exp_gaussianSignalEnergy_le_of_cover` bounds the expected
  log-partition function of a reference measure dominated by finitely many pieces by the
  largest piece, up to a `log |κ|` term.

## References

* F. Krzakala and L. Zdeborová, *Statistical physics of inference*, Chapter 8, Section 8.4.
-/

@[expose] public section

open MeasureTheory Finset Matrix
open scoped NNReal

namespace ProbabilityTheory

/-- A Gaussian log-partition function of finite linear features concentrates with a parameter
given by a uniform bound on the squared norms of the features. -/
theorem hasSubgaussianMGF_log_integral_exp_add_dotProduct_pi_gaussianReal
    {S K : Type*} [MeasurableSpace S] [Fintype K] {G : Measure S} [NeZero G]
    {a : S → K → ℝ} (ha : ∀ k, Measurable (a · k)) {v : ℝ}
    (hv : ∀ s, a s ⬝ᵥ a s ≤ v) {h : S → ℝ}
    (hi : Integrable (fun s => Real.exp (h s)) G) :
    HasSubgaussianMGF (fun z => Real.log (∫ s, Real.exp (h s + a s ⬝ᵥ z) ∂G) -
      ∫ z', Real.log (∫ s, Real.exp (h s + a s ⬝ᵥ z') ∂G)
        ∂Measure.pi (fun _ : K => gaussianReal 0 1)) (2 * v.toNNReal)
      (Measure.pi fun _ : K => gaussianReal 0 1) := by
  have hg : IsGaussianProcess (fun s (z : K → ℝ) => a s ⬝ᵥ z)
      (Measure.pi fun _ : K => gaussianReal 0 1) := by
    simpa only [Measure.infinitePi_eq_pi, dotProduct, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      using (isGaussianProcess_pi_gaussianReal (α := K)).sum_clm_comp
        (fun s k => ContinuousLinearMap.lsmul ℝ ℝ (a s k)) (fun _ k => k)
  apply hasSubgaussianMGF_log_integral_exp_add hg _ _ hi
  · exact Finset.measurable_sum _ fun k _ =>
      ((ha k).comp measurable_fst).mul ((measurable_pi_apply k).comp measurable_snd)
  · intro s
    simp_rw [pow_two, integral_dotProduct_mul_dotProduct_pi_gaussianReal]
    exact hv s

/-- The Gaussian signal log-partition function at a deterministic observation plus independent
standard Gaussian noise concentrates uniformly in the deterministic observation. -/
theorem hasSubgaussianMGF_log_integral_exp_gaussianSignalEnergy
    {S K : Type*} [MeasurableSpace S] [Fintype K] {G : Measure S} [IsFiniteMeasure G] [NeZero G]
    {a : S → K → ℝ} (ha : Measurable a) {v : ℝ} (hv : ∀ s, a s ⬝ᵥ a s ≤ v) (y : K → ℝ) :
    HasSubgaussianMGF
      (fun z => Real.log (∫ s, Real.exp (∑ k, ((y + z) k * a s k - a s k ^ 2 / 2)) ∂G) -
        ∫ z', Real.log (∫ s, Real.exp (∑ k, ((y + z') k * a s k - a s k ^ 2 / 2)) ∂G)
          ∂Measure.pi (fun _ : K => gaussianReal 0 1)) (2 * v.toNNReal)
      (Measure.pi fun _ : K => gaussianReal 0 1) := by
  have hm : Measurable ((fun x => ∑ k, (y k * a x k - a x k ^ 2 / 2))) :=
    (measurable_gaussianSignalEnergy ha).comp (measurable_const.prodMk measurable_id)
  have hi : Integrable (fun s => Real.exp (∑ k, (y k * a s k - a s k ^ 2 / 2))) G :=
    integrable_exp_of_ae_le hm.aemeasurable (ae_of_all _ (gaussianSignalEnergy_le a y))
  have hsplit (s : S) (z : K → ℝ) :
      (∑ k, (y k * a s k - a s k ^ 2 / 2)) + a s ⬝ᵥ z = (∑ k, ((y + z) k * a s k - a s k ^ 2 / 2))
          := by
    simp only [dotProduct, ← Finset.sum_add_distrib, Pi.add_apply]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simpa only [hsplit] using hasSubgaussianMGF_log_integral_exp_add_dotProduct_pi_gaussianReal
    (a := a) (fun k => (measurable_pi_apply k).comp ha) hv hi

/-- **Covering the reference measure by finitely many pieces.** If the reference measure `ν` is
dominated by the sum of finitely many finite nonzero pieces `G b`, and the expected log-partition
functions of the pieces are at most `B`, then the expected log-partition function of `ν` is at most
`B + log |κ| / t + v t` (with `v` the squared-norm bound of the features), for every
`t ∈ (0, 1]`. -/
theorem integral_log_integral_exp_gaussianSignalEnergy_le_of_cover
    {S K κ : Type*} [MeasurableSpace S] [Fintype K] [Fintype κ] [Nonempty κ]
    {ν : Measure S} [IsFiniteMeasure ν] [NeZero ν] {G : κ → Measure S}
    [∀ b, IsFiniteMeasure (G b)] [∀ b, NeZero (G b)] (hcover : ν ≤ ∑ b, G b)
    {a : S → K → ℝ} (ha : Measurable a) {v : ℝ} (hv : ∀ s, a s ⬝ᵥ a s ≤ v) (y : K → ℝ) {B : ℝ}
    (hB : ∀ b, ∫ z, Real.log (∫ s, Real.exp (∑ k, ((y + z) k * a s k - a s k ^ 2 / 2)) ∂G b)
      ∂Measure.pi (fun _ : K => gaussianReal 0 1) ≤ B) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∫ z, Real.log (∫ s, Real.exp (∑ k, ((y + z) k * a s k - a s k ^ 2 / 2)) ∂ν)
        ∂Measure.pi (fun _ : K => gaussianReal 0 1) ≤
      B + (Real.log (Fintype.card κ) / t + (2 * v.toNNReal) * t / 2) := by
  have hm' (y' : K → ℝ) : Measurable ((fun x => ∑ k, (y' k * a x k - a x k ^ 2 / 2))) := by
    have h := (measurable_gaussianSignalEnergy ha).comp
      ((measurable_const (a := y')).prodMk (measurable_id (α := S)))
    exact h
  have hm (z : K → ℝ) : Measurable ((fun x => ∑ k, ((y + z) k * a x k - a x k ^ 2 / 2))) := hm' _
  have hint {μ : Measure S} [IsFiniteMeasure μ] (z : K → ℝ) :
      Integrable (fun s => Real.exp (∑ k, ((y + z) k * a s k - a s k ^ 2 / 2))) μ :=
    integrable_exp_of_ae_le (hm z).aemeasurable (ae_of_all _ (gaussianSignalEnergy_le a (y + z)))
  have hpos {μ : Measure S} [IsFiniteMeasure μ] [NeZero μ] (z : K → ℝ) :
      0 < ∫ s, Real.exp (∑ k, ((y + z) k * a s k - a s k ^ 2 / 2)) ∂μ :=
    integral_exp_pos_of_ae_le (hm z).aemeasurable (ae_of_all _ (gaussianSignalEnergy_le a (y + z)))
  have hY (b : κ) := hasSubgaussianMGF_log_integral_exp_gaussianSignalEnergy (G := G b) ha hv y
  have hYint (b : κ) : Integrable (fun z => Real.log (∫ s,
      Real.exp (∑ k, ((y + z) k * a s k - a s k ^ 2 / 2)) ∂G b))
      (Measure.pi fun _ : K => gaussianReal 0 1) := by
    exact ((hY b).integrable.add (integrable_const (∫ z', Real.log (∫ s,
      Real.exp (∑ k, ((y + z') k * a s k - a s k ^ 2 / 2)) ∂G b)
      ∂Measure.pi (fun _ : K => gaussianReal 0 1)))
      ).congr (ae_of_all _ fun z => sub_add_cancel _ _)
  have hpt (z : K → ℝ) : Real.log (∫ s, Real.exp (∑ k, ((y + z) k * a s k - a s k ^ 2 / 2)) ∂ν) ≤
      Real.log (∑ b, Real.exp (Real.log (∫ s, Real.exp (∑ k, ((y + z) k * a s k - a s k ^ 2 / 2))
        ∂G b))) := by
    simp_rw [fun b => Real.exp_log (hpos (μ := G b) z)]
    refine Real.log_le_log (hpos (μ := ν) z) ?_
    rw [← integral_finsetSum_measure (fun b _ => hint z)]
    exact integral_mono_measure hcover (ae_of_all _ fun s => (Real.exp_pos _).le)
      (integrable_finsetSum_measure.2 fun b _ => hint z)
  have hνint : Integrable (fun z => Real.log (∫ s, Real.exp (∑ k, ((y + z) k * a s k - a s k ^ 2 /
      2))
      ∂ν)) (Measure.pi fun _ : K => gaussianReal 0 1) := by
    exact ((hasSubgaussianMGF_log_integral_exp_gaussianSignalEnergy (G := ν) ha hv y
      ).integrable.add (integrable_const (∫ z', Real.log (∫ s,
        Real.exp (∑ k, ((y + z') k * a s k - a s k ^ 2 / 2)) ∂ν)
        ∂Measure.pi (fun _ : K => gaussianReal 0 1)))
      ).congr (ae_of_all _ fun z => sub_add_cancel _ _)
  exact (integral_mono hνint (integrable_log_sum_exp hYint) hpt).trans
    (integral_log_sum_exp_le_of_hasSubgaussianMGF_sub_integral hY hB ht0 ht1)

end ProbabilityTheory
