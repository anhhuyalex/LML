/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Function.ConvergenceInDistributionUniform
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.CovarianceArrayLimit
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LipschitzInMean
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreshPattern
public import LeanMachineLearning.ForMathlib.Probability.ExponentiallyLikely
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture

/-!
# A fresh pattern whose covariance is a function of the overlap

`FreshPattern.lean` treats fields of a fresh pattern whose covariance is the overlap array itself.
Here the covariance is, asymptotically, the image `κ (R)` of the overlap `R` under a continuous
nondecreasing function `κ` with `κ 1 = 1`. The limit of the mean free energy is the value of the
recursion at the path `max (κ ∘ p) 0`, where `p` is the quantile path of the overlaps. The values of
`κ` may be negative, but the limiting covariance has nonnegative entries by Talagrand's positivity
principle.

## Main results

* `SpinGlasses.tendsto_overlapLaw_map_of_tendsto_sub`: the limit of the covariance arrays.
* `SpinGlasses.isGhirlandaGuerraOverlapLaw_map_of_tendsto_sub`: this limit is an overlap law
  with the Ghirlanda–Guerra identities.
* `SpinGlasses.tendsto_integral_log_integral_exp_monotonePathRecursion_of_tendsto_sub`: the limit of
  the mean free energy.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Topology Set
open scoped ENNReal NNReal

namespace SpinGlasses

variable {ι : Type*} {l : Filter ι} {S : ι → Type*}
  [∀ i, MeasurableSpace (S i)]

/-- **Limits of arrays that are asymptotically a function of the overlaps.** Let `σ` be a random
sequence of points of `S i` with the law `Q i`. Let the laws of the arrays `R (σ k) (σ k')` converge
to `Γ`, and let `q (σ k) (σ k') - κ (R (σ k) (σ k'))` tend to zero in probability, for a continuous
`κ`. Then the laws of the arrays `q (σ k) (σ k')` converge to the law of `κ` of an array with the
law `Γ`. -/
theorem tendsto_overlapLaw_map_of_tendsto_sub {Q : ∀ i, Measure (ℕ → S i)}
    {R q : ∀ i, S i → S i → ℝ} (hR : ∀ i, Measurable (uncurry (R i)))
    (hq : ∀ i, Measurable (uncurry (q i))) {κ : ℝ → ℝ} (hκ : Continuous κ)
    (hsub : ∀ k k', Tendsto
      (fun x : Σ i, ℕ → S i => q x.1 (x.2 k) (x.2 k') - κ (R x.1 (x.2 k) (x.2 k')))
      (asymptoticallyLikely l Q) (𝓝 0))
    {Λ Λ' : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ i, (Λ i : Measure (ℕ → ℕ → ℝ)) = (Q i).map fun σ k k' => R i (σ k) (σ k'))
    (hΛ' : ∀ i, (Λ' i : Measure (ℕ → ℕ → ℝ)) = (Q i).map fun σ k k' => q i (σ k) (σ k'))
    {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)} (hlim : Tendsto Λ l (𝓝 Γ)) :
    Tendsto Λ' l (𝓝 (Γ.map fun B k k' => κ (B k k'))) := by
  have hκ' : Continuous fun (B : ℕ → ℕ → ℝ) k k' => κ (B k k') := by fun_prop
  have hRm i := measurable_array_of_uncurry (ι := ℕ) (hR i)
  have hqm i := measurable_array_of_uncurry (ι := ℕ) (hq i)
  refine ProbabilityMeasure.tendsto_of_tendsto_asymptoticallyLikely_uniformity
    (fun i => (hκ'.measurable.comp (hRm i)).aemeasurable) (fun i => (hqm i).aemeasurable)
    (Λ := fun i => (Λ i).map fun B k k' => κ (B k k')) (fun i => ?_) hΛ'
    (((ProbabilityMeasure.continuous_map hκ').tendsto Γ).comp hlim) ?_
  · rw [ProbabilityMeasure.toMeasure_map, hΛ i, Measure.map_map hκ'.measurable (hRm i)]
  · simp only [Pi.uniformity, tendsto_iInf, tendsto_comap_iff]
    intro k k'
    rw [uniformity_eq_comap_nhds_zero, tendsto_comap_iff]
    exact hsub k k'

/-- **The limiting covariance has the Ghirlanda–Guerra identities.** Let `q` be the covariance of
Gaussian processes `g`, and let `q (σ k) (σ k') - κ (R (σ k) (σ k'))` tend to zero in probability
for a continuous `κ`. If the arrays of `R` converge to a Ghirlanda–Guerra overlap law `Γ` with the
diagonal `d`, then the image of `Γ` under `κ` is a Ghirlanda–Guerra overlap law with the diagonal
`κ d`. It is positive semidefinite as a limit of Gram arrays. -/
theorem isGhirlandaGuerraOverlapLaw_map_of_tendsto_sub [l.NeBot] {A Ω : ι → Type*}
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (A i)}
    {G : ∀ i, A i → Measure (S i)} {R q : ∀ i, S i → S i → ℝ}
    (hR : ∀ i, Measurable (uncurry (R i))) (hq : ∀ i, Measurable (uncurry (q i))) {κ : ℝ → ℝ}
    (hκ : Continuous κ)
    (hsub : ∀ k k', Tendsto
      (fun x : Σ i, ℕ → S i => q x.1 (x.2 k) (x.2 k') - κ (R x.1 (x.2 k) (x.2 k')))
      (asymptoticallyLikely l fun i => (μ i).bind fun a => Measure.infinitePi fun _ : ℕ => G i a)
      (𝓝 0))
    {P : ∀ i, Measure (Ω i)} {g : ∀ i, S i → Ω i → ℝ} (hg : ∀ i, IsGaussianProcess (g i) (P i))
    (hgq : ∀ i s t, ∫ ω, g i s ω * g i t ω ∂P i = q i s t)
    {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ i, (Λ i : Measure (ℕ → ℕ → ℝ)) =
      ((μ i).bind fun a => Measure.infinitePi fun _ : ℕ => G i a).map
        fun σ k k' => R i (σ k) (σ k'))
    {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)} (hlim : Tendsto Λ l (𝓝 Γ)) {d : ℝ}
    (hΓ : IsGhirlandaGuerraOverlapLaw d (Γ : Measure (ℕ → ℕ → ℝ))) :
    IsGhirlandaGuerraOverlapLaw (κ d)
      ((Γ.map fun B k k' => κ (B k k') : ProbabilityMeasure (ℕ → ℕ → ℝ)) :
        Measure (ℕ → ℕ → ℝ)) := by
  have hκ' : Measurable fun (B : ℕ → ℕ → ℝ) k k' => κ (B k k') := by fun_prop
  have (i : ι) : IsProbabilityMeasure ((μ i).bind fun a => Measure.infinitePi fun _ : ℕ => G i a) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_array_of_uncurry (ι := ℕ) (hR i)).aemeasurable).1 (hΛ i ▸ inferInstance)
  let Λ' (i : ι) : ProbabilityMeasure (ℕ → ℕ → ℝ) :=
    ⟨((μ i).bind fun a => Measure.infinitePi fun _ : ℕ => G i a).map fun σ k k' => q i (σ k) (σ k'),
      (Measure.isProbabilityMeasure_map_iff
        (measurable_array_of_uncurry (ι := ℕ) (hq i)).aemeasurable).2 inferInstance⟩
  have hpsd := ae_posSemidef_of_tendsto_gaussian_covariance_array (C := id) (Λ := Λ') continuous_id
    hq hg hgq (fun _ => rfl) (tendsto_overlapLaw_map_of_tendsto_sub hR hq hκ hsub hΛ (fun _ => rfl)
      hlim)
  exact hΓ.map hκ.measurable (ae_of_ae_map hκ'.aemeasurable hpsd)

variable {S Ω : ι → Type} {A : ι → Type*} [∀ i, MeasurableSpace (S i)]
  [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (A i)} [∀ i, IsProbabilityMeasure (μ i)] {G : ∀ i, A i → Measure (S i)}
  [∀ i a, IsProbabilityMeasure (G i a)]

/-- **The mean free energy of a fresh pattern whose covariance is asymptotically a function of the
overlap.** In the situation of `tendsto_overlapLaw_map_of_tendsto_sub`, let `q` be the covariance of
centered Gaussian processes `g` with the variance `1`, and let `R` have the diagonal `1`. If the
limiting law `Γ` of the arrays of `R` has the Ghirlanda–Guerra identities, and `p` is its quantile
path, then the mean free energy converges to the value of the recursion at the positive part of
`κ ∘ p`, for a nondecreasing `κ` with `κ 1 = 1`. -/
theorem tendsto_integral_log_integral_exp_monotonePathRecursion_of_tendsto_sub {f : ℝ → ℝ}
    (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|) (hG : ∀ i, Measurable (G i))
    {R q : ∀ i, S i → S i → ℝ} (hR : ∀ i, Measurable (uncurry (R i)))
    (hq : ∀ i, Measurable (uncurry (q i))) (hq1 : ∀ i s, q i s s = 1) {κ : ℝ → ℝ}
    (hκ : Continuous κ) (hκm : Monotone κ) (hκ1 : κ 1 = 1)
    (hsub : ∀ k k', Tendsto
      (fun x : Σ i, ℕ → S i => q x.1 (x.2 k) (x.2 k') - κ (R x.1 (x.2 k) (x.2 k')))
      (asymptoticallyLikely l fun i => (μ i).bind fun a => Measure.infinitePi fun _ : ℕ => G i a)
      (𝓝 0))
    {P : ∀ i, Measure (Ω i)} {g : ∀ i, S i → Ω i → ℝ} (hgm : ∀ i, Measurable (uncurry (g i)))
    (hg : ∀ i, IsGaussianProcess (g i) (P i)) (hg0 : ∀ i s, ∫ ω, g i s ω ∂P i = 0)
    (hgq : ∀ i s t, ∫ ω, g i s ω * g i t ω ∂P i = q i s t)
    {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ i, (Λ i : Measure (ℕ → ℕ → ℝ)) =
      ((μ i).bind fun a => Measure.infinitePi fun _ : ℕ => G i a).map
        fun σ k k' => R i (σ k) (σ k'))
    {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)} (hlim : Tendsto Λ l (𝓝 Γ))
    (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ))) {p : ℝ → ℝ}
    (hp : IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p) :
    Tendsto (fun i => ∫ a, ∫ ω, Real.log (∫ s, Real.exp (f (g i s ω)) ∂G i a) ∂P i ∂μ i) l
      (𝓝 (monotonePathRecursion f 1 fun u => max (κ (p u)) 0)) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hκ' : Measurable fun (B : ℕ → ℕ → ℝ) k k' => κ (B k k') := by fun_prop
  have (i : ι) : IsProbabilityMeasure ((μ i).bind fun a => Measure.infinitePi fun _ : ℕ => G i a) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_array_of_uncurry (ι := ℕ) (hR i)).aemeasurable).1 (hΛ i ▸ inferInstance)
  let Λ' (i : ι) : ProbabilityMeasure (ℕ → ℕ → ℝ) :=
    ⟨((μ i).bind fun a => Measure.infinitePi fun _ : ℕ => G i a).map fun σ k k' => q i (σ k) (σ k'),
      (Measure.isProbabilityMeasure_map_iff
        (measurable_array_of_uncurry (ι := ℕ) (hq i)).aemeasurable).2 inferInstance⟩
  have hlim' : Tendsto Λ' l (𝓝 (Γ.map fun B k k' => κ (B k k'))) :=
    tendsto_overlapLaw_map_of_tendsto_sub hR hq hκ hsub hΛ (fun _ => rfl) hlim
  have hΓ' := isGhirlandaGuerraOverlapLaw_map_of_tendsto_sub hR hq hκ hsub hg hgq hΛ hlim hΓ
  rw [hκ1] at hΓ'
  refine tendsto_integral_log_integral_exp_monotonePathRecursion hf hO hq hq1 hG hgm hg hg0 hgq
    (fun _ => rfl) hlim' hΓ' (hp.comp (θ := fun x => max (κ x) 0)
      (fun x y h => max_le_max_right 0 (hκm h)) (le_max_right _ _) (by simp [hκ1]) ?_)
  -- the overlap of two replicas is nonnegative in the limit
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_map (by fun_prop) hκ']
  refine Measure.map_congr ((ae_of_ae_map hκ'.aemeasurable hΓ'.ae_apply_zero_one_mem_Icc).mono
    fun B hB => (max_eq_left hB.1).symm)

end SpinGlasses
