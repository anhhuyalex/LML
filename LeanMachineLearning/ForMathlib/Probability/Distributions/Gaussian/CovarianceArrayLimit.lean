/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Portmanteau
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GramApproximation.BoundedContinuous
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.ProductMeasure

/-!
# Weak limits of random covariance arrays of Gaussian processes

Let `σ 0, σ 1, …` be a sample from a random measure `G`, and let `(g s)` be a Gaussian process with
the second moments `C (q s t)` for a continuous function `C`. The array `C (q (σ k) (σ k'))` is
positive semidefinite, and this property is preserved under weak limits of the law of the array
`q (σ k) (σ k')`.
-/

@[expose] public section

open MeasureTheory Filter Topology Function

namespace ProbabilityTheory

/-- **Limits of random covariance arrays are positive semidefinite.** The entries `q (σ k) (σ k')`
are in a metrizable space `X`, and `C ∘ q` is the covariance of a Gaussian process. -/
theorem ae_posSemidef_of_tendsto_gaussian_covariance_array {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] {C : X → ℝ} (hC : Continuous C) {ι : Type*} {l : Filter ι} [l.NeBot]
    {S A Ω : ι → Type*} [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSpace (A i)]
    [∀ i, MeasurableSpace (Ω i)] {q : ∀ i, S i → S i → X} (hq : ∀ i, Measurable (uncurry (q i)))
    {μ : ∀ i, Measure (A i)} {G : ∀ i, A i → Measure (S i)} {P : ∀ i, Measure (Ω i)}
    {g : ∀ i, S i → Ω i → ℝ} (hg : ∀ i, IsGaussianProcess (g i) (P i))
    (hgq : ∀ i s t, ∫ ω, g i s ω * g i t ω ∂P i = C (q i s t))
    {Λ : ι → ProbabilityMeasure (ℕ → ℕ → X)} (hΛ : ∀ i, (Λ i : Measure (ℕ → ℕ → X)) =
      ((μ i).bind fun a => Measure.infinitePi fun _ : ℕ => G i a).map
        fun σ k k' => q i (σ k) (σ k'))
    {Λ' : ProbabilityMeasure (ℕ → ℕ → X)} (hlim : Tendsto Λ l (𝓝 Λ')) :
    ∀ᵐ Q ∂(Λ' : Measure (ℕ → ℕ → X)), (Matrix.of fun k k' => C (Q k k')).PosSemidef := by
  have hcl := isClosed_setOf_posSemidef_map (n := ℕ) hC
  refine ProbabilityMeasure.ae_mem_of_tendsto_of_isClosed hlim hcl (.of_forall fun i => ?_)
  rw [hΛ i]
  exact (ae_map_iff (measurable_array_of_uncurry (hq i)).aemeasurable hcl.measurableSet).2
    (.of_forall fun σ => posSemidef_of_integral_mul_eq (hg i) (hgq i) σ)

end ProbabilityTheory
