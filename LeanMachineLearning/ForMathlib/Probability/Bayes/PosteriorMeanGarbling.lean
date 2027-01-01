/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Probability.Kernel.Posterior
import LeanMachineLearning.ForMathlib.Probability.Kernel.ConvexGenerator
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Posterior means under a loss of information

Let `ω` have the prior law `μ`, and let the data `x` have the law `κ ω` given `ω`. Suppose that the
data `x` are replaced by data `y` with the law `η x`. So `y` contains no more information on `ω`
than `x`. Then the posterior mean of a function `g ω` given `y` is the mean of its posterior mean
given `x`, under the conditional law of `x` given `y`. By the inequality of Jensen the average of a
convex function of the posterior mean does not increase.

## Main results

* `ProbabilityTheory.integral_convex_integral_kernel_le`: the inequality of Jensen for mixtures.
* `ProbabilityTheory.integral_convex_integral_kernel_comp_le`: the version for two kernels.
* `ProbabilityTheory.integral_convex_posteriorMean_comp_le`: the average of a convex function of the
  posterior mean does not increase under a loss of information.

## References

* D. Blackwell, *Equivalent comparisons of experiments*, Ann. Math. Statist. 24 (1953), 265--272,
  for the comparison of experiments by convex functions of the posterior law.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

section Jensen

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {ν : Measure Y} {L : Kernel Y X}

/-- **The inequality of Jensen for a mixture of laws.** Let `y` have the law `ν`, and let `x` have
the law `L y` given `y`. If `m x` is in the closed convex set `s`, and `φ` is continuous and convex
on `s`, then the average of `φ (E[m x | y])` is at most the average of `φ (m x)`. -/
theorem integral_convex_integral_kernel_le [CompleteSpace E] [IsMarkovKernel L] {φ : E → ℝ}
    {s : Set E} {m : X → E} (hφ : ConvexOn ℝ s φ) (hc : ContinuousOn φ s) (hs : IsClosed s)
    (hms : ∀ᵐ x ∂L ∘ₘ ν, m x ∈ s) (hm : Integrable m (L ∘ₘ ν))
    (hx : Integrable (fun x => φ (m x)) (L ∘ₘ ν)) (hy : Integrable (fun y => φ (∫ x, m x ∂L y)) ν) :
    ∫ y, φ (∫ x, m x ∂L y) ∂ν ≤ ∫ x, φ (m x) ∂(L ∘ₘ ν) := by
  rw [Measure.integral_bind L.aemeasurable hx]
  exact integral_mono_ae hy (Measure.integrable_integral_bind L.aemeasurable hx)
    (Kernel.ae_map_integral_le_integral hφ hc hs hms hm hx)

/-- **Jensen's inequality for the means under a composition of kernels.** Let `y` have the law `ν`,
let `x` have the law `L y` given `y`, and let `ω` have the law `K x` given `x`. Then the average of
`φ (E[g ω | y])` is at most the average of `φ (E[g ω | x])`. -/
theorem integral_convex_integral_kernel_comp_le [CompleteSpace E] [IsMarkovKernel L] {Ω : Type*}
    [MeasurableSpace Ω] {K : Kernel X Ω} [IsMarkovKernel K] {g : Ω → E} {φ : E → ℝ} {s : Set E}
    (hφ : ConvexOn ℝ s φ) (hc : ContinuousOn φ s) (hs : IsClosed s)
    (hgs : ∀ᵐ ω ∂K ∘ₘ L ∘ₘ ν, g ω ∈ s) (hg : Integrable g (K ∘ₘ L ∘ₘ ν))
    (hx : Integrable (fun x => φ (∫ ω, g ω ∂K x)) (L ∘ₘ ν))
    (hy : Integrable (fun y => φ (∫ ω, g ω ∂(K ∘ₖ L) y)) ν) :
    ∫ y, φ (∫ ω, g ω ∂(K ∘ₖ L) y) ∂ν ≤ ∫ x, φ (∫ ω, g ω ∂K x) ∂(L ∘ₘ ν) := by
  have hT : ∀ᵐ y ∂ν, φ (∫ ω, g ω ∂(K ∘ₖ L) y) = φ (∫ x, ∫ ω, g ω ∂K x ∂L y) := by
    rw [Measure.comp_assoc] at hg
    exact (Measure.ae_integrable_of_integrable_comp hg).mono fun _ hi =>
      congrArg φ (Kernel.integral_comp hi)
  rw [integral_congr_ae hT]
  refine integral_convex_integral_kernel_le hφ hc hs ?_
    (Measure.integrable_integral_bind K.aemeasurable hg) hx (hy.congr hT)
  exact ((Measure.ae_integrable_of_integrable_comp hg).and
    (Measure.ae_ae_of_ae_comp hgs)).mono fun x h => hφ.1.integral_mem hs h.2 h.1

end Jensen

variable {Ω X Y E : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} [IsFiniteMeasure μ]
  {κ : Kernel Ω X} [IsMarkovKernel κ] {η : Kernel X Y} [IsMarkovKernel η] {g : Ω → E}

/-- **A loss of information does not increase the average of a convex function of the posterior
mean.** Let `g` take values in the closed convex set `s`, and let `φ` be continuous and convex on
`s`. If the data `y` are obtained from the data `x` by the kernel `η`, then the average of
`φ (E[g | y])` is at most the average of `φ (E[g | x])`. -/
theorem integral_convex_posteriorMean_comp_le [CompleteSpace E] {φ : E → ℝ} {s : Set E}
    (hφ : ConvexOn ℝ s φ) (hc : ContinuousOn φ s) (hs : IsClosed s) (hgs : ∀ᵐ ω ∂μ, g ω ∈ s)
    (hg : Integrable g μ) (hx : Integrable (fun x => φ (∫ ω, g ω ∂(κ†μ) x)) (κ ∘ₘ μ))
    (hy : Integrable (fun y => φ (∫ ω, g ω ∂((η ∘ₖ κ)†μ) y)) (η ∘ₘ κ ∘ₘ μ)) :
    ∫ y, φ (∫ ω, g ω ∂((η ∘ₖ κ)†μ) y) ∂(η ∘ₘ κ ∘ₘ μ) ≤
      ∫ x, φ (∫ ω, g ω ∂(κ†μ) x) ∂(κ ∘ₘ μ) := by
  have h1 : κ†μ ∘ₘ κ ∘ₘ μ = μ := posterior_comp_self
  have h2 : η†(κ ∘ₘ μ) ∘ₘ η ∘ₘ κ ∘ₘ μ = κ ∘ₘ μ := posterior_comp_self
  have h3 : (η ∘ₖ κ)†μ =ᵐ[η ∘ₘ κ ∘ₘ μ] κ†μ ∘ₖ η†(κ ∘ₘ μ) := posterior_comp
  have hK : IsMarkovKernel (κ†μ) := inferInstance
  have hL : IsMarkovKernel (η†(κ ∘ₘ μ)) := inferInstance
  generalize κ†μ = K at *
  generalize η†(κ ∘ₘ μ) = L at *
  generalize (η ∘ₖ κ)†μ = K' at *
  generalize η ∘ₘ κ ∘ₘ μ = ν at *
  have h4 : ∀ᵐ y ∂ν, φ (∫ ω, g ω ∂K' y) = φ (∫ ω, g ω ∂(K ∘ₖ L) y) :=
    h3.mono fun y h => by rw [h]
  rw [integral_congr_ae h4]
  have hy' := hy.congr h4
  rw [← h2] at hx h1 ⊢
  rw [← h1] at hgs hg
  exact integral_convex_integral_kernel_comp_le hφ hc hs hgs hg hx hy'

end ProbabilityTheory
