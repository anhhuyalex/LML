/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.Subgradient.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import LeanMachineLearning.ForMathlib.Analysis.Convex.Subgradient.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Convex functions, Markov kernels and generators

Jensen's inequality for a Markov kernel `κ` says that `φ (κ f) ≤ κ (φ ∘ f)` for a convex function
`φ`. The infinitesimal version for a Markov semigroup with generator `A` is
`φ' (f) A f ≤ A (φ ∘ f)`.

The infinitesimal version is stated for a family of Markov kernels `κ i` and nonnegative numbers
`a i`, such that `a i (κ i f - f)` converges in measure to `A f` and `a i (κ i (φ ∘ f) - φ ∘ f)`
converges in measure to `A (φ ∘ f)` along a countably generated filter. For a semigroup, take
`κ t = P t` and `a t = t⁻¹` with `t → 0+`. Convergence in `Lᵖ` implies convergence in measure.

## Main results

* `ProbabilityTheory.Kernel.ae_map_integral_le_integral`: Jensen's inequality.
* `ProbabilityTheory.Kernel.ae_hasSubgradientWithinAt_apply_le_of_tendstoInMeasure`: the
  infinitesimal version for every subgradient of a convex function on a normed space.
* `ProbabilityTheory.Kernel.ae_deriv_mul_le_of_tendstoInMeasure`: the case of a differentiable
  function on the real line.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 2.6(b), (c).
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace ProbabilityTheory.Kernel

variable {α β E : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {s : Set E} {φ : E → ℝ}
  {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]

/-- **Jensen's inequality for a Markov kernel**: `φ (κ f) ≤ κ (φ ∘ f)` almost everywhere. -/
theorem ae_map_integral_le_integral {κ : Kernel α β} [IsMarkovKernel κ] {f : β → E}
    (hφ : ConvexOn ℝ s φ) (hφc : ContinuousOn φ s) (hs : IsClosed s)
    (hfs : ∀ᵐ y ∂(κ ∘ₘ μ), f y ∈ s) (hf : Integrable f (κ ∘ₘ μ))
    (hφf : Integrable (φ ∘ f) (κ ∘ₘ μ)) :
    ∀ᵐ x ∂μ, φ (∫ y, f y ∂κ x) ≤ ∫ y, φ (f y) ∂κ x := by
  filter_upwards [Measure.ae_integrable_of_integrable_comp hf,
    Measure.ae_integrable_of_integrable_comp hφf, Measure.ae_ae_of_ae_comp hfs] with x h1 h2 h3
  exact hφ.map_integral_le hφc hs h3 h1 h2

/-- **The generator of a Markov semigroup and a convex function.** Let `a i (κ i f - f) → L` and
`a i (κ i (φ ∘ f) - φ ∘ f) → G` in measure for Markov kernels `κ i` and nonnegative numbers `a i`.
Then `g (L x) ≤ G x` for almost every `x` and every subgradient `g` of `φ` at `f x`. -/
theorem ae_hasSubgradientWithinAt_apply_le_of_tendstoInMeasure {κ : ι → Kernel α α}
    [∀ n, IsMarkovKernel (κ n)] {a : ι → ℝ} (ha : ∀ n, 0 ≤ a n) {f L : α → E} {G : α → ℝ}
    (hφ : ConvexOn ℝ s φ) (hφc : ContinuousOn φ s) (hs : IsClosed s)
    (hfs : ∀ n, ∀ᵐ y ∂(κ n ∘ₘ μ), f y ∈ s) (hf : ∀ n, Integrable f (κ n ∘ₘ μ))
    (hφf : ∀ n, Integrable (φ ∘ f) (κ n ∘ₘ μ))
    (hL : TendstoInMeasure μ (fun n x => a n • (∫ y, f y ∂κ n x - f x)) l L)
    (hG : TendstoInMeasure μ (fun n x => a n * (∫ y, φ (f y) ∂κ n x - φ (f x))) l G) :
    ∀ᵐ x ∂μ, ∀ g : E →L[ℝ] ℝ, HasSubgradientWithinAt φ g s (f x) → g (L x) ≤ G x := by
  obtain ⟨ns, hns, hLae⟩ := hL.exists_seq_tendsto_ae'
  obtain ⟨ms, hms, hGae⟩ := (hG.comp hns).exists_seq_tendsto_ae'
  have hJ := ae_all_iff.2 fun n =>
    ae_map_integral_le_integral hφ hφc hs (hfs (ns n)) (hf (ns n)) (hφf (ns n))
  have hmem : ∀ᵐ x ∂μ, ∀ n, ∫ y, f y ∂κ (ns n) x ∈ s := ae_all_iff.2 fun n => by
    filter_upwards [Measure.ae_integrable_of_integrable_comp (hf (ns n)),
      Measure.ae_ae_of_ae_comp (hfs (ns n))] with x h1 h2
    exact hφ.1.integral_mem hs h2 h1
  filter_upwards [hLae, hGae, hJ, hmem] with x h1 h2 h3 h4 g hg
  refine le_of_tendsto_of_tendsto'
    ((g.continuous.tendsto _).comp (h1.comp hms)) h2 fun i => ?_
  have h := hasSubgradientWithinAt_iff_le.1 hg _ (h4 (ms i))
  simp only [Function.comp_apply, map_smul, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (ha _)
  linarith [h3 (ms i)]

/-- **The generator of a Markov semigroup and a differentiable convex function** `φ` on the real
line: `φ' (f) A f ≤ A (φ ∘ f)`. Here `L` and `G` are the limits in measure of the difference
quotients of `f` and `φ ∘ f`. -/
theorem ae_deriv_mul_le_of_tendstoInMeasure {κ : ι → Kernel α α} [∀ n, IsMarkovKernel (κ n)]
    {a : ι → ℝ} (ha : ∀ n, 0 ≤ a n) {f L G : α → ℝ} {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ)
    (hφd : Differentiable ℝ φ) (hf : ∀ n, Integrable f (κ n ∘ₘ μ))
    (hφf : ∀ n, Integrable (φ ∘ f) (κ n ∘ₘ μ))
    (hL : TendstoInMeasure μ (fun n x => a n * (∫ y, f y ∂κ n x - f x)) l L)
    (hG : TendstoInMeasure μ (fun n x => a n * (∫ y, φ (f y) ∂κ n x - φ (f x))) l G) :
    ∀ᵐ x ∂μ, deriv φ (f x) * L x ≤ G x := by
  filter_upwards [ae_hasSubgradientWithinAt_apply_le_of_tendstoInMeasure ha hφ
    hφd.continuous.continuousOn isClosed_univ (fun _ => .of_forall fun _ => mem_univ _) hf hφf hL
    hG] with x hx
  have h := hx _ ((hφd (f x)).hasFDerivAt.hasSubgradientWithinAt hφ (mem_univ _))
  rwa [← toSpanSingleton_deriv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
    mul_comm] at h

end ProbabilityTheory.Kernel
