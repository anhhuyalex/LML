/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.PiDisjointSupports

/-!
# Integrals of products of functions of disjoint coordinate blocks of a product measure

* `MeasureTheory.integral_prod_eq_prod_integral_pi_of_disjoint`: for the product measure
  `Measure.pi μ` on `ι → X` and measurable functions `G l` that depend only on the coordinates of
  pairwise disjoint blocks `J l ⊆ ι`, `∫ ∏_l G l = ∏_l ∫ G l`.

It is the case of a `Fintype`-indexed pairwise disjoint family of blocks, with all the block
indices used, of the more general `MeasureTheory.integral_pi_prod_of_disjoint_supports_dep`
(dependent coordinate spaces, an arbitrary finite set `W` of blocks).

This is the factorization behind Talagrand's Lemma 6.4.5 ((6.88)–(6.89): the factors of
`𝓔` depend on disjoint sets of coordinates, so under a product measure the average of the product
is the product of the averages).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MeasureTheory

variable {𝕜 ι X L : Type*} [RCLike 𝕜] [Fintype ι] [MeasurableSpace X] [Fintype L]

/-- **Product of functions of disjoint blocks.** Let `Measure.pi μ` be a product of probability
measures on `ι → X`, `J l ⊆ ι` pairwise disjoint and `G l` measurable functions of `σ : ι → X`
with values in `ℝ`, `ℂ` or any `RCLike` field that depend on `σ` only through `σ|_{J l}`. Then
`∫ ∏_l G l = ∏_l ∫ G l`; no bound or integrability is needed. -/
theorem integral_prod_eq_prod_integral_pi_of_disjoint (μ : ι → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] (J : L → Finset ι) (hJ : Pairwise (Function.onFun Disjoint J))
    (G : L → (ι → X) → 𝕜) (hG : ∀ l, Measurable (G l))
    (hGJ : ∀ l σ σ', (∀ i ∈ J l, σ i = σ' i) → G l σ = G l σ') :
    ∫ σ, ∏ l, G l σ ∂Measure.pi μ = ∏ l, ∫ σ, G l σ ∂Measure.pi μ := by
  simpa using integral_pi_prod_of_disjoint_supports_dep μ J G Finset.univ
    (fun _ _ _ _ hvw => hJ hvw) (fun l _ => hG l) (fun l _ σ σ' h => hGJ l σ σ' h)

end MeasureTheory
