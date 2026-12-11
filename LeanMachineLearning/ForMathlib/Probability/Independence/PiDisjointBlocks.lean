/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Independence.IntegralIndepFun
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Integrals of products of functions of disjoint coordinate blocks of a product measure

* `MeasureTheory.integral_prod_eq_prod_integral_pi_of_disjoint`: for the product measure
  `Measure.pi μ` on `ι → X` and measurable functions `G l` that depend only on the coordinates of
  pairwise disjoint blocks `J l ⊆ ι`, `∫ ∏_l G l = ∏_l ∫ G l`.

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
`∫ ∏_l G l = ∏_l ∫ G l`; no bound or integrability is needed, and `X` need not be assumed nonempty
(it is, as soon as some `μ i` is a probability measure). -/
theorem integral_prod_eq_prod_integral_pi_of_disjoint (μ : ι → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] (J : L → Finset ι) (hJ : Pairwise (Function.onFun Disjoint J))
    (G : L → (ι → X) → 𝕜) (hG : ∀ l, Measurable (G l))
    (hGJ : ∀ l σ σ', (∀ i ∈ J l, σ i = σ' i) → G l σ = G l σ') :
    ∫ σ, ∏ l, G l σ ∂Measure.pi μ = ∏ l, ∫ σ, G l σ ∂Measure.pi μ := by
  classical
  obtain ⟨σ₀⟩ : Nonempty (ι → X) := nonempty_of_isProbabilityMeasure (Measure.pi μ)
  have hind := iIndepFun_pi (μ := μ) (X := fun i => (id : X → X)) (fun i => aemeasurable_id)
  let b : ι → Option L := fun i => if h : ∃ l, i ∈ J l then some h.choose else none
  have hb : ∀ l, ∀ i ∈ J l, b i = some l := fun l i hi => by
    have h : ∃ l, i ∈ J l := ⟨l, hi⟩
    simp only [b, h, ↓reduceDIte, Option.some.injEq]
    by_contra hne
    exact (Finset.disjoint_left.1 (hJ hne) h.choose_spec) hi
  let ext : ∀ l : L, ({i // b i = some l} → X) → ι → X := fun l y i =>
    if h : b i = some l then y ⟨i, h⟩ else σ₀ i
  let F : (j : Option L) → ({i // b i = j} → X) → 𝕜 := fun j y =>
    match j, y with
    | none, _ => 1
    | some l, y => G l (ext l y)
  have hF : ∀ j, Measurable (F j) := by
    intro j
    cases j with
    | none => exact measurable_const
    | some l =>
      refine (hG l).comp (measurable_pi_iff.2 fun i => ?_)
      by_cases h : b i = some l
      · simp only [ext, h, ↓reduceDIte]
        exact measurable_pi_apply _
      · simp only [ext, h, ↓reduceDIte]
        exact measurable_const
  have hmeas : ∀ i, AEMeasurable (fun σ : ι → X => id (σ i)) (Measure.pi μ) := fun i =>
    (measurable_pi_apply i).aemeasurable
  have key := hind.integral_finset_prod_fiber hmeas b F hF
    (Finset.univ.map ⟨some, Option.some_injective L⟩)
  have hFG : ∀ l σ, F (some l) (fun i : {i // b i = some l} => σ i) = G l σ := fun l σ =>
    hGJ l _ _ fun i hi => by simp [ext, hb l i hi]
  simp only [Finset.prod_map, Function.Embedding.coeFn_mk] at key
  simpa [hFG] using key

end MeasureTheory
