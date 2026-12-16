/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.Logic.Function.DependsOn

/-!
# Marginals of products of functions of disjoint blocks of coordinates

`MeasureTheory.lmarginal μ s f` integrates `f` over the coordinates in `s` only. If the factors
of a product use disjoint blocks of the integrated coordinates, the marginal of the product over
the union of the blocks is the product of the marginals. The measures are only σ-finite and the
factors are nonnegative, so no integrability is needed. This is the factorization behind belief
propagation on trees.

For product measures of probability measures and integrals over all coordinates, see
`MeasureTheory.integral_pi_prod_of_disjoint_supports`.
-/

@[expose] public section

open Function Finset
open scoped ENNReal

namespace MeasureTheory

variable {δ : Type*} [DecidableEq δ] {X : δ → Type*} [∀ i, MeasurableSpace (X i)]
  {μ : ∀ i, Measure (X i)} {f g : (∀ i, X i) → ℝ≥0∞} {s : Finset δ}

/-- Marginalizing removes the integrated coordinates from those a function depends on. -/
theorem _root_.DependsOn.lmarginal {u : Set δ} (hf : DependsOn f u) :
    DependsOn (∫⋯∫⁻_s, f ∂μ) (u \ s) := fun x y hxy => by
  refine lintegral_congr fun z => hf fun i hi => ?_
  by_cases his : i ∈ s
  · simp [updateFinset, his]
  · simpa [updateFinset, his] using hxy i ⟨hi, his⟩

/-- A factor which does not depend on the integrated coordinates leaves the marginal. -/
theorem lmarginal_mul_of_dependsOn (hf : Measurable f) (hg : DependsOn g (↑s)ᶜ) :
    ∫⋯∫⁻_s, (fun x => g x * f x) ∂μ = fun x => g x * (∫⋯∫⁻_s, f ∂μ) x := by
  funext x
  have h (y : ∀ i : s, X i) : g (updateFinset x s y) = g x := hg fun i hi => by
    simp [updateFinset, show i ∉ s by simpa using hi]
  simp only [lmarginal, h]
  exact lintegral_const_mul _ (hf.comp measurable_updateFinset)

/-- **Marginals factorize over disjoint blocks.** If `f k` depends only on the coordinates in
`D k`, the blocks `S k` are pairwise disjoint and `D k` does not meet the other blocks, then the
marginal of `∏ k, f k` over `⋃ k, S k` is the product of the marginals of `f k` over `S k`. -/
theorem lmarginal_biUnion_prod [∀ i, SigmaFinite (μ i)] {K : Type*} (t : Finset K)
    (S : K → Finset δ) (D : K → Set δ) (f : K → (∀ i, X i) → ℝ≥0∞)
    (hf : ∀ k ∈ t, Measurable (f k)) (hS : (t : Set K).PairwiseDisjoint S)
    (hdep : ∀ k ∈ t, DependsOn (f k) (D k))
    (hD : ∀ k ∈ t, ∀ l ∈ t, k ≠ l → Disjoint (D k) (S l)) :
    ∫⋯∫⁻_t.biUnion S, (fun x => ∏ k ∈ t, f k x) ∂μ =
      fun x => ∏ k ∈ t, (∫⋯∫⁻_S k, f k ∂μ) x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hat : a ∈ insert a t := mem_insert_self a t
    have hsub {k} (hk : k ∈ t) : k ∈ insert a t := mem_insert_of_mem hk
    have hne {k} (hk : k ∈ t) : a ≠ k := fun h => ha (h ▸ hk)
    have hdisj : Disjoint (S a) (t.biUnion S) :=
      (disjoint_biUnion_right _ _ _).2 fun k hk => hS hat (hsub hk) (hne hk)
    have hm : Measurable fun x => ∏ k ∈ t, f k x :=
      Finset.measurable_prod _ fun k hk => hf k (hsub hk)
    -- the factor `f a` does not see the other blocks
    have ha' : DependsOn (f a) (↑(t.biUnion S))ᶜ := fun x y h => by
      refine hdep a hat fun i hi => h i fun hiT => ?_
      obtain ⟨k, hk, hik⟩ := mem_biUnion.1 hiT
      exact Set.disjoint_left.1 (hD a hat k (hsub hk) (hne hk)) hi hik
    -- and the other marginals do not see the block of `a`
    have hG : DependsOn (fun x => ∏ k ∈ t, (∫⋯∫⁻_S k, f k ∂μ) x) (↑(S a))ᶜ := fun x y h => by
      refine prod_congr rfl fun k hk => ?_
      refine (hdep k (hsub hk)).lmarginal fun i hi => h i fun hia => ?_
      exact Set.disjoint_left.1 (hD k (hsub hk) a hat (hne hk).symm) hi.1 hia
    rw [biUnion_insert, lmarginal_union μ _
      (Finset.measurable_prod _ fun k hk => hf k hk) hdisj]
    simp_rw [prod_insert ha]
    rw [lmarginal_mul_of_dependsOn hm ha', ih (fun k hk => hf k (hsub hk))
      (hS.subset (coe_subset.2 (subset_insert a t))) (fun k hk => hdep k (hsub hk))
      (fun k hk l hl => hD k (hsub hk) l (hsub hl))]
    simp_rw [mul_comm (f a _)]
    rw [lmarginal_mul_of_dependsOn (hf a hat) hG]
    funext x
    rw [mul_comm]

end MeasureTheory
