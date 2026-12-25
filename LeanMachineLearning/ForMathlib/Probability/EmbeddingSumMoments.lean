/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.EmbeddingSum
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Moments of rectangular permanents under independent weights

The mean of the rectangular permanent `Z[a](S, T)` of a random matrix with independent rows is the
rectangular permanent of the matrix of means (`ProbabilityTheory.integral_embeddingSum_pi_rows`).
For i.i.d. weights this is
`E Z[a](S, T) = (|T|.descFactorial |S|) * (∫ x, x ∂ρ) ^ |S|`
(`ProbabilityTheory.integral_embeddingSum_pi`). The weights are real or complex.
-/

@[expose] public section

open Finset MeasureTheory
open scoped EmbeddingSum

namespace ProbabilityTheory

/-- **Expectation of the rectangular permanent under independent rows:** the rows `a i` are
independent with laws `μ i`; the entries of one row need not be independent. The mean of
`Z[a](S, T)` is the rectangular permanent of the matrix of means. -/
theorem integral_embeddingSum_pi_rows {ι κ 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
    (μ : ι → Measure (κ → 𝕜)) [∀ i, IsProbabilityMeasure (μ i)] (S : Finset ι) (T : Finset κ)
    (hμ : ∀ i ∈ S, ∀ j ∈ T, Integrable (fun r => r j) (μ i)) :
    ∫ a, Z[a](S, T) ∂(Measure.pi μ) = Z[fun i j => ∫ r, r j ∂μ i](S, T) := by
  classical
  let f (σ : S ↪ T) (i : ι) (r : κ → 𝕜) : 𝕜 := if h : i ∈ S then r (σ ⟨i, h⟩) else 1
  have hf_int (σ : S ↪ T) (i : ι) : Integrable (f σ i) (μ i) := by
    by_cases hi : i ∈ S
    · simpa only [f, hi, dite_true] using hμ i hi _ (σ ⟨i, hi⟩).property
    · simpa only [f, hi, dite_false] using integrable_const (1 : 𝕜)
  have hprod (g : ι → 𝕜) (hg : ∀ i ∉ S, g i = 1) : ∏ i : S, g i = ∏ i, g i := by
    rw [Finset.prod_coe_sort S g]
    exact Finset.prod_subset (Finset.subset_univ S) fun i _ hi => hg i hi
  have hterm (σ : S ↪ T) (a : ι → κ → 𝕜) : ∏ i : S, a i (σ i) = ∏ i, f σ i (a i) := by
    rw [← hprod _ fun i hi => by simp [f, hi]]
    exact Finset.prod_congr rfl fun i _ => by simp [f]
  simp_rw [embeddingSum_def, hterm]
  rw [integral_finsetSum _ fun σ _ => Integrable.fintype_prod_dep (hf_int σ)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_fintype_prod_eq_prod, ← hprod _ fun i hi => by simp [f, hi]]
  exact Finset.prod_congr rfl fun i _ => by simp [f]

/-- **Exact expectation of the rectangular permanent under i.i.d. weights:**
`E Z[a](S, T) = (|T|.descFactorial |S|) * (∫ x, x ∂ρ) ^ |S|`. -/
theorem integral_embeddingSum_pi {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [RCLike 𝕜]
    (ρ : Measure 𝕜) [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun x : 𝕜 => x) ρ)
    (S : Finset ι) (T : Finset κ) :
    ∫ a : ι → κ → 𝕜, Z[a](S, T)
      ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ) =
    (T.card.descFactorial S.card : 𝕜) * (∫ x, x ∂ρ) ^ S.card := by
  rw [integral_embeddingSum_pi_rows _ S T fun i _ j _ =>
    integrable_comp_eval (μ := fun _ : κ => ρ) (f := fun x : 𝕜 => x) hρ]
  simp_rw [integral_comp_eval (μ := fun _ : κ => ρ) (f := fun x : 𝕜 => x) hρ.aestronglyMeasurable]
  simp [embeddingSum_def, Fintype.card_embedding_eq]

end ProbabilityTheory
