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
# Moments of rectangular permanents under i.i.d. weights

We prove the exact first-moment identity for the rectangular permanent `Z[a](S, T)` under an
i.i.d. matrix of real weights:
`E Z[a](S, T) = (|T|.descFactorial |S|) * (∫ x, x ∂ρ) ^ |S|`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped EmbeddingSum

namespace ProbabilityTheory

/-- **Exact expectation of the rectangular permanent under i.i.d. weights:**
`E Z[a](S, T) = (|T|.descFactorial |S|) * (∫ x, x ∂ρ) ^ |S|`. -/
theorem integral_embeddingSum_pi {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun x : ℝ => x) ρ)
    (S : Finset ι) (T : Finset κ) :
    ∫ a : ι → κ → ℝ, Z[a](S, T)
      ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ) =
    (T.card.descFactorial S.card : ℝ) * (∫ x, x ∂ρ) ^ S.card := by
  classical
  set Q := Measure.pi fun _ : κ => ρ
  set P := Measure.pi fun _ : ι => Q
  have hterm : ∀ σ : S ↪ T,
      Integrable (fun a : ι → κ → ℝ => ∏ i : S, a i.1 (σ i).1) P ∧
      ∫ a : ι → κ → ℝ, (∏ i : S, a i.1 (σ i).1) ∂P = (∫ x, x ∂ρ) ^ S.card := by
    intro σ
    let g : S → (κ → ℝ) → ℝ := fun i r => r (σ i).1
    have hg_int : ∀ i : S, Integrable (g i) Q := fun i => by
      have hmp := measurePreserving_eval (fun _ : κ => ρ) (σ i).1
      exact hmp.integrable_comp_of_integrable hρ
    have hg_eq : ∀ i : S, ∫ r, g i r ∂Q = ∫ x, x ∂ρ := fun i => by
      have hmp := measurePreserving_eval (fun _ : κ => ρ) (σ i).1
      have h := integral_map (μ := Q) hmp.measurable.aemeasurable (f := fun x : ℝ => x)
        measurable_id.aestronglyMeasurable
      rw [hmp.map_eq] at h
      exact h.symm
    let f : ι → (κ → ℝ) → ℝ := fun i r => if h : i ∈ S then r (σ ⟨i, h⟩).1 else 1
    have hprod_eq : ∀ a : ι → κ → ℝ, ∏ i : S, a i.1 (σ i).1 = ∏ i : ι, f i (a i) := fun a => by
      symm
      calc ∏ i : ι, f i (a i) = ∏ i ∈ S, f i (a i) :=
            (Finset.prod_subset (Finset.subset_univ S) fun i _ hi => by simp [f, hi]).symm
        _ = ∏ i : S, f i.1 (a i.1) := (Finset.prod_coe_sort S (fun i => f i (a i))).symm
        _ = ∏ i : S, a i.1 (σ i).1 := Finset.prod_congr rfl fun i _ => by simp [f, i.2]
    have hf_int : ∀ i : ι, Integrable (f i) Q := fun i => by
      by_cases hi : i ∈ S
      · simp only [f, dite_eq_left hi]; exact hg_int ⟨i, hi⟩
      · simp only [f, dite_eq_right hi]; exact integrable_const (1 : ℝ)
    simp_rw [hprod_eq]
    refine ⟨Integrable.fintype_prod (μ := fun _ : ι => Q) hf_int, ?_⟩
    rw [integral_fintype_prod_eq_prod (μ := fun _ : ι => Q) f]
    calc ∏ i : ι, ∫ r, f i r ∂Q = ∏ i ∈ S, ∫ r, f i r ∂Q :=
          (Finset.prod_subset (Finset.subset_univ S) fun i _ hi => by simp [f, hi]).symm
      _ = ∏ i : S, ∫ r, f i.1 r ∂Q := (Finset.prod_coe_sort S _).symm
      _ = ∏ _i : S, ∫ x, x ∂ρ := Finset.prod_congr rfl fun i _ => by
            simp only [f, dite_eq_left i.2]; exact hg_eq i
      _ = (∫ x, x ∂ρ) ^ S.card := by simp [Finset.prod_const]
  change ∫ a : ι → κ → ℝ, (∑ σ : S ↪ T, ∏ i : S, a i.1 (σ i).1) ∂P = _
  rw [integral_finsetSum _ fun σ _ => (hterm σ).1]
  simp_rw [(hterm _).2, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq,
    Fintype.card_coe, nsmul_eq_mul]

end ProbabilityTheory
