/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Compound
import LeanMachineLearning.ForMathlib.Probability.Independence.PiGroupCoordinates
import LeanMachineLearning.ForMathlib.Probability.Independence.PiProdInfinitePiCurry
import Statlib.ForMathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Sums of independent Poisson counts over disjoint groups

The sums of independent Poisson counts `n_I ~ Po(r_I)` over pairwise disjoint groups `G ℓ` of
indices are independent Poisson variables with the summed rates. Hence a product of mixtures over
Poisson counts is one mixture over the finer counts `n_I`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProbabilityTheory

variable {M L : Type*} [Fintype M] [Fintype L]

/-- **Sums over disjoint groups of independent Poisson counts.** If `n_I ~ Po(r_I)` are independent
and the groups `G ℓ` are pairwise disjoint, the sums `(∑_{I ∈ G ℓ} n_I)_ℓ` are independent with
laws `Po(∑_{I ∈ G ℓ} r_I)`. -/
theorem map_pi_poissonMeasure_sum_groups (r : M → ℝ≥0) (G : L → Finset M)
    (hG : Pairwise (Function.onFun Disjoint G)) :
    (Measure.pi fun I : M => poissonMeasure (r I)).map (fun n ℓ => ∑ I ∈ G ℓ, n I) =
      Measure.pi fun ℓ : L => poissonMeasure (∑ I ∈ G ℓ, r I) := by
  classical
  set g : M → Option L := fun I => if h : ∃ ℓ, I ∈ G ℓ then some h.choose else none with hg
  have hgG : ∀ I ℓ, g I = some ℓ ↔ I ∈ G ℓ := by
    intro I ℓ
    by_cases h : ∃ ℓ, I ∈ G ℓ
    · simp only [hg, h, ↓reduceDIte, Option.some.injEq]
      constructor
      · rintro rfl
        exact h.choose_spec
      · intro hI
        by_contra hne
        exact Finset.disjoint_left.1 (hG hne) h.choose_spec hI
    · simp only [hg, h, ↓reduceDIte, reduceCtorEq, false_iff]
      exact fun hI => h ⟨ℓ, hI⟩
  have h1 := Measure.map_pi_group_map (D := ℕ) g (fun I => poissonMeasure (r I))
    (B := fun _ : Option L => ℕ) (fun o (x : {i // g i = o} → ℕ) => ∑ i, x i)
    (fun _ => measurable_of_countable _)
  have h2 : ∀ o : Option L, (Measure.pi fun i : {i // g i = o} => poissonMeasure (r i.val)).map
      (fun x => ∑ i, x i) = poissonMeasure (∑ i : {i // g i = o}, r i.val) := fun o =>
    (hasLaw_sum_pi_poissonMeasure (fun i : {i // g i = o} => r i.val)).map_eq
  simp only [h2] at h1
  have h3 := Measure.pi_map_comp_of_injective (fun o : Option L =>
    poissonMeasure (∑ i : {i // g i = o}, r i.val)) (f := (some : L → Option L))
    (Option.some_injective L)
  have hcomp : (fun (n : M → ℕ) (ℓ : L) => ∑ I ∈ G ℓ, n I) =
      (fun (u : Option L → ℕ) (ℓ : L) => u (some ℓ)) ∘
        (fun (x : M → ℕ) (o : Option L) => ∑ i : {i // g i = o}, x i.val) := by
    funext n ℓ
    exact Finset.sum_subtype (G ℓ) (fun I => (hgG I ℓ).symm) n
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), h1, h3]
  refine congrArg Measure.pi (funext fun ℓ => ?_)
  exact congrArg poissonMeasure (Finset.sum_subtype (G ℓ) (fun I => (hgG I ℓ).symm) r).symm

/-- **A product of Poisson mixtures as one mixture over finer counts.** Let `G ℓ` be pairwise
disjoint groups of indices. Independent variables `H_ℓ (N_ℓ, y_ℓ)`, with `N_ℓ ~ Po(∑_{I ∈ G ℓ} r_I)`
and `y_ℓ ~ Q_ℓ`, have the joint law of `H_ℓ (∑_{I ∈ G ℓ} n_I, y_ℓ)`, where the counts
`n_I ~ Po(r_I)` are independent. -/
theorem pi_map_poissonMeasure_prod_eq_map_sum_groups {E Z : Type*} [MeasurableSpace E]
    [MeasurableSpace Z] (r : M → ℝ≥0) (G : L → Finset M)
    (hG : Pairwise (Function.onFun Disjoint G)) (Q : L → Measure E)
    [∀ ℓ, IsProbabilityMeasure (Q ℓ)] {H : L → ℕ × E → Z} (hH : ∀ ℓ, Measurable (H ℓ)) :
    Measure.pi (fun ℓ => ((poissonMeasure (∑ I ∈ G ℓ, r I)).prod (Q ℓ)).map (H ℓ)) =
      ((Measure.pi fun I => poissonMeasure (r I)).prod (Measure.pi Q)).map
        fun p ℓ => H ℓ (∑ I ∈ G ℓ, p.1 I, p.2 ℓ) := by
  have hsum : MeasurePreserving (fun (n : M → ℕ) ℓ => ∑ I ∈ G ℓ, n I)
      (Measure.pi fun I => poissonMeasure (r I))
      (Measure.pi fun ℓ => poissonMeasure (∑ I ∈ G ℓ, r I)) :=
    ⟨by fun_prop, map_pi_poissonMeasure_sum_groups r G hG⟩
  have h := hsum.prod (MeasurePreserving.id (Measure.pi Q))
  have hHm : Measurable fun (z : (L → ℕ) × (L → E)) ℓ => H ℓ (z.1 ℓ, z.2 ℓ) := by fun_prop
  rw [Measure.pi_map_prod_eq_map_prod_pi _ Q hH, ← h.map_eq, Measure.map_map hHm h.measurable]
  rfl

end ProbabilityTheory
