/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Compound
public import LeanMachineLearning.ForMathlib.Probability.Independence.PiGroupCoordinates

/-!
# Sums of independent Poisson counts over disjoint groups

The sums of independent Poisson counts `n_I ~ Po(r_I)` over pairwise disjoint groups `G ℓ` of
indices are independent Poisson variables with the summed rates.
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
  have h2 : ∀ o : Option L, (Measure.pi fun i : {i // g i = o} => poissonMeasure (r i.1)).map
      (fun x => ∑ i, x i) = poissonMeasure (∑ i : {i // g i = o}, r i.1) := fun o =>
    (hasLaw_sum_pi_poissonMeasure (fun i : {i // g i = o} => r i.1)).map_eq
  simp only [h2] at h1
  have h3 := Measure.map_pi_comp_injective (fun o : Option L =>
    poissonMeasure (∑ i : {i // g i = o}, r i.1)) (f := (some : L → Option L))
    (Option.some_injective L)
  have hcomp : (fun (n : M → ℕ) (ℓ : L) => ∑ I ∈ G ℓ, n I) =
      (fun (u : Option L → ℕ) (ℓ : L) => u (some ℓ)) ∘
        (fun (x : M → ℕ) (o : Option L) => ∑ i : {i // g i = o}, x i.1) := by
    funext n ℓ
    exact Finset.sum_subtype (G ℓ) (fun I => (hgG I ℓ).symm) n
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), h1, h3]
  refine congrArg Measure.pi (funext fun ℓ => ?_)
  exact congrArg poissonMeasure (Finset.sum_subtype (G ℓ) (fun I => (hgG I ℓ).symm) r).symm

end ProbabilityTheory
