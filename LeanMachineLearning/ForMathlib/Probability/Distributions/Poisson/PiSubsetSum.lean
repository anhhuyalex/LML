/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.PartitionSums
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# The count over a subset of independent Poisson-marked coordinates

If the coordinates `ω j = (n_j, b_j)` are independent with `n_j ~ Po(r_j)` and an arbitrary
independent mark `b_j`, the total count `∑_{j ∈ S} n_j` over a finite set `S` of coordinates is
Poisson with mean `∑_{j ∈ S} r_j` (`hasLaw_sum_finset_pi_poissonMeasure_prod`). In the diluted
model the coordinates are the clauses, `n_j` the number of terms of the clause and `S` the clauses
through a given site.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProbabilityTheory

variable {C : Type*} [Fintype C] {β : C → Type*} [∀ j, MeasurableSpace (β j)]

/-- **The count over a subset of independent Poisson-marked coordinates is Poisson.** -/
theorem hasLaw_sum_finset_pi_poissonMeasure_prod (r : C → ℝ≥0) (ν : ∀ j, Measure (β j))
    [∀ j, IsProbabilityMeasure (ν j)] (S : Finset C) :
    HasLaw (fun ω : (j : C) → ℕ × β j => ∑ j ∈ S, (ω j).1) (poissonMeasure (∑ j ∈ S, r j))
      (Measure.pi fun j => (poissonMeasure (r j)).prod (ν j)) := by
  have h1 : (Measure.pi fun j => (poissonMeasure (r j)).prod (ν j)).map
      (fun (ω : (j : C) → ℕ × β j) j => (ω j).1) =
        Measure.pi fun j => poissonMeasure (r j) := by
    have hmap : ∀ j, ((poissonMeasure (r j)).prod (ν j)).map Prod.fst = poissonMeasure (r j) :=
      fun j => Measure.map_fst_prod.trans (by simp)
    have := Measure.pi_map_pi (μ := fun j => (poissonMeasure (r j)).prod (ν j))
      (f := fun j (x : ℕ × β j) => x.1) (fun j => measurable_fst.aemeasurable)
    simpa only [hmap] using this
  have h2 := map_pi_poissonMeasure_sum_groups r (fun _ : Unit => S) (fun a b h => (h rfl).elim)
  refine ⟨?_, ?_⟩
  · exact (Finset.measurable_sum _ fun j _ => measurable_fst.comp (measurable_pi_apply j))
      |>.aemeasurable
  · have h3 := congrArg (Measure.map fun u : Unit → ℕ => u ()) h2
    rw [Measure.map_map (measurable_pi_apply ()) (by fun_prop), ← h1,
      Measure.map_map (by fun_prop) (by fun_prop)] at h3
    simpa [Function.comp_def] using h3.trans (by
      rw [(measurePreserving_eval (fun _ : Unit => poissonMeasure (∑ j ∈ S, r j)) ()).map_eq])

end ProbabilityTheory
