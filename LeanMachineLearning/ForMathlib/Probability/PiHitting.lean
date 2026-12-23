/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Whether one of many independent samples hits its target

For independent `x i ∼ μ i`, `i ∈ ι`, no sample lies in its set `A i` with probability
`∏ i, (1 - μ i (A i))`. Hence, along a sequence of families, some sample hits with probability
tending to one if the expected number of hits `∑ i, μ i (A i)` tends to infinity, and with
probability tending to zero if it tends to zero. The samples need not be identically
distributed.

## Main results

* `MeasureTheory.measureReal_pi_forall_notMem`: the probability that no sample hits.
* `MeasureTheory.tendsto_measureReal_pi_forall_notMem`,
  `MeasureTheory.tendsto_measureReal_pi_exists_mem`: the two limits.
-/

@[expose] public section

open Filter Finset Real
open scoped Topology

namespace MeasureTheory

/-- The probability that no sample lies in its set. -/
theorem measureReal_pi_forall_notMem {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {A : ∀ i, Set (X i)} (hA : ∀ i, MeasurableSet (A i)) :
    (Measure.pi μ).real {x | ∀ i, x i ∉ A i} = ∏ i, (1 - (μ i).real (A i)) := by
  have hset : {x : ∀ i, X i | ∀ i, x i ∉ A i} = Set.univ.pi fun i => (A i)ᶜ := by
    ext x
    simp
  rw [hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  exact prod_congr rfl fun i _ => probReal_compl_eq_one_sub (hA i)

variable {α : Type*} {l : Filter α} {ι : α → Type*} {X : ∀ n, ι n → Type*} [∀ n, Fintype (ι n)]
  [∀ n i, MeasurableSpace (X n i)] {μ : ∀ n i, Measure (X n i)}
  [∀ n i, IsProbabilityMeasure (μ n i)] {A : ∀ n i, Set (X n i)}

/-- **Many expected hits**: if `∑ i, μ i (A i) → ∞`, some sample hits with high probability. -/
theorem tendsto_measureReal_pi_forall_notMem (hA : ∀ n i, MeasurableSet (A n i))
    (h : Tendsto (fun n => ∑ i, (μ n i).real (A n i)) l atTop) :
    Tendsto (fun n => (Measure.pi (μ n)).real {x | ∀ i, x i ∉ A n i}) l (𝓝 0) := by
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_)
    (tendsto_exp_neg_atTop_nhds_zero.comp h)
  rw [measureReal_pi_forall_notMem (μ n) (hA n), Function.comp_apply, ← sum_neg_distrib,
    exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => sub_nonneg.2 measureReal_le_one)
    fun _ _ => one_sub_le_exp_neg _

/-- **Few expected hits**: if `∑ i, μ i (A i) → 0`, no sample hits with high probability. -/
theorem tendsto_measureReal_pi_exists_mem
    (h : Tendsto (fun n => ∑ i, (μ n i).real (A n i)) l (𝓝 0)) :
    Tendsto (fun n => (Measure.pi (μ n)).real {x | ∃ i, x i ∈ A n i}) l (𝓝 0) := by
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) h
  have hset : {x : ∀ i, X n i | ∃ i, x i ∈ A n i} = ⋃ i, Function.eval i ⁻¹' A n i := by
    ext x
    simp
  rw [hset]
  refine (measureReal_iUnion_fintype_le _).trans (sum_le_sum fun i _ => ?_)
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    ((measurePreserving_eval (μ n) i).measure_preimage_le _)

end MeasureTheory
