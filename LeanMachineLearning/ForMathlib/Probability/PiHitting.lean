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
# Whether one of many independent samples hits a set

For `x i`, `i ∈ ι`, i.i.d. with law `μ`, no sample lies in `A` with probability
`(1 - μ A) ^ |ι|`. Hence, along a sequence of sample sizes and sets, some sample hits with
probability tending to one if the expected number of hits `|ι| μ A` tends to infinity, and with
probability tending to zero if it tends to zero.

## Main results

* `MeasureTheory.measureReal_pi_forall_notMem`: the probability that no sample hits.
* `MeasureTheory.tendsto_measureReal_pi_forall_notMem`,
  `MeasureTheory.tendsto_measureReal_pi_exists_mem`: the two limits.
-/

@[expose] public section

open Filter Finset Real
open scoped Topology

namespace MeasureTheory

/-- The probability that none of the i.i.d. samples lies in `A`. -/
theorem measureReal_pi_forall_notMem {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {A : Set X} (hA : MeasurableSet A) :
    (Measure.pi fun _ : ι => μ).real {x | ∀ i, x i ∉ A} =
      (1 - μ.real A) ^ Fintype.card ι := by
  have hset : {x : ι → X | ∀ i, x i ∉ A} = Set.univ.pi fun _ => Aᶜ := by
    ext x
    simp
  rw [hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [← measureReal_def, prod_const, card_univ, probReal_compl_eq_one_sub hA]

variable {α : Type*} {l : Filter α} {ι X : α → Type*} [∀ n, Fintype (ι n)]
  [∀ n, MeasurableSpace (X n)] {μ : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (μ n)]
  {A : ∀ n, Set (X n)}

/-- **Many expected hits**: if `|ι| μ A → ∞`, some sample lies in `A` with high probability. -/
theorem tendsto_measureReal_pi_forall_notMem (hA : ∀ n, MeasurableSet (A n))
    (h : Tendsto (fun n => (Fintype.card (ι n) : ℝ) * (μ n).real (A n)) l atTop) :
    Tendsto (fun n => (Measure.pi fun _ : ι n => μ n).real {x | ∀ i, x i ∉ A n}) l (𝓝 0) := by
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_)
    (tendsto_exp_neg_atTop_nhds_zero.comp h)
  rw [measureReal_pi_forall_notMem (μ n) (hA n), Function.comp_apply, ← mul_neg,
    exp_natCast_mul]
  exact pow_le_pow_left₀ (sub_nonneg.2 measureReal_le_one) (one_sub_le_exp_neg _) _

/-- **Few expected hits**: if `|ι| μ A → 0`, no sample lies in `A` with high probability. -/
theorem tendsto_measureReal_pi_exists_mem
    (h : Tendsto (fun n => (Fintype.card (ι n) : ℝ) * (μ n).real (A n)) l (𝓝 0)) :
    Tendsto (fun n => (Measure.pi fun _ : ι n => μ n).real {x | ∃ i, x i ∈ A n}) l (𝓝 0) := by
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) h
  have hset : {x : ι n → X n | ∃ i, x i ∈ A n} = ⋃ i, Function.eval i ⁻¹' A n := by
    ext x
    simp
  rw [hset]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  refine (sum_le_sum fun i _ => ?_).trans_eq
    (by rw [sum_const, card_univ, nsmul_eq_mul])
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    ((measurePreserving_eval (fun _ : ι n => μ n) i).measure_preimage_le _)

end MeasureTheory
