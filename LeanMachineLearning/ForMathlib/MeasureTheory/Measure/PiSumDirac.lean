/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.Topology.Algebra.InfiniteSum.PiProdENNReal
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Finite products of purely atomic measures

The product of the measures `∑ᵢ cⱼᵢ δ_{Xⱼᵢ}`, `j ∈ J`, is the purely atomic measure with an atom at
`(X_{j, q(j)})ⱼ` of mass `∏ⱼ c_{j, q(j)}` for every choice `q` of one index per coordinate. Repeated
points are allowed, and the index types need not be countable.

## Main statements

* `MeasureTheory.Measure.pi_sum_smul_dirac`
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory

/-- **Products of purely atomic measures.** The product over `j ∈ J` of the measures
`∑ᵢ c j i • δ_{X j i}` is `∑_q (∏ⱼ c j (q j)) • δ_{(X j (q j))ⱼ}`, where `q` runs over the choices of
one index for every `j`. -/
theorem Measure.pi_sum_smul_dirac {J : Type*} [Fintype J] {ι S : J → Type*}
    [∀ j, MeasurableSpace (S j)] (c : ∀ j, ι j → ℝ≥0∞) (X : ∀ j, ι j → S j)
    [∀ j, SigmaFinite (Measure.sum fun i => c j i • Measure.dirac (X j i))] :
    Measure.pi (fun j => Measure.sum fun i => c j i • Measure.dirac (X j i)) =
      Measure.sum fun q : ∀ j, ι j =>
        (∏ j, c j (q j)) • Measure.dirac fun j => X j (q j) := by
  refine Measure.pi_eq fun s hs => ?_
  simp_rw [Measure.sum_apply _ (MeasurableSet.univ_pi hs), Measure.sum_apply _ (hs _)]
  rw [← ENNReal.tsum_prod_pi]
  refine tsum_congr fun q => ?_
  simp only [Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Measure.dirac_apply' _ (hs _)]
  congr 1
  by_cases h : ∀ j, X j (q j) ∈ s j
  · simp [Set.indicator, h]
  · obtain ⟨j, hj⟩ := not_forall.1 h
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])]
    simp [Set.indicator, h]

end MeasureTheory
