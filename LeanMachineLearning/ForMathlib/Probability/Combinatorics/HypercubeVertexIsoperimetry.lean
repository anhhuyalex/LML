/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Distributions.PoissonBinomial.Basic
import LeanMachineLearning.ForMathlib.Combinatorics.SetFamily.WeightedVertexIsoperimetry

/-!
# Vertex isoperimetry in the hypercube with a product measure

Let `t` be a random subset of a finite type which contains the elements `i` independently with
probabilities `p i`. The number of elements of `t` has a Poisson-binomial law. For a decreasing
family `𝒜` of sets, this file bounds the probability of the sets at distance at most `r` from `𝒜`
from below. The extremal families are the balls `{t | #t < k}`. No relation between the
probabilities `p i` is needed.

For increasing families the statement is false, see
`ProbabilityTheory.exists_isUpperSet_boundary_lt`.

## Main results

* `ProbabilityTheory.poissonBinomialMeasure_real_singleton_mul_le`: the Poisson-binomial law is
  log-concave.
* `ProbabilityTheory.poissonBinomialMeasure_real_Iio_le_sum_filter_symmDiff_le`: the isoperimetric
  inequality for decreasing families.
* `ProbabilityTheory.poissonBinomialMeasure_real_singleton_le_sum_boundary`: the form for the
  vertex boundary.
* `ProbabilityTheory.exists_isUpperSet_boundary_lt`: a counterexample for increasing families.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 7.8.
* B. Bollobás and I. Leader, *Isoperimetric inequalities and fractional set systems*, J. Combin.
  Theory Ser. A **56** (1991), 63–74.
-/

public section

open Finset TauCeti.Probability
open scoped symmDiff unitInterval

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι]

/-- The weight of a success set as a product of real numbers. -/
private theorem coe_poissonBinomialWeight [DecidableEq ι] (p : ι → I) (t : Finset ι) :
    (poissonBinomialWeight p t : ℝ) = (∏ i ∈ t, (p i : ℝ)) * ∏ i ∈ univ \ t, (1 - (p i : ℝ)) := by
  rw [poissonBinomialWeight_def, compl_eq_univ_sdiff]
  push_cast
  simp

/-- The probability of less than `k` successes. -/
private theorem poissonBinomialMeasure_real_Iio (p : ι → I) (k : ℕ) :
    (poissonBinomialMeasure p).real (Set.Iio k) =
      ∑ j ∈ range k, (poissonBinomialMeasure p).real {j} := by
  rw [← coe_range, ← MeasureTheory.sum_measureReal_singleton]

/-- **The Poisson-binomial law is log-concave**, with no internal zeros: for `i ≤ j`,
`ℙ(N = i) ℙ(N = j + 2) ≤ ℙ(N = i + 1) ℙ(N = j + 1)`. -/
theorem poissonBinomialMeasure_real_singleton_mul_le (p : ι → I) {i j : ℕ} (hij : i ≤ j) :
    (poissonBinomialMeasure p).real {i} * (poissonBinomialMeasure p).real {j + 2} ≤
      (poissonBinomialMeasure p).real {i + 1} * (poissonBinomialMeasure p).real {j + 1} := by
  classical
  simp only [poissonBinomialMeasure_real_singleton, coe_poissonBinomialWeight]
  exact sum_powersetCard_mul_le_sum_powersetCard_mul (fun i _ ↦ unitInterval.nonneg (p i))
    (fun i _ ↦ unitInterval.one_sub_nonneg (p i)) hij

/-- **Vertex isoperimetry for decreasing families under a product measure.** Let the random set `t`
contain the elements `i` independently with probabilities `p i`, and let `N = #t`. If `𝒜` is a
decreasing family with positive probability and
`ℙ(N < k) + φ ℙ(N = k) ≤ ℙ(t ∈ 𝒜)` for some `φ ∈ [0, 1]`, then the probability that `t` is at
distance at most `r` from `𝒜` is at least `ℙ(N < k + r) + φ ℙ(N = k + r)`. -/
theorem poissonBinomialMeasure_real_Iio_le_sum_filter_symmDiff_le [DecidableEq ι] (p : ι → I)
    {𝒜 : Finset (Finset ι)} (h𝒜 : IsLowerSet (𝒜 : Set (Finset ι)))
    (hpos : 0 < ∑ t ∈ 𝒜, (poissonBinomialWeight p t : ℝ)) {k : ℕ} {φ : ℝ} (hφ₀ : 0 ≤ φ)
    (hφ₁ : φ ≤ 1)
    (h : (poissonBinomialMeasure p).real (Set.Iio k) + φ * (poissonBinomialMeasure p).real {k} ≤
      ∑ t ∈ 𝒜, (poissonBinomialWeight p t : ℝ)) (r : ℕ) :
    (poissonBinomialMeasure p).real (Set.Iio (k + r)) +
        φ * (poissonBinomialMeasure p).real {k + r} ≤
      ∑ t with ∃ u ∈ 𝒜, #(t ∆ u) ≤ r, (poissonBinomialWeight p t : ℝ) := by
  simp only [poissonBinomialMeasure_real_Iio, poissonBinomialMeasure_real_singleton,
    coe_poissonBinomialWeight] at hpos h ⊢
  rw [← powerset_univ]
  exact sum_range_add_mul_le_sum_filter_symmDiff_le (fun i _ ↦ unitInterval.nonneg (p i))
    (fun i _ ↦ unitInterval.one_sub_nonneg (p i))
    (fun t _ ↦ mem_powerset.2 (subset_univ t)) (.inl h𝒜) hpos
    hφ₀ hφ₁ h r

/-- **The vertex boundary of a decreasing family under a product measure.** If a decreasing family
`𝒜` has the probability `ℙ(N < k)` of a ball and this is positive, then the probability of its
vertex boundary is at least `ℙ(N = k)`, the probability of the boundary of the ball. -/
theorem poissonBinomialMeasure_real_singleton_le_sum_boundary [DecidableEq ι] (p : ι → I)
    {𝒜 : Finset (Finset ι)} (h𝒜 : IsLowerSet (𝒜 : Set (Finset ι)))
    (hpos : 0 < ∑ t ∈ 𝒜, (poissonBinomialWeight p t : ℝ)) {k : ℕ}
    (h : ∑ t ∈ 𝒜, (poissonBinomialWeight p t : ℝ) =
      (poissonBinomialMeasure p).real (Set.Iio k)) :
    (poissonBinomialMeasure p).real {k} ≤
      ∑ t ∈ univ \ 𝒜 with ∃ u ∈ 𝒜, #(t ∆ u) = 1, (poissonBinomialWeight p t : ℝ) := by
  simp only [poissonBinomialMeasure_real_Iio, poissonBinomialMeasure_real_singleton,
    coe_poissonBinomialWeight] at hpos h ⊢
  rw [← powerset_univ]
  exact sum_powersetCard_le_sum_filter_symmDiff_eq_one (fun i _ ↦ unitInterval.nonneg (p i))
    (fun i _ ↦ unitInterval.one_sub_nonneg (p i))
    (fun t _ ↦ mem_powerset.2 (subset_univ t)) (.inl h𝒜) hpos h

/-- **The isoperimetric inequality is false for increasing families.** For two independent elements
with probability `3 / 4`, the family `𝒜` of the full set is increasing and has a larger probability
than the ball `{t | #t < 2}`, namely `9 / 16` against `7 / 16`. But the vertex boundary of `𝒜` has
the probability `6 / 16`, and the boundary of the ball has the probability `9 / 16`. -/
theorem exists_isUpperSet_boundary_lt :
    ∃ 𝒜 : Finset (Finset (Fin 2)), IsUpperSet (𝒜 : Set (Finset (Fin 2))) ∧
      ∑ t : Finset (Fin 2) with #t < 2, (3 / 4 : ℚ) ^ #t * (1 / 4) ^ #(univ \ t) <
        ∑ t ∈ 𝒜, (3 / 4 : ℚ) ^ #t * (1 / 4) ^ #(univ \ t) ∧
      ∑ t with t ∉ 𝒜 ∧ ∃ u ∈ 𝒜, #(t ∆ u) = 1, (3 / 4 : ℚ) ^ #t * (1 / 4) ^ #(univ \ t) <
        ∑ t : Finset (Fin 2) with #t = 2, (3 / 4 : ℚ) ^ #t * (1 / 4) ^ #(univ \ t) := by
  refine ⟨{univ}, ?_, ?_, ?_⟩
  · intro t t' h ht
    rw [mem_coe, mem_singleton] at ht ⊢
    exact univ_subset_iff.1 (ht ▸ h)
  · decide +kernel
  · decide +kernel

end ProbabilityTheory
