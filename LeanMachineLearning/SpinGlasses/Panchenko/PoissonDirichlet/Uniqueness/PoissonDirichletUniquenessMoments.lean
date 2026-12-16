/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ExtOfMomentsSeparating
public import Mathlib.Probability.IdentDistrib
public import LeanMachineLearning.SpinGlasses.Panchenko.PoissonDirichlet.Uniqueness.PoissonDirichletUniqueness

/-!
# Moment comparison on the Poisson--Dirichlet simplex

The analytic uniqueness step is independent of the Ghirlanda--Guerra recurrence:
if two probability laws agree on products of the higher power sums, then they
agree as measures on the compact simplex. Talagrand's identities provide the
moment equalities in a subsequent step.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses

/-- The expectations of the products of the higher power sums determine a finite measure on the
compact simplex. The power sums are bounded by one and separate the points, so this is a case of
`ext_of_integral_prod_eq_of_isTight`. -/
theorem poissonDirichletSimplex_measure_ext_of_powerSum_products
    (μ ν : Measure 𝕍) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (k : ℕ) (s : Fin k → ℕ) (hs : ∀ i, 2 ≤ s i),
      (∫ x, ∏ i, (poissonDirichletPowerSum (s i) (hs i)) x ∂μ) =
      ∫ x, ∏ i, (poissonDirichletPowerSum (s i) (hs i)) x ∂ν) : μ = ν := by
  let _ : MetricSpace 𝕍 := TopologicalSpace.metrizableSpaceMetric 𝕍
  refine ext_of_integral_prod_eq_of_isTight
    (fun s : {s : ℕ // 2 ≤ s} => poissonDirichletPowerSum s.1 s.2) (fun s x => ?_)
    (fun x y hxy => ?_) μ ν (fun ε hε => ⟨Set.univ, isCompact_univ, by simpa using hε.le⟩)
    (fun ε hε => ⟨Set.univ, isCompact_univ, by simpa using hε.le⟩) fun l => ?_
  · obtain ⟨k, hk⟩ : ∃ k, s.1 = k + 1 := ⟨s.1 - 1, by have := s.2; omega⟩
    change |∑' j, x.1 j ^ s.1| ≤ 1
    rw [abs_of_nonneg (tsum_nonneg fun j => pow_nonneg (x.2.1 j) _), hk]
    exact (poissonDirichletSimplex_powerSum_le_first_pow x k).trans
      (pow_le_one₀ (x.2.1 0) (poissonDirichletSimplex_coordinate_mem x.2 0).2)
  · by_contra hc
    push Not at hc
    exact hxy (poissonDirichletSimplex_eq_of_powerSums_eq x y fun s hs => hc ⟨s, hs⟩)
  · have e : ∀ x : 𝕍, (l.map fun f => poissonDirichletPowerSum f.1 f.2 x).prod =
        ∏ i : Fin l.length, poissonDirichletPowerSum (l.get i).1 (l.get i).2 x := fun x =>
      (Fin.prod_univ_fun_getElem l fun f => poissonDirichletPowerSum f.1 f.2 x).symm
    simp only [e]
    exact h l.length (fun i => (l.get i).1) fun i => (l.get i).2

/-- A sequence of nonnegative weights summing to one and decreasing in rank
belongs to the compact simplex (which also includes subprobability limits). -/
theorem mem_poissonDirichletSimplex_of_hasSum
    {w : ℕ → ℝ} (hw0 : ∀ j, 0 ≤ w j) (hanti : Antitone w)
    (hs : HasSum w 1) : w ∈ 𝕍 := by
  refine ⟨hw0, hanti, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg hw0 hs.summable]
  simp [hs.tsum_eq]

end SpinGlasses
