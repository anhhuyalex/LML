/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.NthLargestAtomRank
public import LeanMachineLearning.ForMathlib.Probability.PointProcess.PoissonDirichlet.Basic

/-!
# The points of a Poisson process in decreasing order

A Poisson process on the line is built from independent blocks, so its points are named by a block
and a position in the block. This file compares the points with the decreasing sequence
`nthLargestAtom n` of the counting measure. If infinitely many points are given, and they are
positive, summable and pairwise distinct, then the decreasing sequence consists of the same numbers
in another order. These assumptions hold almost surely for the intensity `ζ x ^ (-1 - ζ) dx`,
`0 < ζ < 1`.

The order depends on the sample. It is chosen after the sample is fixed, so no measurability of the
order is claimed or needed.

## Main statements

* `ProbabilityTheory.tsum_nthLargestAtom_poissonCountingMeasure`: the sum of the ranked atoms is the
  integral of `x` over the positive points.
* `ProbabilityTheory.exists_equiv_nthLargestAtom_poissonCountingMeasure`
* `ProbabilityTheory.ae_exists_equiv_nthLargestAtom`
* `ProbabilityTheory.ae_injective_nthLargestAtom_pos_finite`
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {ι : Type*}

/-- The sum of the ranked atoms of a counting measure is the integral of `x` over its positive
points. Nothing is assumed about the points. -/
theorem tsum_nthLargestAtom_poissonCountingMeasure (N : ι → ℕ) (x : ι → ℕ → ℝ) :
    ∑' n, nthLargestAtom n (poissonCountingMeasure N x) =
      ∫⁻ y in Ioi 0, ENNReal.ofReal y ∂poissonCountingMeasure N x :=
  tsum_nthLargestAtom fun _ _ =>
    poissonCountingMeasure_apply_eq_top_or_natCast N x measurableSet_Ioi

/-- **The ranked atoms are the points in another order.** Assume that there are infinitely many
points and that they are positive, summable and pairwise distinct. -/
theorem exists_equiv_nthLargestAtom_poissonCountingMeasure (N : ι → ℕ) (x : ι → ℕ → ℝ)
    [Infinite {q : ι × ℕ // q.2 < N q.1}]
    (hpos : ∀ q : {q : ι × ℕ // q.2 < N q.1}, 0 < x q.1.1 q.1.2)
    (hs : Summable fun q : {q : ι × ℕ // q.2 < N q.1} => x q.1.1 q.1.2)
    (hinj : Function.Injective fun q : {q : ι × ℕ // q.2 < N q.1} => x q.1.1 q.1.2) :
    ∃ e : {q : ι × ℕ // q.2 < N q.1} ≃ ℕ, ∀ n,
      nthLargestAtom n (poissonCountingMeasure N x) =
        ENNReal.ofReal (x (e.symm n).1.1 (e.symm n).1.2) := by
  obtain ⟨e, he⟩ := exists_equiv_nthLargestAtom_sum_dirac _ hinj hpos hs
  refine ⟨e, fun n => ?_⟩
  rw [poissonCountingMeasure_eq_sum_dirac, ← he (e.symm n), Equiv.apply_symm_apply]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Countable ι] {ζ : ℝ}
  {ν : ι → Measure ℝ} [∀ k, IsProbabilityMeasure (ν k)] {r : ι → ℝ≥0}
  {B : ι → Ω → ℕ × (ℕ → ℝ)}

/-- Almost surely, the ranked atoms of the `ζ`-Poisson process are its points in another order, and
the points are positive and pairwise distinct. -/
theorem ae_exists_equiv_nthLargestAtom (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hB : iIndepFun B P)
    (hlaw : ∀ k, HasLaw (B k) (Po(r k).prod (Measure.infinitePi fun _ : ℕ => ν k)) P)
    (hμ : zetaPoissonMeasure ζ = Measure.sum fun k => (r k : ℝ≥0∞) • ν k) :
    ∀ᵐ ω ∂P, ∃ e : {q : ι × ℕ // q.2 < (B q.1 ω).1} ≃ ℕ,
      (∀ n, nthLargestAtom n (poissonCountingMeasure (fun k => (B k ω).1) fun k l => (B k ω).2 l) =
        ENNReal.ofReal ((B (e.symm n).1.1 ω).2 (e.symm n).1.2)) ∧
      (∀ q : {q : ι × ℕ // q.2 < (B q.1 ω).1}, 0 < (B q.1.1 ω).2 q.1.2) ∧
      Function.Injective fun q : {q : ι × ℕ // q.2 < (B q.1 ω).1} => (B q.1.1 ω).2 q.1.2 := by
  filter_upwards [ae_zetaPoissonBlocks hζ0 hζ1 hB hlaw measurable_id (by rw [Measure.map_id, hμ])]
    with ω ⟨_, hpos, hs, hinj⟩
  obtain ⟨e, he⟩ := exists_equiv_nthLargestAtom_poissonCountingMeasure (fun k => (B k ω).1)
    (fun k l => (B k ω).2 l) hpos hs hinj
  exact ⟨e, he, hpos, hinj⟩

/-- Almost surely, the ranked atoms of the `ζ`-Poisson process are pairwise distinct, positive and
finite. -/
theorem ae_injective_nthLargestAtom_pos_finite (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hB : iIndepFun B P)
    (hlaw : ∀ k, HasLaw (B k) (Po(r k).prod (Measure.infinitePi fun _ : ℕ => ν k)) P)
    (hμ : zetaPoissonMeasure ζ = Measure.sum fun k => (r k : ℝ≥0∞) • ν k) :
    ∀ᵐ ω ∂P, (Function.Injective fun n => nthLargestAtom n
        (poissonCountingMeasure (fun k => (B k ω).1) fun k l => (B k ω).2 l)) ∧
      ∀ n, nthLargestAtom n
          (poissonCountingMeasure (fun k => (B k ω).1) fun k l => (B k ω).2 l) ≠ 0 ∧
        nthLargestAtom n
          (poissonCountingMeasure (fun k => (B k ω).1) fun k l => (B k ω).2 l) ≠ ∞ := by
  filter_upwards [ae_exists_equiv_nthLargestAtom hζ0 hζ1 hB hlaw hμ] with ω ⟨e, he, hpos, hinj⟩
  simp only [he]
  exact ⟨fun n n' h => e.symm.injective
    (hinj ((ENNReal.ofReal_eq_ofReal_iff (hpos _).le (hpos _).le).1 h)),
    fun n => ⟨(ENNReal.ofReal_pos.2 (hpos _)).ne', ENNReal.ofReal_ne_top⟩⟩

end ProbabilityTheory
