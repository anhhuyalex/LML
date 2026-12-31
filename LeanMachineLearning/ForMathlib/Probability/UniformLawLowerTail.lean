/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.UniformOn
import LeanMachineLearning.ForMathlib.Probability.SupremumBoundedDifferences
import LeanMachineLearning.ForMathlib.Probability.UniformLawLowerBound

/-!
# The empirical measure of a uniform law is far from the law

Let `z` be a sample of size `n` from the uniform law `ν` on a finite set with `N` points, where
`2 ≤ N ≤ n`. The mean of `max_s (νₙ s - ν s)` is at least `√(N / (40 n))`. The maximum changes by at
most `1 / n` if one sample point changes. So by McDiarmid's inequality it is at least half of this
bound with probability at least `1 - exp (-N / 80)`.

## Main results

* `ProbabilityTheory.one_sub_exp_le_measureReal_exists_le_frequency_sub`: the lower bound for the
  probability.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.9(d) for the
  bound of the mean, and Theorem 3.11.
-/

public section

open Finset MeasureTheory Real
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {Z : Type*} [Fintype Z] [MeasurableSpace Z] [DiscreteMeasurableSpace Z]

/-- The largest deviation `max_s (νₙ s - ν s)` has mean at least `√(N / (40 n))`. -/
private lemma sqrt_le_integral_iSup [Nontrivial Z] {n : ℕ} (hn : Fintype.card Z ≤ n) :
    √(Fintype.card Z / (40 * n)) ≤ ∫ z : Fin n → Z, ⨆ s : Finset Z,
      ((n : ℝ)⁻¹ * ∑ i, (s : Set Z).indicator 1 (z i) - (uniformOn (Set.univ : Set Z)).real s)
        ∂Measure.pi fun _ => uniformOn Set.univ := by
  classical
  set ν : Measure Z := uniformOn Set.univ
  set F : Set (Z → ℝ) := Set.range fun s : Finset Z => (s : Set Z).indicator 1 with hF
  have hS : FunctionClass.Shatters F 1 univ := by
    refine FunctionClass.shatters_iff.2 ⟨0, fun J _ => ⟨_, ⟨Jᶜ, rfl⟩, fun x hx => ?_,
      fun x _ hx => ?_⟩⟩
    · simp [hx]
    · simp [hx]
  have h := ofReal_mul_sqrt_le_expectedSup_uniformOn (ι := Fin n) zero_le_one hS (by simpa)
  have hcard : 0 < Fintype.card Z := Fintype.card_pos
  have h0 : 0 < √(Fintype.card Z / (40 * n) : ℝ) := by
    have : 0 < n := hcard.trans_le hn
    positivity
  rw [one_mul, Fintype.card_fin, expectedSup_def] at h
  refine (ENNReal.ofReal_le_ofReal_iff' .. |>.1 (h.trans (iSup₂_le fun G hG => iSup_le fun hGF =>
    ENNReal.ofReal_le_ofReal (integral_mono .of_finite .of_finite fun z => ?_)))).resolve_right
      h0.not_ge
  refine sup'_le _ _ fun f hf => ?_
  obtain ⟨s, rfl⟩ := hGF hf
  refine le_trans (le_of_eq ?_) (le_ciSup (Set.finite_range _).bddAbove s)
  rw [integral_indicator_one (Set.toFinite _).measurableSet]

/-- **The empirical frequencies of a uniform law** on `N` points deviate from the probabilities: for
a sample of size `n ≥ N ≥ 2`, with probability at least `1 - exp (-N / 80)` there is a set `s` whose
frequency is larger than its probability by at least `√(N / (40 n)) / 2`. -/
theorem one_sub_exp_le_measureReal_exists_le_frequency_sub [Nontrivial Z] {n : ℕ}
    (hn : Fintype.card Z ≤ n) :
    1 - exp (-(Fintype.card Z / 80)) ≤
      (Measure.pi fun _ : Fin n => uniformOn (Set.univ : Set Z)).real {z | ∃ s : Finset Z,
        √(Fintype.card Z / (40 * n)) / 2 ≤ (n : ℝ)⁻¹ * ∑ i, (s : Set Z).indicator 1 (z i) -
          (uniformOn (Set.univ : Set Z)).real s} := by
  set ν : Measure Z := uniformOn Set.univ
  set P := Measure.pi fun _ : Fin n => ν
  have hn0 : 0 < n := Fintype.card_pos.trans_le hn
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  set t := √(Fintype.card Z / (40 * n) : ℝ) / 2 with ht
  have hsub := (hasSubgaussianMGF_iSup_of_bounded_differences (fun _ : Fin n => ν)
    (F := fun (s : Finset Z) z => (n : ℝ)⁻¹ * ∑ i, (s : Set Z).indicator 1 (z i) - ν.real s)
    (c := fun _ => (n : ℝ)⁻¹) (fun _ => measurable_of_finite _) fun s i z z' h => by
      rw [sub_sub_sub_cancel_right, ← mul_sub, ← sum_sub_distrib]
      rw [sum_eq_single i (fun l _ hl => by rw [h l hl, sub_self]) (by simp), abs_mul,
        abs_of_pos (inv_pos.2 hn0')]
      refine mul_le_of_le_one_right (inv_pos.2 hn0').le ?_
      by_cases h1 : z i ∈ (s : Set Z) <;> by_cases h2 : z' i ∈ (s : Set Z) <;> simp [h1, h2]).neg
  have htail := hsub.measure_ge_le (ε := t) (by positivity)
  have hexp : exp (-t ^ 2 / (2 * (∑ _i : Fin n, (n : ℝ)⁻¹.toNNReal ^ 2 / 4 : ℝ≥0))) =
      exp (-(Fintype.card Z / 80)) := by
    congr 1
    have h1 : ((∑ _i : Fin n, (n : ℝ)⁻¹.toNNReal ^ 2 / 4 : ℝ≥0) : ℝ) = (n : ℝ)⁻¹ / 4 := by
      simp
      field_simp
    rw [h1, ht, div_pow, sq_sqrt (by positivity)]
    field_simp
    norm_num
  rw [hexp] at htail
  suffices h : P.real {z | ∃ s : Finset Z,
      t ≤ (n : ℝ)⁻¹ * ∑ i, (s : Set Z).indicator 1 (z i) - ν.real s}ᶜ ≤
        exp (-(Fintype.card Z / 80)) by
    rw [measureReal_compl (Set.toFinite _).measurableSet, probReal_univ] at h
    linarith
  refine le_trans (measureReal_mono fun z hz => ?_) htail
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_le] at hz
  have h1 := ciSup_le fun s => (hz s).le
  have h2 := sqrt_le_integral_iSup hn
  simp only [Set.mem_ofPred_eq, Pi.neg_apply]
  linarith

end ProbabilityTheory
