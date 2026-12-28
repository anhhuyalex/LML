/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Combinatorics.MargulisRusso
import LeanMachineLearning.ForMathlib.Probability.Combinatorics.FriedgutKalai
import LeanMachineLearning.ForMathlib.Probability.JuntaApproximation

/-!
# Friedgut's junta theorem for families of sets

Let `S` be a family of subsets of a finite set `u`, and let `ℙ_p` be the law of the random subset of
`u` which contains each point independently with probability `p`. If the sum `A` of the influences
`ℙ_p (i is pivotal)` is small, then `S` is close to a family which depends on few points: for every
`k` there are a set `J` of at most `k` points and a family `S'` such that the event `s ∩ J ∈ S'`
differs from `S` with probability at most `2 A / log k`. For an increasing family, `A` is the
derivative of `ℙ_p(S)` in `p`, and `S'` can be chosen increasing. So a family without a sharp
threshold is almost determined by a bounded number of points.

The theorem holds for all families and all `p ∈ [0, 1]`, with constants independent of `p`.

## Main results

* `ProbabilityTheory.exists_setBernoulli_real_symmDiff_mul_log_le`: the junta theorem.
* `ProbabilityTheory.exists_setBernoulli_real_symmDiff_lt`: approximation up to an error `δ` by a
  family that depends on at most `exp (2 A / δ) + 1` points.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 8.13.
* E. Friedgut, *Boolean functions with low average sensitivity depend on few coordinates*,
  Combinatorica 18 (1998), 27–35.
-/

public section

open Finset MeasureTheory Set unitInterval
open scoped symmDiff

namespace ProbabilityTheory

variable {ι : Type*} [Countable ι]

/-- **Friedgut's junta theorem** (van Handel, Problem 8.13(d)): for every family `S` of subsets of
`u`, every `p` and every `k` there are a set `J` of at most `k` points and a family `S'` such that
`ℙ_p (s ∈ S and s ∩ J ∈ S' are not equivalent) log k ≤ 2 ∑ ℙ_p (i is pivotal)`. If `S` is
increasing, then `S'` is increasing. -/
theorem exists_setBernoulli_real_symmDiff_mul_log_le (u : Finset ι) (S : Set (Set ι)) (p : I)
    (k : ℕ) : ∃ J ⊆ u, #J ≤ k ∧ ∃ S' : Set (Set ι), (IsUpperSet S → IsUpperSet S') ∧
      setBer((u : Set ι), p).real (S ∆ {s | s ∩ J ∈ S'}) * Real.log k ≤
        2 * ∑ i ∈ u, setBer((u : Set ι), p).real (pivotalSet S i) := by
  classical
  obtain ⟨α, hα, hpα, hLS⟩ := exists_mul_entropy_sq_bernoulli_le_variance p
  set π : u → Measure Bool := fun _ => Ber(true, false, p)
  set A : Set (u → Bool) := {q | Subtype.val '' {j | q j = true} ∈ S} with hA
  obtain ⟨J, hJ, h⟩ := exists_card_le_mul_symmDiff_mul_log_le π hα.le (fun _ => hLS) A k
  set B : Set (u → Bool) := {x | 1 / 2 ≤
    ∫ y, A.indicator (fun _ => (1 : ℝ)) (Jᶜ.piecewise y x) ∂Measure.pi π} with hB
  refine ⟨J.map (Function.Embedding.subtype _), fun i hi => ?_, by simpa using hJ,
    {s | (fun j : u => decide ((j : ι) ∈ s)) ∈ B}, fun hS => ?_, ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
    exact j.property
  · have hAup : IsUpperSet A := fun q q' hq h => hS (image_mono fun j hj => hq j hj) h
    refine fun s t hst hs => hAup.half_le_integral_piecewise π Jᶜ (fun j => ?_) hs
    by_cases hj : (j : ι) ∈ s
    · simp [hj, hst hj]
    · simp [hj]
  have hB' (q : u → Bool) : (Subtype.val '' {j | q j = true}) ∩
      (J.map (Function.Embedding.subtype _) : Finset ι) ∈
        {s : Set ι | (fun j : u => decide ((j : ι) ∈ s)) ∈ B} ↔ q ∈ B := by
    refine iff_of_eq (dependsOn_half_le_integral_piecewise_compl π _ J fun j hj => ?_)
    have : j ∈ J := hj
    simp [this]
  have hprob : setBer((u : Set ι), p).real (S ∆ {s | s ∩ (J.map
      (Function.Embedding.subtype _) : Finset ι) ∈
        {s : Set ι | (fun j : u => decide ((j : ι) ∈ s)) ∈ B}}) = (Measure.pi π).real (A ∆ B) := by
    rw [setBernoulli_real_eq_integral_pi, ← integral_indicator_one (Set.toFinite _).measurableSet]
    refine integral_congr_ae (.of_forall fun q => ?_)
    have hq : Subtype.val '' {j | q j = true} ∈ S ∆ {s | s ∩ (J.map
        (Function.Embedding.subtype _) : Finset ι) ∈
          {s : Set ι | (fun j : u => decide ((j : ι) ∈ s)) ∈ B}} ↔ q ∈ A ∆ B :=
      or_congr (and_congr Iff.rfl (not_congr (hB' q))) (and_congr (hB' q) Iff.rfl)
    beta_reduce
    by_cases h : q ∈ A ∆ B
    · rw [Set.indicator_of_mem (hq.2 h), Set.indicator_of_mem h]
      rfl
    · rw [Set.indicator_of_notMem (mt hq.1 h), Set.indicator_of_notMem h]
  rw [hprob]
  simp only [π, hA, integral_variance_indicator_update] at h
  rw [← mul_sum, sum_coe_sort u fun i => setBer((u : Set ι), p).real (pivotalSet S i)] at h
  refine le_of_mul_le_mul_left ((mul_assoc _ _ _).symm.trans_le (h.trans ?_)) hα
  linear_combination 2 * mul_le_mul_of_nonneg_right hpα
    (sum_nonneg fun i (_ : i ∈ u) =>
      measureReal_nonneg (μ := setBer((u : Set ι), p)) (s := pivotalSet S i))

/-- **Families with a small total influence depend on few points** (van Handel,
Problem 8.13(e)): if the sum of the influences is at most `a`, then for every `δ > 0` there are a
set `J` of at most `exp (2 a / δ) + 1` points and a family `S'` such that `s ∈ S` and
`s ∩ J ∈ S'` are
equivalent up to an event of probability less than `δ`. For an increasing family, the sum of the
influences is the derivative of `ℙ_p(S)` in `p`. -/
theorem exists_setBernoulli_real_symmDiff_lt (u : Finset ι) (S : Set (Set ι)) (p : I)
    {a δ : ℝ} (ha : ∑ i ∈ u, setBer((u : Set ι), p).real (pivotalSet S i) ≤ a) (hδ : 0 < δ) :
    ∃ J ⊆ u, #J ≤ ⌊Real.exp (2 * a / δ)⌋₊ + 1 ∧ ∃ S' : Set (Set ι),
      (IsUpperSet S → IsUpperSet S') ∧
        setBer((u : Set ι), p).real (S ∆ {s | s ∩ J ∈ S'}) < δ := by
  obtain ⟨J, hJu, hJ, S', hS', h⟩ :=
    exists_setBernoulli_real_symmDiff_mul_log_le u S p (⌊Real.exp (2 * a / δ)⌋₊ + 1)
  refine ⟨J, hJu, hJ, S', hS', ?_⟩
  have hlog : 2 * a / δ < Real.log (⌊Real.exp (2 * a / δ)⌋₊ + 1 : ℕ) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    exact_mod_cast Nat.lt_floor_add_one (Real.exp (2 * a / δ))
  have ha0 : 0 ≤ a := (sum_nonneg fun i _ => measureReal_nonneg).trans ha
  rw [div_lt_iff₀' hδ] at hlog
  refine lt_of_mul_lt_mul_right ((h.trans ?_).trans_lt hlog)
    (Real.log_natCast_nonneg _)
  linarith

end ProbabilityTheory
