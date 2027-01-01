/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Combinatorics.MargulisRusso
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.CoordinateAverage
import LeanMachineLearning.ForMathlib.Probability.Combinatorics.FriedgutKalai
import LeanMachineLearning.ForMathlib.Probability.JuntaApproximation
import Mathlib.Analysis.Calculus.Deriv.MeanValue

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
* `IsUpperSet.exists_setBernoulli_real_symmDiff_lt_of_lt`: increasing families with a wide
  threshold.
* `ProbabilityTheory.exists_integral_indicator_sub_sq_mul_max_log_le`: approximation in mean square
  by a real function of the points with an influence of at least `ε`.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 8.13.
* E. Friedgut, *Boolean functions with low average sensitivity depend on few coordinates*,
  Combinatorica 18 (1998), 27–35.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 9.7 and Exercise 9.9.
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

/-- The mean square distance between the indicator of a family `S` and a function of the points of
`J`, as an integral over the cube. -/
private theorem integral_indicator_sub_inter_sq_eq {u : Finset ι} (p : I) (S : Set (Set ι))
    [DecidableEq u] (J : Finset u) [∀ (s : Set ι) (j : u), Decidable ((j : ι) ∈ s)]
    {π : u → Measure Bool} {f : (u → Bool) → ℝ}
    (hf : ∀ q, f q = S.indicator 1 (Subtype.val '' {j | q j = true}))
    (hπ : π = fun _ => Ber(true, false, p)) :
    ∫ s, (S.indicator 1 s - ∫ y, f (Jᶜ.piecewise y fun j : u => decide ((j : ι) ∈
      s ∩ (J.map (Function.Embedding.subtype _) : Finset ι))) ∂Measure.pi π) ^ 2
        ∂setBer((u : Set ι), p) =
      ∫ q, (f q - ∫ y, f (Jᶜ.piecewise y q) ∂Measure.pi π) ^ 2 ∂Measure.pi π := by
  rw [integral_setBernoulli, hπ]
  refine integral_congr_ae (.of_forall fun q => ?_)
  have h (s : Set ι) (hs : s = Subtype.val '' {j | q j = true} ∩
      (J.map (Function.Embedding.subtype _) : Finset ι)) (y : u → Bool) :
      Jᶜ.piecewise y (fun j : u => decide ((j : ι) ∈ s)) = Jᶜ.piecewise y q := by
    funext j
    by_cases hj : j ∈ J <;> simp [hj, hs]
  simp only [h _ rfl, hf q]

/-- **Approximation by a real function of few points** (Boucheron, Lugosi and Massart, Theorem 9.7,
for `p = 1 / 2`): let `A` be the sum of the influences of a family `S` and let `ε > 0`. There are a
set `J` of at most `A / ε` points and a function `g` such that the mean square distance between the
indicator of `S` and `g (s ∩ J)` is at most `A / max 1 (log (1 / (8 (p (1 - p))² ε)))`. For
`p = 1 / 2` the logarithm is `log (2 / ε)`. -/
theorem exists_integral_indicator_sub_sq_mul_max_log_le (u : Finset ι) (S : Set (Set ι)) (p : I)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ J ⊆ u, #J * ε ≤ ∑ i ∈ u, setBer((u : Set ι), p).real (pivotalSet S i) ∧
      ∃ g : Set ι → ℝ,
        (∫ s, (S.indicator 1 s - g (s ∩ J)) ^ 2 ∂setBer((u : Set ι), p)) *
          max 1 (Real.log (1 / (8 * (p * (1 - p)) ^ 2 * ε))) ≤
            ∑ i ∈ u, setBer((u : Set ι), p).real (pivotalSet S i) := by
  classical
  set π : u → Measure Bool := fun _ => Ber(true, false, p)
  set A : Set (u → Bool) := {q | Subtype.val '' {j | q j = true} ∈ S} with hA
  set w : ι → ℝ := fun i => setBer((u : Set ι), p).real (pivotalSet S i) with hw
  have hsum0 : 0 ≤ ∑ i ∈ u, w i := sum_nonneg fun i _ => measureReal_nonneg
  set J : Finset u := {i | ε ≤ w i} with hJ
  set f : (u → Bool) → ℝ := A.indicator fun _ => 1 with hf
  refine ⟨J.map (Function.Embedding.subtype _), fun i hi => ?_, ?_,
    fun s => ∫ y, f (Jᶜ.piecewise y fun j : u => decide ((j : ι) ∈ s)) ∂Measure.pi π, ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
    exact j.property
  · rw [card_map, ← nsmul_eq_mul, ← sum_coe_sort u w]
    exact (card_nsmul_le_sum _ _ _ fun i hi => (mem_filter.1 hi).2).trans
      (sum_le_univ_sum_of_nonneg fun i => measureReal_nonneg)
  -- the distance as an integral over the cube
  suffices h : (∫ q, (f q - ∫ y, f (Jᶜ.piecewise y q) ∂Measure.pi π) ^ 2 ∂Measure.pi π) *
      max 1 (Real.log (1 / (8 * (p * (1 - p)) ^ 2 * ε))) ≤ ∑ i ∈ u, w i by
    exact le_of_eq_of_le (congrArg (· * _) (integral_indicator_sub_inter_sq_eq p S J
      (fun _ => rfl) rfl)) h
  have hv : ∑ i, ∫ q, Var[fun t => f (Function.update q i t); π i] ∂Measure.pi π =
      p * (1 - p) * ∑ i ∈ u, w i := by
    simp only [π, hf, hA, integral_variance_indicator_update]
    rw [← mul_sum, sum_coe_sort u w]
  have hV0 : 0 ≤ ∫ q, (f q - ∫ y, f (Jᶜ.piecewise y q) ∂Measure.pi π) ^ 2 ∂Measure.pi π :=
    integral_nonneg fun q => sq_nonneg _
  have hP : ∫ q, (f q - ∫ y, f (Jᶜ.piecewise y q) ∂Measure.pi π) ^ 2 ∂Measure.pi π ≤
      p * (1 - p) * ∑ i ∈ u, w i := by
    refine (integral_sub_integral_piecewise_sq_le_sum π Jᶜ f).trans (hv.symm ▸ ?_)
    simp only [integral_sub_coordAverage_sq]
    exact sum_le_univ_sum_of_nonneg fun i => integral_nonneg fun q => variance_nonneg _ _
  have hp0 : 0 ≤ (p : ℝ) * (1 - p) := mul_nonneg p.property.1 (sub_nonneg.2 p.property.2)
  have hp1 : (p : ℝ) * (1 - p) ≤ 1 := by nlinarith [sq_nonneg ((p : ℝ) - 1 / 2)]
  rw [mul_max_of_nonneg _ _ hV0, mul_one]
  refine max_le (hP.trans (mul_le_of_le_one_left hsum0 hp1)) ?_
  rcases hp0.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul] at hP
    rw [le_antisymm hP hV0, zero_mul]
    exact hsum0
  obtain ⟨α, hα, hpα, hLS⟩ := exists_mul_entropy_sq_bernoulli_le_variance p
  have h := mul_integral_indicator_sub_sq_mul_log_inv_le π (α := 2 * (p * (1 - p)))
    (by positivity) (fun i g => (mul_le_mul_of_nonneg_right hpα
      ((π i).entropy_nonneg (.of_forall fun x => sq_nonneg (g x)) .of_finite .of_finite)).trans
        (hLS g)) A (s := Jᶜ) (ε := p * (1 - p) * ε) (by positivity) hv.le fun i hi => ?_
  · have h8 : 4 * (2 * ((p : ℝ) * (1 - p))) * (p * (1 - p) * ε) = 8 * (p * (1 - p)) ^ 2 * ε := by
      ring
    rw [h8, mul_assoc, mul_assoc] at h
    exact le_of_mul_le_mul_left (le_of_mul_le_mul_left h two_pos) h0
  · have hi' : w i < ε := by simpa [hJ] using hi
    simp only [π, hA, integral_variance_indicator_update]
    exact mul_le_mul_of_nonneg_left hi'.le h0.le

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

/-- **An increasing family with a wide threshold is close to a junta** (Boucheron, Lugosi and
Massart, last part of Exercise 9.9): for `p < q` and `δ > 0` there are a parameter `r` between `p`
and `q`, a set `J` whose number of points is bounded in terms of `δ` and of the slope
`(ℙ_q(S) - ℙ_p(S)) / (q - p)`, and an increasing family `S'` such that `s ∈ S` and `s ∩ J ∈ S'` are
equivalent at the parameter `r` up to an event of probability less than `δ`. -/
theorem _root_.IsUpperSet.exists_setBernoulli_real_symmDiff_lt_of_lt {S : Set (Set ι)}
    (hS : IsUpperSet S) (u : Finset ι) {p q : I} (hpq : p < q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r ∈ Set.Ioo p q, ∃ J ⊆ u, #J ≤ ⌊Real.exp (2 * ((setBer((u : Set ι), q).real S -
        setBer((u : Set ι), p).real S) / (q - p)) / δ)⌋₊ + 1 ∧
      ∃ S' : Set (Set ι), IsUpperSet S' ∧
        setBer((u : Set ι), r).real (symmDiff S {s | s ∩ J ∈ S'}) < δ := by
  have hpq' : (p : ℝ) < q := hpq
  obtain ⟨r, hr, h⟩ := exists_hasDerivAt_eq_slope
    (fun t ↦ setBer((u : Set ι), Set.projIcc 0 1 zero_le_one t).real S)
    (fun t ↦ ∑ i ∈ u, setBer((u : Set ι), Set.projIcc 0 1 zero_le_one t).real (pivotalSet S i))
    hpq' (fun t ht ↦ ((hS.hasDerivWithinAt_setBernoulli_real u
      ⟨t, p.property.1.trans ht.1, ht.2.trans q.property.2⟩).continuousWithinAt.mono
        (Set.Icc_subset_Icc p.property.1 q.property.2)))
    fun t ht ↦ by
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨p.property.1.trans ht.1.le, ht.2.le.trans q.property.2⟩
      rw [Set.projIcc_of_mem zero_le_one ht']
      exact (hS.hasDerivWithinAt_setBernoulli_real u ⟨t, ht'⟩).hasDerivAt
        (Icc_mem_nhds (p.property.1.trans_lt ht.1) (ht.2.trans_le q.property.2))
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := ⟨p.property.1.trans hr.1.le, hr.2.le.trans q.property.2⟩
  simp only [Set.projIcc_of_mem zero_le_one hr', Set.projIcc_val] at h
  obtain ⟨J, hJ, hJc, S', hS', hlt⟩ := exists_setBernoulli_real_symmDiff_lt u S ⟨r, hr'⟩ h.le hδ
  exact ⟨⟨r, hr'⟩, ⟨hr.1, hr.2⟩, J, hJ, hJc, S', hS' hS, hlt⟩

end ProbabilityTheory
