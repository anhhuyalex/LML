/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Combinatorics.MargulisRusso
import LeanMachineLearning.ForMathlib.Probability.Combinatorics.PivotalIsoperimetry
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IsoperimetricProfileBounds
import TauCeti.Probability.Distributions.SetBernoulli
public import TauCeti.Probability.Distributions.Gaussian.IsoperimetricProfile

/-!
# Increasing families with a small boundary have a sharp threshold

Let `S` be an increasing family of subsets of a finite set `u`, and let `ℙ_r(S)` be its probability
for the random subset that contains each element with probability `r`. If the boundary of `S` has a
small probability, then the total influence is large, so `ℙ_r(S)` grows fast with `r`. The boundary
consists of the sets in `S` that leave `S` when one of their elements is removed.

## Main results

* `IsUpperSet.mul_sub_le_setBernoulli_real_sub`: a lower bound for the total influence gives a lower
  bound for the growth of the probability.
* `IsUpperSet.exp_one_mul_sq_min_mul_sub_le`: the length of an interval in terms of the largest
  probability of the boundary on it.
* `IsUpperSet.exp_one_mul_sq_mul_log_mul_sub_le`: the same for an interval on which the probability
  stays between `ε` and `1 - ε`.
* `ProbabilityTheory.exists_isUpperSet_threshold_lt`: a bound with the smallest probability of the
  boundary for `r ∈ (1 / 2, 1 - ε)`, as in the book, is false.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 10.1.
-/

public section

open Finset MeasureTheory Set TauCeti.Probability unitInterval

namespace ProbabilityTheory

variable {ι : Type*} [Countable ι]

/-- If the total influence is at least `c` between `p` and `q`, then the probability of an
increasing family grows at least by `c (q - p)`. -/
theorem _root_.IsUpperSet.mul_sub_le_setBernoulli_real_sub {S : Set (Set ι)} (hS : IsUpperSet S)
    (u : Finset ι) {p q : I} (hpq : p ≤ q) {c : ℝ}
    (hc : ∀ r ∈ Icc p q, c ≤ ∑ i ∈ u, setBer((u : Set ι), r).real (pivotalSet S i)) :
    c * (q - p) ≤ setBer((u : Set ι), q).real S - setBer((u : Set ι), p).real S := by
  have hsub : Icc (p : ℝ) q ⊆ Icc 0 1 := Icc_subset_Icc p.property.1 q.property.2
  have hd (t : ℝ) (ht : t ∈ Icc (p : ℝ) q) : HasDerivWithinAt
      (fun t ↦ setBer((u : Set ι), projIcc 0 1 zero_le_one t).real S - c * t)
      (∑ i ∈ u, setBer((u : Set ι), projIcc 0 1 zero_le_one t).real (pivotalSet S i) - c)
      (Icc (p : ℝ) q) t := by
    rw [projIcc_of_mem zero_le_one (hsub ht)]
    exact ((hS.hasDerivWithinAt_setBernoulli_real u ⟨t, hsub ht⟩).mono hsub).sub
      (((hasDerivAt_id t).const_mul c).congr_deriv (mul_one c)).hasDerivWithinAt
  have h := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (p : ℝ) q)
    (fun t ht ↦ (hd t ht).continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).mono interior_subset) (fun t ht ↦ ?_)
    (left_mem_Icc.2 hpq) (right_mem_Icc.2 hpq) hpq
  · simp only [projIcc_val] at h
    linarith only [h]
  · have ht' := interior_subset ht
    rw [projIcc_of_mem zero_le_one (hsub ht')]
    exact sub_nonneg.2 (hc ⟨t, hsub ht'⟩ ⟨ht'.1, ht'.2⟩)

/-- **A small boundary gives a sharp threshold** (Boucheron, Lugosi and Massart, Exercise 10.1,
corrected). Let `β` bound the probability of the boundary for all `r` between `p` and `q`, and let
`m` be the smaller one of the values of the Gaussian isoperimetric function at `ℙ_p(S)` and
`ℙ_q(S)`. Then `e m² (q - p) ≤ 2 β (ℙ_q(S) - ℙ_p(S))`. -/
theorem _root_.IsUpperSet.exp_one_mul_sq_min_mul_sub_le {S : Set (Set ι)} (hS : IsUpperSet S)
    (u : Finset ι) {p q : I} (hpq : p ≤ q) {β : ℝ}
    (hβ : ∀ r ∈ Icc p q, setBer((u : Set ι), r).real {s | ∃ i ∈ s, s ∈ pivotalSet S i} ≤ β) :
    Real.exp 1 * min (gaussianIsoperimetricProfile (setBer((u : Set ι), p).real S))
        (gaussianIsoperimetricProfile (setBer((u : Set ι), q).real S)) ^ 2 * (q - p) ≤
      2 * β * (setBer((u : Set ι), q).real S - setBer((u : Set ι), p).real S) := by
  set m := min (gaussianIsoperimetricProfile (setBer((u : Set ι), p).real S))
    (gaussianIsoperimetricProfile (setBer((u : Set ι), q).real S)) with hm
  have hm0 : 0 ≤ m := le_min (gaussianIsoperimetricProfile_nonneg _)
    (gaussianIsoperimetricProfile_nonneg _)
  have hβ0 : 0 ≤ β := measureReal_nonneg.trans (hβ p (left_mem_Icc.2 hpq))
  have key (r : I) (hr : r ∈ Icc p q) :
      Real.exp 1 * m ^ 2 ≤ 2 * β * ∑ i ∈ u, setBer((u : Set ι), r).real (pivotalSet S i) := by
    have h1 : m ≤ gaussianIsoperimetricProfile (setBer((u : Set ι), r).real S) :=
      strictConcaveOn_gaussianIsoperimetricProfile.concaveOn.min_le_of_mem_Icc
        ⟨measureReal_nonneg, measureReal_le_one⟩ ⟨measureReal_nonneg, measureReal_le_one⟩
        ⟨hS.monotone_setBernoulli_real u hr.1, hS.monotone_setBernoulli_real u hr.2⟩
    have h2 : Real.exp 1 * (r * Real.log (1 / r)) ≤ 1 := by
      rcases r.property.1.eq_or_lt with h0 | h0
      · simp [← h0]
      · have h3 := Real.log_le_sub_one_of_pos (inv_pos.2 (mul_pos (Real.exp_pos 1) h0))
        rw [Real.log_inv, Real.log_mul (Real.exp_pos 1).ne' h0.ne', Real.log_exp] at h3
        rw [one_div, Real.log_inv]
        have h4 := mul_le_mul_of_nonneg_left h3 (mul_pos (Real.exp_pos 1) h0).le
        rw [mul_sub, mul_inv_cancel₀ (mul_pos (Real.exp_pos 1) h0).ne'] at h4
        linarith only [h4]
    have h5 := (pow_le_pow_left₀ hm0 h1 2).trans
      (sq_gaussianIsoperimetricProfile_setBernoulli_real_le u S r)
    set J := ∑ i ∈ u, setBer((u : Set ι), r).real (pivotalSet S i)
    set B := setBer((u : Set ι), r).real {s | ∃ i ∈ s, s ∈ pivotalSet S i}
    have hJ : 0 ≤ J := sum_nonneg fun i _ ↦ measureReal_nonneg
    have hB : 0 ≤ B := measureReal_nonneg
    calc Real.exp 1 * m ^ 2 ≤ Real.exp 1 * (2 * r * Real.log (1 / r) * B * J) := by gcongr
      _ = Real.exp 1 * (r * Real.log (1 / r)) * (2 * B * J) := by ring
      _ ≤ 1 * (2 * B * J) := by gcongr
      _ ≤ 2 * β * J := by rw [one_mul]; gcongr; exact hβ r hr
  rcases hβ0.eq_or_lt with rfl | hβ0
  · have h := key p (left_mem_Icc.2 hpq)
    simp only [mul_zero, zero_mul] at h ⊢
    exact mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.2 hpq)
  · have h := hS.mul_sub_le_setBernoulli_real_sub u hpq (c := Real.exp 1 * m ^ 2 / (2 * β))
      fun r hr ↦ (div_le_iff₀' (by positivity)).2 (key r hr)
    rwa [div_mul_eq_mul_div, div_le_iff₀' (by positivity)] at h

/-- **The length of the critical window** (Boucheron, Lugosi and Massart, Exercise 10.1, corrected).
If `ε ≤ ℙ_p(S)` and `ℙ_q(S) ≤ 1 - ε`, and `β` bounds the probability of the boundary between `p` and
`q`, then `e ε² log (1 / ε) (q - p) ≤ 4 β (ℙ_q(S) - ℙ_p(S))`. -/
theorem _root_.IsUpperSet.exp_one_mul_sq_mul_log_mul_sub_le {S : Set (Set ι)} (hS : IsUpperSet S)
    (u : Finset ι) {p q : I} (hpq : p ≤ q) {β ε : ℝ} (hε : 0 ≤ ε)
    (hp : ε ≤ setBer((u : Set ι), p).real S) (hq : setBer((u : Set ι), q).real S ≤ 1 - ε)
    (hβ : ∀ r ∈ Icc p q, setBer((u : Set ι), r).real {s | ∃ i ∈ s, s ∈ pivotalSet S i} ≤ β) :
    Real.exp 1 * (ε ^ 2 * Real.log (1 / ε)) * (q - p) ≤
      4 * β * (setBer((u : Set ι), q).real S - setBer((u : Set ι), p).real S) := by
  have hmono := hS.monotone_setBernoulli_real u hpq
  have hε1 : ε ≤ 1 / 2 := by linarith only [hp.trans (hmono.trans hq)]
  have hL : 0 ≤ Real.log (1 / ε) := by
    simpa using Real.log_nonpos hε (hε1.trans (by norm_num))
  have hprof (x : ℝ) (hx : x ∈ Icc ε (1 - ε)) :
      gaussianIsoperimetricProfile ε ≤ gaussianIsoperimetricProfile x := by
    have h := strictConcaveOn_gaussianIsoperimetricProfile.concaveOn.min_le_of_mem_Icc
      (x := ε) (y := 1 - ε) ⟨hε, by linarith only [hε1]⟩
      ⟨by linarith only [hε1], by linarith only [hε]⟩ hx
    rwa [gaussianIsoperimetricProfile_one_sub, min_self] at h
  have h1 := (mul_sqrt_le_gaussianIsoperimetricProfile hε hε1).trans
    (le_min (hprof _ ⟨hp, hmono.trans hq⟩) (hprof _ ⟨hp.trans hmono, hq⟩))
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
  have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Real.exp_pos 1).le)
    (sub_nonneg.2 (show (p : ℝ) ≤ q from hpq))
  linarith only [h3, hS.exp_one_mul_sq_min_mul_sub_le u hpq hβ]

/-- **Counterexample to the exercise in the book.** In Boucheron, Lugosi and Massart, Exercise 10.1,
the length of the interval between the parameters with `ℙ_p(S) = 1 / 2` and `ℙ_q(S) = 1 - ε` is
bounded by `log 2 (1 / 2 - ε) / (ε² log (1 / ε))` times the infimum over `r ∈ (1 / 2, 1 - ε)` of the
probability of the boundary. For `ε = 1 / 4` this is false for the family that contains only the
full set of 20 elements. There the probability of the boundary is `r ^ 20`. -/
theorem exists_isUpperSet_threshold_lt : ∃ (S : Set (Set (Fin 20))) (p q r : I), IsUpperSet S ∧
    setBer(((Finset.univ : Finset (Fin 20)) : Set (Fin 20)), p).real S = 1 / 2 ∧
    setBer(((Finset.univ : Finset (Fin 20)) : Set (Fin 20)), q).real S = 1 - 1 / 4 ∧
    (r : ℝ) ∈ Ioo (1 / 2 : ℝ) (1 - 1 / 4) ∧
    Real.log 2 * (1 / 2 - 1 / 4) / ((1 / 4) ^ 2 * Real.log (1 / (1 / 4))) *
      setBer(((Finset.univ : Finset (Fin 20)) : Set (Fin 20)), r).real
        {s | ∃ i ∈ s, s ∈ pivotalSet S i} < q - p := by
  set u : Finset (Fin 20) := Finset.univ
  set S : Set (Set (Fin 20)) := {s | (u : Set (Fin 20)) ⊆ s}
  have hS : IsUpperSet S := fun s t hst hs ↦ hs.trans hst
  have hP (r : I) : setBer((u : Set (Fin 20)), r).real S = r ^ 20 := by
    exact setBernoulli_real_setOf_subset r (Subset.refl (u : Set (Fin 20)))
  have hroot (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) : ∃ p : I, (p : ℝ) ^ 20 = a := by
    refine ⟨⟨a ^ (20 : ℝ)⁻¹, Real.rpow_nonneg ha.1 _,
      Real.rpow_le_one ha.1 ha.2 (by norm_num)⟩, ?_⟩
    simpa using Real.rpow_inv_natCast_pow ha.1 (n := 20) (by norm_num)
  obtain ⟨p, hp⟩ := hroot (1 / 2) (by norm_num)
  obtain ⟨q, hq⟩ := hroot (1 - 1 / 4) (by norm_num)
  refine ⟨S, p, q, ⟨5 / 8, by norm_num⟩, hS, (hP p).trans hp, (hP q).trans hq, by norm_num, ?_⟩
  have hB : setBer((u : Set (Fin 20)), ⟨5 / 8, by norm_num⟩).real
      {s | ∃ i ∈ s, s ∈ pivotalSet S i} ≤ (5 / 8) ^ 20 := by
    refine (measureReal_mono ?_).trans_eq (hP _)
    rintro s ⟨i, hi, hs⟩
    rw [hS.pivotalSet_eq, Set.mem_sdiff, Set.mem_ofPred_eq, insert_eq_of_mem hi] at hs
    exact hs.1
  have hlog : Real.log (1 / (1 / 4)) = 2 * Real.log 2 := by
    have h : (1 / (1 / 4) : ℝ) = 2 ^ 2 := by norm_num
    rw [h, Real.log_pow, Nat.cast_ofNat]
  have hl := Real.log_pos one_lt_two
  have hgap : 1 / 4 ≤ 20 * ((q : ℝ) - p) := by
    have h1 := abs_pow_sub_pow_le (q : ℝ) p 20
    rw [hp, hq, abs_of_nonneg q.property.1, abs_of_nonneg p.property.1] at h1
    have h2 : max (q : ℝ) p ^ (20 - 1) ≤ 1 :=
      pow_le_one₀ (le_max_of_le_left q.property.1) (max_le q.property.2 p.property.2)
    have h3 : (p : ℝ) ≤ q := by
      refine (pow_le_pow_iff_left₀ p.property.1 q.property.1 (n := 20) (by norm_num)).1 ?_
      rw [hp, hq]
      norm_num
    rw [abs_of_nonneg (sub_nonneg.2 h3)] at h1
    have h4 : 0 ≤ ((q : ℝ) - p) * (20 : ℕ) := mul_nonneg (sub_nonneg.2 h3) (Nat.cast_nonneg _)
    have h5 := (le_abs_self _).trans (h1.trans (mul_le_of_le_one_right h4 h2))
    norm_num at h5
    linarith only [h5]
  have h2 : Real.log 2 * (1 / 2 - 1 / 4) / ((1 / 4) ^ 2 * (2 * Real.log 2)) = 2 := by
    field_simp
    norm_num
  rw [hlog, h2]
  calc _ ≤ 2 * (5 / 8 : ℝ) ^ 20 := by gcongr
    _ < q - p := by norm_num at hgap ⊢; linarith

end ProbabilityTheory
