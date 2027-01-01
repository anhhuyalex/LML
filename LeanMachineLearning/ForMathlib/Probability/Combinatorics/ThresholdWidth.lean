/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Combinatorics.MargulisRusso
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ArcsinSqrt
import LeanMachineLearning.ForMathlib.Probability.Combinatorics.MonotoneInfluence
import LeanMachineLearning.ForMathlib.Probability.Distributions.SetBernoulli

/-!
# How fast the probability of a family of sets can change

Let `ℙ_p` be the law of the random subset of a set `u` of `n` points which contains each point
independently with probability `p`, and let `S` be any family of sets. Two results bound the change
of `ℙ_p(S)` with `p`.

* The derivative `D` of `ℙ_p(S)` satisfies `p (1 - p) D² ≤ n ℙ_p(S) (1 - ℙ_p(S))`. So
  `arcsin √ℙ_p(S)` changes by at most `√n` times the change of `arcsin √p`, and a threshold has at
  least the width `1 / √n`.
* The ratio of the probabilities of a set at two parameters is a monotone function of its size. So
  the argument of Neyman and Pearson shows that the families of all sets with more than `k` points
  grow fastest.

Neither result needs that `S` is increasing.

## Main results

* `ProbabilityTheory.abs_arcsin_sqrt_setBernoulli_sub_le`: the arcsine bound.
* `ProbabilityTheory.le_sqrt_card_mul_sub_of_le_half`,
  `ProbabilityTheory.sqrt_two_div_six_le_sqrt_card_mul_sub`: the width of a threshold.
* `ProbabilityTheory.setBernoulli_real_le_of_le_threshold`: threshold families grow fastest.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercises 9.7 and 9.10.
-/

public section

open Finset MeasureTheory ProbabilityTheory unitInterval
open Real (arcsin)

variable {ι : Type*} [Countable ι]

/-- If a family has probability zero at one interior parameter, then at every parameter. -/
private theorem setBernoulli_real_eq_zero_of_eq_zero {S : Set (Set ι)} {u : Finset ι} {p : I}
    (hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (h : setBer((u : Set ι), p).real S = 0) (q : I) :
    setBer((u : Set ι), q).real S = 0 := by
  classical
  rw [setBernoulli_real_eq_sum_powerset] at h ⊢
  have hw (t : Finset ι) : 0 < (p : ℝ) ^ #t * (1 - p) ^ (#u - #t) :=
    mul_pos (pow_pos hp.1 _) (pow_pos (sub_pos.2 hp.2) _)
  have h1 := (sum_eq_zero_iff_of_nonneg fun t _ ↦ (hw t).le).1 h
  exact sum_eq_zero fun t ht ↦ absurd (h1 t ht) (hw t).ne'

/-- A family has probability `0` or `1` at all parameters, or at no interior parameter. -/
private theorem setBernoulli_real_eq_or_forall_mem_Ioo (S : Set (Set ι)) (u : Finset ι) :
    (∃ c, ∀ r : I, setBer((u : Set ι), r).real S = c) ∨
      ∀ r : I, (r : ℝ) ∈ Set.Ioo (0 : ℝ) 1 → setBer((u : Set ι), r).real S ∈ Set.Ioo (0 : ℝ) 1 := by
  have hcompl (s : I) : setBer((u : Set ι), s).real Sᶜ = 1 - setBer((u : Set ι), s).real S := by
    rw [Set.compl_eq_univ_sdiff, setBernoulli_real_sdiff u (Set.subset_univ S), probReal_univ]
  refine or_iff_not_imp_right.2 fun h ↦ ?_
  push Not at h
  obtain ⟨r, hr, h⟩ := h
  rcases eq_or_ne (setBer((u : Set ι), r).real S) 0 with h0 | h0
  · exact ⟨0, setBernoulli_real_eq_zero_of_eq_zero hr h0⟩
  · refine ⟨1, fun s ↦ ?_⟩
    have h1 : setBer((u : Set ι), r).real S = 1 := by
      by_contra h1
      exact h ⟨measureReal_nonneg.lt_of_ne h0.symm, measureReal_le_one.lt_of_ne h1⟩
    have := setBernoulli_real_eq_zero_of_eq_zero hr ((hcompl r).trans (by rw [h1, sub_self])) s
    linarith [hcompl s]

/-- The derivative of `arcsin √ℙ_t(S)` at an interior parameter. -/
private theorem exists_hasDerivAt_arcsin_sqrt_setBernoulli {S : Set (Set ι)} {u : Finset ι} {t : I}
    (ht : (t : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (hS : setBer((u : Set ι), t).real S ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ D, HasDerivAt (fun s ↦ arcsin √(setBer((u : Set ι),
        Set.projIcc 0 1 zero_le_one s).real S)) D t ∧
      |D| ≤ √(#u) * (1 / (2 * √(t * (1 - t)))) := by
  have h1 := (hasDerivWithinAt_setBernoulli_real u S t).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have h2 := mul_sq_sum_setBernoulli_real_insert_sub_le S u t
  have h3 := Real.hasDerivAt_arcsin_sqrt hS
  rw [← Set.projIcc_val zero_le_one t] at h3
  have h7 := h3.comp (t : ℝ) h1
  rw [Set.projIcc_val] at h7
  refine ⟨_, h7, ?_⟩
  generalize ∑ i ∈ u, (setBer((u : Set ι), t).real {s | insert i s ∈ S} -
      setBer((u : Set ι), t).real {s | s \ {i} ∈ S}) = D at h2
  have hg : 0 < setBer((u : Set ι), t).real S * (1 - setBer((u : Set ι), t).real S) :=
    mul_pos hS.1 (sub_pos.2 hS.2)
  have ht0 : 0 < (t : ℝ) * (1 - t) := mul_pos ht.1 (sub_pos.2 ht.2)
  have h4 : √(t * (1 - t)) * |D| ≤
      √(#u) * √(setBer((u : Set ι), t).real S * (1 - setBer((u : Set ι), t).real S)) := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul ht0.le, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact Real.sqrt_le_sqrt h2
  have h5 := Real.sqrt_pos.2 hg
  have h6 := Real.sqrt_pos.2 ht0
  rw [abs_mul, abs_of_pos (by positivity)]
  simp only [div_mul_eq_mul_div, one_mul, ← mul_div_assoc, mul_one]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- **The arcsine bound for the probability of a family of sets**: for every family `S` of subsets
of a set with `n` points, `arcsin √ℙ_p(S)` changes by at most `√n` times the change of `arcsin √p`.
For `n = 1` and `S = {s | i ∈ s}` there is equality. -/
theorem ProbabilityTheory.abs_arcsin_sqrt_setBernoulli_sub_le (S : Set (Set ι)) (u : Finset ι)
    {p q : I} (hpq : p ≤ q) :
    |arcsin √(setBer((u : Set ι), q).real S) - arcsin √(setBer((u : Set ι), p).real S)| ≤
      √(#u) * (arcsin √q - arcsin √p) := by
  rcases setBernoulli_real_eq_or_forall_mem_Ioo S u with ⟨c, hc⟩ | hS
  · simp only [hc, sub_self, abs_zero]
    exact mul_nonneg (Real.sqrt_nonneg _)
      (sub_nonneg.2 (Real.monotone_arcsin (Real.sqrt_le_sqrt hpq)))
  set G : ℝ → ℝ := fun t ↦ setBer((u : Set ι), Set.projIcc 0 1 zero_le_one t).real S
  have hGc : ContinuousOn G (Set.Icc 0 1) := fun t ht ↦
    (hasDerivWithinAt_setBernoulli_real u S ⟨t, ht⟩).continuousWithinAt
  have hasin : Continuous fun t ↦ arcsin √t := Real.continuous_arcsin.comp Real.continuous_sqrt
  have hm (a : ℝ) (ha : |a| = 1) :
      MonotoneOn (fun t ↦ √(#u) * arcsin √t + a * arcsin √(G t)) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ((hasin.const_mul _).continuousOn.add
      ((hasin.comp_continuousOn hGc).const_mul a)) (fun t ht ↦ ?_) fun t ht ↦ ?_ <;>
      rw [interior_Icc] at ht <;>
      obtain ⟨D, hD, hle⟩ := exists_hasDerivAt_arcsin_sqrt_setBernoulli
        (t := ⟨t, ht.1.le, ht.2.le⟩) ht (hS _ ht) <;>
      have h := ((Real.hasDerivAt_arcsin_sqrt ht).const_mul √(#u)).fun_add (hD.const_mul a)
    · exact h.differentiableAt.differentiableWithinAt
    · refine (?_ : (0 : ℝ) ≤ _).trans_eq h.deriv.symm
      have h1 : |a * D| ≤ √(#u) * (1 / (2 * √(t * (1 - t)))) := by
        rw [abs_mul, ha, one_mul]
        exact hle
      linarith [(abs_le.1 h1).1]
  have h1 := hm 1 (by simp) p.property q.property hpq
  have h2 := hm (-1) (by simp) p.property q.property hpq
  simp only [G, Set.projIcc_val] at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- **Thresholds are not sharper than `1 / √n`** (Boucheron, Lugosi and Massart, Exercise 9.10,
there for increasing families): if the probability of a family of subsets of a set with `n` points
changes between `p ≤ 1 / 2` and `q ≥ 1 / 2` by a fixed amount, then `q - p` is at least of the order
`1 / √n`. -/
theorem ProbabilityTheory.le_sqrt_card_mul_sub_of_le_half (S : Set (Set ι)) (u : Finset ι)
    {p q : I} (hp : (p : ℝ) ≤ 1 / 2) (hq : 1 / 2 ≤ (q : ℝ)) :
    √2 / Real.pi * |arcsin √(setBer((u : Set ι), q).real S) -
      arcsin √(setBer((u : Set ι), p).real S)| ≤ √(#u) * (q - p) := by
  have hpq : p ≤ q := Subtype.coe_le_coe.1 (hp.trans hq)
  have h := abs_arcsin_sqrt_setBernoulli_sub_le S u hpq
  have h4 := Real.sqrt_two_div_pi_mul_arcsin_sqrt_sub_le p.property.1 hp hq q.property.2
  calc _ ≤ √2 / Real.pi * (√(#u) * (arcsin √q - arcsin √p)) := by gcongr
    _ = √(#u) * (√2 / Real.pi * (arcsin √q - arcsin √p)) := by ring
    _ ≤ _ := by gcongr

/-- **The width of a threshold around `1 / 2`** (Boucheron, Lugosi and Massart, Exercise 9.10): if
the probability of a family is at most `1 / 4` at `p ≤ 1 / 2` and at least `3 / 4` at `q ≥ 1 / 2`,
then `√n (q - p) ≥ √2 / 6`. -/
theorem ProbabilityTheory.sqrt_two_div_six_le_sqrt_card_mul_sub (S : Set (Set ι)) (u : Finset ι)
    {p q : I} (hp : (p : ℝ) ≤ 1 / 2) (hq : 1 / 2 ≤ (q : ℝ))
    (hSp : setBer((u : Set ι), p).real S ≤ 1 / 4) (hSq : 3 / 4 ≤ setBer((u : Set ι), q).real S) :
    √2 / 6 ≤ √(#u) * (q - p) := by
  have h1 : arcsin √(1 / 4) = Real.pi / 6 := by
    rw [Real.arcsin_eq_iff_eq_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      Real.sin_pi_div_six, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
    norm_num
  have h2 : arcsin √(3 / 4) = Real.pi / 3 := by
    rw [Real.arcsin_eq_iff_eq_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      Real.sin_pi_div_three, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
    linarith [Real.mul_self_sqrt (zero_le_three (α := ℝ))]
  have h3 := Real.monotone_arcsin (Real.sqrt_le_sqrt hSp)
  have h4 := Real.monotone_arcsin (Real.sqrt_le_sqrt hSq)
  refine le_trans ?_ (le_sqrt_card_mul_sub_of_le_half S u hp hq)
  calc √2 / 6 = √2 / Real.pi * (Real.pi / 6) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_trans (by linarith) (le_abs_self _)) (by positivity)

/-- The ratio of the weights of a set at two parameters is nondecreasing in the number of points. -/
private theorem weight_mul_weight_le {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1)
    {m m' n : ℕ} (hm : m ≤ m') (hm' : m' ≤ n) :
    q ^ m * (1 - q) ^ (n - m) * (p ^ m' * (1 - p) ^ (n - m')) ≤
      p ^ m * (1 - p) ^ (n - m) * (q ^ m' * (1 - q) ^ (n - m')) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hm'
  have h1 : m + a + b - m = a + b := by omega
  have h2 : m + a + b - (m + a) = b := by omega
  have hq0 : 0 ≤ q := hp0.trans hpq
  have h3 : (1 - q) * p ≤ (1 - p) * q := by linarith
  have h4 := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 hq1) hp0) h3 a
  have hq1' : 0 ≤ 1 - q := by linarith
  have hp1' : 0 ≤ 1 - p := by linarith
  rw [h1, h2]
  generalize 1 - q = r at *
  generalize 1 - p = s at *
  calc _ = (q * p) ^ m * (r * s) ^ b * (r * p) ^ a := by ring
    _ ≤ (q * p) ^ m * (r * s) ^ b * (s * q) ^ a :=
      mul_le_mul_of_nonneg_left h4 (mul_nonneg (pow_nonneg (mul_nonneg hq0 hp0) _)
        (pow_nonneg (mul_nonneg hq1' hp1') _))
    _ = _ := by ring

/-- **Threshold families grow fastest** (Boucheron, Lugosi and Massart, Exercise 9.7, there for
increasing `S`): if at the parameter `p > 0` the family of the sets with more than `k` points is at
least as probable as `S`, then this holds at every larger parameter. -/
theorem ProbabilityTheory.setBernoulli_real_le_of_le_threshold (S : Set (Set ι)) (u : Finset ι)
    {p q : I} (hp : 0 < p) (hpq : p ≤ q) {k : ℕ}
    (h : setBer((u : Set ι), p).real S ≤ setBer((u : Set ι), p).real {s | (k : ℕ∞) < s.encard}) :
    setBer((u : Set ι), q).real S ≤ setBer((u : Set ι), q).real {s | (k : ℕ∞) < s.encard} := by
  classical
  rcases eq_or_lt_of_le (unitInterval.le_one' (t := p)) with rfl | hp1
  · rwa [le_antisymm unitInterval.le_one' hpq]
  have hp0 : (0 : ℝ) < p := hp
  have hp1 : (p : ℝ) < 1 := hp1
  set w : I → Finset ι → ℝ := fun r t ↦ (r : ℝ) ^ #t * (1 - r) ^ (#u - #t) with hw
  have hsum (r : I) (T : Set (Set ι)) : setBer((u : Set ι), r).real T =
      ∑ t ∈ u.powerset, if (t : Set ι) ∈ T then w r t else 0 := by
    rw [setBernoulli_real_eq_sum_powerset, sum_filter]
  set m := min k #u
  set a : ℝ := (p : ℝ) ^ m * (1 - p) ^ (#u - m)
  set b : ℝ := (q : ℝ) ^ m * (1 - q) ^ (#u - m)
  have ha : 0 < a := mul_pos (pow_pos hp0 _) (pow_pos (sub_pos.2 hp1) _)
  have hb : 0 ≤ b := mul_nonneg (pow_nonneg q.property.1 _)
    (pow_nonneg (sub_nonneg.2 q.property.2) _)
  have key : a * (setBer((u : Set ι), q).real S - setBer((u : Set ι), q).real
        {s | (k : ℕ∞) < s.encard}) ≤
      b * (setBer((u : Set ι), p).real S - setBer((u : Set ι), p).real
        {s | (k : ℕ∞) < s.encard}) := by
    simp only [hsum, ← sum_sub_distrib, mul_sum]
    refine sum_le_sum fun t ht ↦ ?_
    have htu : #t ≤ #u := card_le_card (mem_powerset.1 ht)
    have hmem : (t : Set ι) ∈ {s : Set ι | (k : ℕ∞) < s.encard} ↔ k < #t := by simp
    simp only [hmem]
    split_ifs with h1 h2 h2
    · simp
    · have := weight_mul_weight_le p.property.1 (Subtype.coe_le_coe.2 hpq) q.property.2
        (le_min (not_lt.1 h2) htu) (min_le_right k #u)
      simp only [hw, sub_zero]
      linarith
    · have := weight_mul_weight_le p.property.1 (Subtype.coe_le_coe.2 hpq) q.property.2
        ((min_le_left k #u).trans h2.le) htu
      simp only [hw, zero_sub]
      linarith
    · simp
  have h2 := key.trans (mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.2 h))
  exact sub_nonpos.1 (nonpos_of_mul_nonpos_right h2 ha)
