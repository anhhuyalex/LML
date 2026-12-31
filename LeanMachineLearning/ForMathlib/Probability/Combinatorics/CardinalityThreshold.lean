/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.SetBernoulli
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import LeanMachineLearning.ForMathlib.Probability.Distributions.Binomial
import LeanMachineLearning.ForMathlib.Probability.Distributions.SetBernoulli
import TauCeti.Probability.Distributions.Binomial.Complement
import TauCeti.Probability.Distributions.SetBernoulli

/-!
# Among all families of sets, the sets with many elements have the sharpest transition

Let `ℙ_p` be the law of the random subset of a finite set `u` which contains each point
independently with probability `p`. For a family `S` of sets consider the function `p ↦ ℙ_p(S)`.
If `T` is the family of the sets with at least `k` elements, the ratio of the weights of a set for
two parameters `p ≤ q` is a nondecreasing function of its number of elements. Therefore `T` is
optimal in the sense of Neyman and Pearson: if `ℙ_p(S) ≤ ℙ_p(T)` at one parameter `p`, then
`ℙ_q(S) ≤ ℙ_q(T)` for all `q ≥ p`, and conversely below. This is Tau Ceti's comparison for families
with a monotone likelihood ratio,
`TauCeti.integral_le_integral_thresholdTest_of_monotone_likelihood_ratio`; the short direct proof
for finite sums includes the end points of the parameter interval.

If `u` has an odd number of points and `k` is the number of a majority, then `ℙ_{1/2}(T) = 1/2`. So
the majority vote has the sharpest transition of all families with probability `1/2` at `p = 1/2`.
These need not be increasing.

## Main results

* `ProbabilityTheory.setBernoulli_real_le_setOf_le_encard`,
  `ProbabilityTheory.setBernoulli_real_setOf_le_encard_le`: the comparison above and below the
  parameter at which the two probabilities are ordered.
* `ProbabilityTheory.setBernoulli_half_real_setOf_lt_encard`: a majority has probability `1/2`.
* `ProbabilityTheory.setBernoulli_real_le_majority`,
  `ProbabilityTheory.majority_le_setBernoulli_real`: the majority vote is the sharpest.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 8.2(a).
-/

public section

open Finset MeasureTheory unitInterval

namespace ProbabilityTheory

variable {ι : Type*} [Countable ι]

omit [Countable ι] in
/-- **The Neyman–Pearson comparison** for a weight whose density is a nondecreasing function of
the number of elements. -/
private theorem mul_sum_sub_sum_le (A : Finset (Finset ι)) {w : Finset ι → ℝ} (hw : ∀ t, 0 ≤ w t)
    {ρ : ℕ → ℝ} (hρ : Monotone ρ) (k : ℕ) (P : Finset ι → Prop) [DecidablePred P] :
    ρ k * (∑ t ∈ A with k ≤ #t, w t - ∑ t ∈ A with P t, w t) ≤
      ∑ t ∈ A with k ≤ #t, w t * ρ #t - ∑ t ∈ A with P t, w t * ρ #t := by
  simp only [sum_filter, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun t _ => ?_
  by_cases h1 : k ≤ #t <;> by_cases h2 : P t <;> simp only [h1, h2, ite_true, ite_false, sub_self,
    mul_zero, sub_zero, zero_sub, mul_neg, neg_le_neg_iff, le_refl]
  · exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left (hρ h1) (hw t))
  · exact (mul_le_mul_of_nonneg_left (hρ (not_le.1 h1).le) (hw t)).trans_eq (mul_comm _ _)

/-- The change of the parameter from `p ∈ (0, 1)` to `q` multiplies the weight of a set `t` by a
function of its number of elements. -/
private theorem setBernoulli_real_eq_sum_mul (u : Finset ι) (S : Set (Set ι)) [DecidablePred
    fun t : Finset ι => (t : Set ι) ∈ S] {p : I} (hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (q : I) :
    setBer((u : Set ι), q).real S =
      ∑ t ∈ u.powerset.filter fun t : Finset ι => (t : Set ι) ∈ S,
        (p : ℝ) ^ #t * (1 - p) ^ (#u - #t) *
          (((q : ℝ) / p) ^ #t * ((1 - q) / (1 - p) : ℝ) ^ (#u - #t)) := by
  rw [setBernoulli_real_eq_sum_powerset]
  refine sum_congr (by congr!) fun t _ => ?_
  have h1 : (p : ℝ) ^ #t ≠ 0 := pow_ne_zero _ hp.1.ne'
  have h2 : (1 - p : ℝ) ^ (#u - #t) ≠ 0 := pow_ne_zero _ (sub_pos.2 hp.2).ne'
  rw [div_pow, div_pow]
  field_simp

omit [Countable ι] in
/-- The events of the sets with at least `k` elements, for finite sets. -/
private theorem coe_mem_setOf_le_encard (k : ℕ) (t : Finset ι) :
    (t : Set ι) ∈ {s : Set ι | (k : ℕ∞) ≤ s.encard} ↔ k ≤ #t := by
  rw [Set.mem_ofPred_eq, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]

/-- **The sets with at least `k` elements have the sharpest transition**, above the parameter of
comparison: if `ℙ_p(S) ≤ ℙ_p(at least k elements)` for one `p > 0`, then the same holds for every
`q ≥ p`. The family `S` is arbitrary. -/
theorem setBernoulli_real_le_setOf_le_encard (u : Finset ι) {S : Set (Set ι)} {k : ℕ} {p q : I}
    (hp : 0 < p) (hpq : p ≤ q)
    (h : setBer((u : Set ι), p).real S ≤ setBer((u : Set ι), p).real {s | (k : ℕ∞) ≤ s.encard}) :
    setBer((u : Set ι), q).real S ≤ setBer((u : Set ι), q).real {s | (k : ℕ∞) ≤ s.encard} := by
  classical
  rcases p.property.2.eq_or_lt with hp1 | hp1
  · rwa [show q = p from le_antisymm (Subtype.coe_le_coe.1 (q.property.2.trans_eq hp1.symm)) hpq]
  have hp0 : (0 : ℝ) < p := hp
  have hqp : (p : ℝ) ≤ q := hpq
  have h1p : (0 : ℝ) < 1 - p := sub_pos.2 hp1
  have h1q : (0 : ℝ) ≤ 1 - q := sub_nonneg.2 q.property.2
  have hρ : Monotone fun a : ℕ => ((q : ℝ) / p) ^ a * ((1 - q) / (1 - p) : ℝ) ^ (#u - a) :=
    fun a b hab => mul_le_mul (pow_le_pow_right₀ ((one_le_div hp0).2 hqp) hab)
      (pow_le_pow_of_le_one (div_nonneg h1q h1p.le) ((div_le_one h1p).2 (by linarith)) (by omega))
      (pow_nonneg (div_nonneg h1q h1p.le) _)
      (pow_nonneg (div_nonneg q.property.1 hp0.le) _)
  have hw (x : I) (t : Finset ι) : 0 ≤ (x : ℝ) ^ #t * (1 - x) ^ (#u - #t) :=
    mul_nonneg (pow_nonneg x.property.1 _) (pow_nonneg (sub_nonneg.2 x.property.2) _)
  have key := mul_sum_sub_sum_le u.powerset (w := fun t => (p : ℝ) ^ #t * (1 - p) ^ (#u - #t))
    (hw p) hρ k fun t => (t : Set ι) ∈ S
  rw [setBernoulli_real_eq_sum_powerset, setBernoulli_real_eq_sum_powerset] at h
  rw [setBernoulli_real_eq_sum_mul u _ ⟨hp0, hp1⟩ q, setBernoulli_real_eq_sum_mul u _ ⟨hp0, hp1⟩ q]
  simp only [coe_mem_setOf_le_encard] at h ⊢
  refine sub_nonneg.1 ((mul_nonneg ?_ (sub_nonneg.2 h)).trans key)
  exact mul_nonneg (pow_nonneg (div_nonneg q.property.1 hp0.le) _)
    (pow_nonneg (div_nonneg h1q h1p.le) _)

/-- **The sets with at least `k` elements have the sharpest transition**, below the parameter of
comparison: if `ℙ_q(at least k elements) ≤ ℙ_q(S)` for one `q < 1`, then the same holds for every
`p ≤ q`. The family `S` is arbitrary. -/
theorem setBernoulli_real_setOf_le_encard_le (u : Finset ι) {S : Set (Set ι)} {k : ℕ} {p q : I}
    (hq : q < 1) (hpq : p ≤ q)
    (h : setBer((u : Set ι), q).real {s | (k : ℕ∞) ≤ s.encard} ≤ setBer((u : Set ι), q).real S) :
    setBer((u : Set ι), p).real {s | (k : ℕ∞) ≤ s.encard} ≤ setBer((u : Set ι), p).real S := by
  classical
  rcases q.property.1.eq_or_lt with hq0 | hq0
  · rwa [show p = q from le_antisymm hpq (Subtype.coe_le_coe.1 (hq0.symm.trans_le p.property.1))]
  have hq1 : (q : ℝ) < 1 := hq
  have hqp : (p : ℝ) ≤ q := hpq
  have hp0 : (0 : ℝ) ≤ p := p.property.1
  have h1q : (0 : ℝ) < 1 - q := sub_pos.2 hq1
  have hρ : Antitone fun a : ℕ => ((p : ℝ) / q) ^ a * ((1 - p) / (1 - q) : ℝ) ^ (#u - a) :=
    fun a b hab => mul_le_mul
      (pow_le_pow_of_le_one (div_nonneg hp0 hq0.le) ((div_le_one hq0).2 hqp) hab)
      (pow_le_pow_right₀ ((one_le_div h1q).2 (by linarith)) (by omega))
      (pow_nonneg (div_nonneg (by linarith) h1q.le) _) (by positivity)
  have key := mul_sum_sub_sum_le u.powerset (w := fun t => (q : ℝ) ^ #t * (1 - q) ^ (#u - #t))
    (fun t => by positivity) hρ.neg k fun t => (t : Set ι) ∈ S
  simp only [mul_neg, sum_neg_distrib, neg_mul] at key
  have hρ0 : (0 : ℝ) ≤ ((p : ℝ) / q) ^ k * ((1 - p) / (1 - q) : ℝ) ^ (#u - k) :=
    mul_nonneg (by positivity) (pow_nonneg (div_nonneg (by linarith) h1q.le) _)
  rw [setBernoulli_real_eq_sum_powerset, setBernoulli_real_eq_sum_powerset] at h
  rw [setBernoulli_real_eq_sum_mul u _ ⟨hq0, hq1⟩ p, setBernoulli_real_eq_sum_mul u _ ⟨hq0, hq1⟩ p]
  simp only [coe_mem_setOf_le_encard] at h ⊢
  have h' := mul_nonneg hρ0 (sub_nonneg.2 h)
  linear_combination key + h'

omit [Countable ι] in
private theorem setOf_succ_le_encard (m : ℕ) :
    {s : Set ι | ((m + 1 : ℕ) : ℕ∞) ≤ s.encard} = {s | (m : ℕ∞) < s.encard} := by
  ext s
  simp only [Set.mem_ofPred_eq, Nat.cast_add, Nat.cast_one]
  exact ENat.add_one_le_iff (ENat.natCast_ne_top m)

/-- **A strict majority of an odd number of fair votes has probability `1/2`.** -/
theorem setBernoulli_half_real_setOf_lt_encard {u : Finset ι} {m : ℕ} (hu : #u = 2 * m + 1) :
    setBer((u : Set ι), half).real {s | (m : ℕ∞) < s.encard} = 1 / 2 := by
  have hbin : setBer((u : Set ι), half).real {s | (m : ℕ∞) < s.encard} =
      Bin(2 * m + 1, half).real (Set.Iic m)ᶜ := by
    rw [← hu, ← Set.ncard_coe_finset u, ← map_ncard_setBernoulli u.finite_toSet,
      map_measureReal_apply (measurable_ncard) .of_discrete]
    refine measureReal_congr ?_
    filter_upwards [setBernoulli_ae_subset] with s hs
    change (m : ℕ∞) < s.encard ↔ ¬s.ncard ≤ m
    rw [← (u.finite_toSet.subset hs).cast_ncard_eq, Nat.cast_lt, not_le]
  have hsymm : Bin(2 * m + 1, half).real (Set.Iic m) =
      Bin(2 * m + 1, half).real (Set.Iic m)ᶜ := by
    rw [TauCeti.Probability.binomial_real_Iic_eq_binomial_symm_real_Ici, symm_half]
    congr 1
    ext j
    simp only [Set.mem_Ici, Set.mem_compl_iff, Set.mem_Iic]
    omega
  have hsum := probReal_add_probReal_compl (μ := Bin(2 * m + 1, half))
    (s := Set.Iic m) .of_discrete
  rw [hbin]
  linarith

/-- **The majority vote has the sharpest transition** (van Handel, Problem 8.2(a)), above `1/2`:
every family with probability `1/2` at the parameter `1/2` has at `q ≥ 1/2` at most the probability
of a strict majority. The family need not be increasing. -/
theorem setBernoulli_real_le_majority {u : Finset ι} {m : ℕ} (hu : #u = 2 * m + 1)
    {S : Set (Set ι)} (hS : setBer((u : Set ι), half).real S = 1 / 2) {q : I} (hq : half ≤ q) :
    setBer((u : Set ι), q).real S ≤ setBer((u : Set ι), q).real {s | (m : ℕ∞) < s.encard} := by
  simp only [← setOf_succ_le_encard]
  refine setBernoulli_real_le_setOf_le_encard u (by rw [← Subtype.coe_lt_coe]; norm_num) hq ?_
  rw [setOf_succ_le_encard, hS, setBernoulli_half_real_setOf_lt_encard hu]

/-- **The majority vote has the sharpest transition** (van Handel, Problem 8.2(a)), below `1/2`:
every family with probability `1/2` at the parameter `1/2` has at `p ≤ 1/2` at least the
probability of a strict majority. The family need not be increasing. -/
theorem majority_le_setBernoulli_real {u : Finset ι} {m : ℕ} (hu : #u = 2 * m + 1)
    {S : Set (Set ι)} (hS : setBer((u : Set ι), half).real S = 1 / 2) {p : I} (hp : p ≤ half) :
    setBer((u : Set ι), p).real {s | (m : ℕ∞) < s.encard} ≤ setBer((u : Set ι), p).real S := by
  simp only [← setOf_succ_le_encard]
  refine setBernoulli_real_setOf_le_encard_le u (by rw [← Subtype.coe_lt_coe]; norm_num) hp ?_
  rw [setOf_succ_le_encard, hS, setBernoulli_half_real_setOf_lt_encard hu]

end ProbabilityTheory
