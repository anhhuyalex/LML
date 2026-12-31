/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Probability.Distributions.SetBernoulli
import LeanMachineLearning.ForMathlib.Probability.Distributions.SetBernoulli
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Every continuous function is a limit of probabilities of families of sets

Let `ℙ_p` be the law of the random subset of `n` points which contains each point independently with
probability `p`. For an increasing family `S` the function `p ↦ ℙ_p(S)` is nondecreasing. Without
monotonicity it can be close to every continuous function `h : [0, 1] → [0, 1]`: if `S` contains
`⌊h (k / n) * n.choose k⌋` of the sets with `k` elements, for every `k`, then `ℙ_p(S)` differs from
the Bernstein approximation of `h` by at most `(n + 1) * max p (1 - p) ^ n`.

## Main results

* `ProbabilityTheory.exists_setBernoulli_real_eq_sum`: the polynomials
  `∑ k, a k * p ^ k * (1 - p) ^ (n - k)` with integers `0 ≤ a k ≤ n.choose k` are probabilities.
* `ProbabilityTheory.exists_abs_setBernoulli_real_sub_bernsteinApproximation_le`: the approximation
  of a Bernstein polynomial.
* `ProbabilityTheory.exists_tendsto_setBernoulli_real`: every continuous function is a limit on
  `(0, 1)`.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 8.1(b).
-/

public section

open Filter Finset MeasureTheory unitInterval
open scoped Topology

namespace ProbabilityTheory

variable {ι : Type*} [Countable ι]

/-- A family which contains `a k` sets with `k` elements, for every `k`, has the probability
`∑ k, a k * p ^ k * (1 - p) ^ (n - k)`. -/
theorem exists_setBernoulli_real_eq_sum (u : Finset ι) {a : ℕ → ℕ}
    (ha : ∀ k, a k ≤ (#u).choose k) :
    ∃ S : Set (Set ι), ∀ p : I, setBer((u : Set ι), p).real S =
      ∑ k ∈ range (#u + 1), (a k : ℝ) * p ^ k * (1 - p) ^ (#u - k) := by
  have hex (k : ℕ) : ∃ A ⊆ u.powersetCard k, #A = a k :=
    exists_subset_card_eq ((ha k).trans_eq (card_powersetCard k u).symm)
  choose A hA hcard using hex
  refine ⟨(fun t : Finset ι => (t : Set ι)) '' {t | t ∈ A #t}, fun p => ?_⟩
  rw [setBernoulli_real_eq_sum_powerset, sum_filter, sum_powerset]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_filter, mul_assoc]
  rw [← hcard k, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr ?_ fun t ht => ?_
  · ext t
    simp only [mem_filter, coe_injective.mem_set_image, Set.mem_ofPred_eq]
    refine ⟨fun h => (mem_powersetCard.1 h.1).2 ▸ h.2, fun h => ⟨hA k h, ?_⟩⟩
    rwa [(mem_powersetCard.1 (hA k h)).2]
  · rw [(mem_powersetCard.1 (hA k ht)).2]

/-- **Families with a given probability function**: for every continuous `h : [0, 1] → [0, 1]` there
is a family of subsets of `n` points whose probability differs from the Bernstein approximation of
`h` by at most `(n + 1) * max p (1 - p) ^ n`. -/
theorem exists_abs_setBernoulli_real_sub_bernsteinApproximation_le (u : Finset ι) (h : C(I, ℝ))
    (hh : ∀ t, h t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ S : Set (Set ι), ∀ p : I,
      |setBer((u : Set ι), p).real S - bernsteinApproximation (#u) h p| ≤
        (#u + 1) * max (p : ℝ) (1 - p) ^ #u := by
  set x : ℕ → I := fun k => Set.projIcc 0 1 zero_le_one ((k : ℝ) / #u) with hx
  have h0 (k : ℕ) : 0 ≤ h (x k) * (#u).choose k := mul_nonneg (hh _).1 (Nat.cast_nonneg _)
  obtain ⟨S, hS⟩ := exists_setBernoulli_real_eq_sum u (a := fun k => ⌊h (x k) * (#u).choose k⌋₊)
    fun k => Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) (hh _).2)
  refine ⟨S, fun p => ?_⟩
  have hp0 : (0 : ℝ) ≤ p := p.property.1
  have hp1 : (0 : ℝ) ≤ 1 - p := sub_nonneg.2 p.property.2
  have hB : bernsteinApproximation (#u) h p = ∑ k ∈ range (#u + 1),
      h (x k) * (#u).choose k * (p ^ k * (1 - p) ^ (#u - k)) := by
    rw [bernsteinApproximation.apply, sum_range]
    refine sum_congr rfl fun k _ => ?_
    have hk : x k = bernstein.z k := Set.projIcc_of_mem _ (bernstein.z k).property
    rw [bernstein_apply, hk, smul_eq_mul]
    ring
  rw [hS, hB, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (max (p : ℝ) (1 - p) ^ #u)
    fun k hk => ?_).trans_eq (by rw [card_range, nsmul_eq_mul]; push_cast; rfl))
  have hw : (p : ℝ) ^ k * (1 - p) ^ (#u - k) ≤ max (p : ℝ) (1 - p) ^ #u := by
    calc (p : ℝ) ^ k * (1 - p) ^ (#u - k)
        ≤ max (p : ℝ) (1 - p) ^ k * max (p : ℝ) (1 - p) ^ (#u - k) := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.1 (mem_range.1 hk))]
  rw [mul_assoc, ← sub_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (p : ℝ) ^ k * _)]
  refine (mul_le_of_le_one_left (by positivity) (abs_le.2 ⟨?_, ?_⟩)).trans hw
  · linarith [Nat.lt_floor_add_one (h (x k) * (#u).choose k)]
  · linarith [Nat.floor_le (h0 k)]

/-- **Without monotonicity the probability is essentially an arbitrary function of the parameter**
(van Handel, Problem 8.1(b)): for every continuous `h : [0, 1] → [0, 1]` there are families `S n` of
subsets of `n` points with `ℙ_p(S n) → h p` for every `p ∈ (0, 1)`. -/
theorem exists_tendsto_setBernoulli_real (h : C(I, ℝ)) (hh : ∀ t, h t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ S : ∀ n : ℕ, Set (Set (Fin n)), ∀ p : I, (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1 →
      Tendsto (fun n => setBer(Set.univ, p).real (S n)) atTop (𝓝 (h p)) := by
  choose S hS using fun n : ℕ =>
    exists_abs_setBernoulli_real_sub_bernsteinApproximation_le (univ : Finset (Fin n)) h hh
  refine ⟨S, fun p hp => ?_⟩
  set r : ℝ := max (p : ℝ) (1 - p) with hr
  have hr0 : 0 < r := hp.1.trans_le (le_max_left _ _)
  have hr1 : r < 1 := max_lt hp.2 (by linarith [hp.1])
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * r ^ n) atTop (𝓝 0) := by
    have h1 := (tendsto_self_mul_const_pow_of_lt_one hr0.le hr1).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1)
    rw [add_zero] at h1
    exact h1.congr fun n => by ring
  have hdiff := squeeze_zero_norm (f := fun n =>
    setBer(Set.univ, p).real (S n) - bernsteinApproximation n h p) (fun n => by
    simpa only [card_univ, Fintype.card_fin, coe_univ, Real.norm_eq_abs] using hS n p) hlim
  have hB := (continuous_eval_const (F := C(I, ℝ)) p).tendsto h |>.comp
    (bernsteinApproximation_uniform h)
  simpa using hdiff.add hB

end ProbabilityTheory
