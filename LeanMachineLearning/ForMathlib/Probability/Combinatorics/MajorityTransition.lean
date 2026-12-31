/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Combinatorics.MargulisRusso
import LeanMachineLearning.ForMathlib.Probability.Combinatorics.CardinalityThreshold
import LeanMachineLearning.ForMathlib.Probability.Distributions.SetBernoulli
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import TauCeti.Data.Nat.Choose.Central
import TauCeti.Probability.Distributions.SetBernoulli

/-!
# The critical window of the majority vote

Let `ℙ_p` be the law of the random subset of a set `u` of `n` points which contains each point
independently with probability `p`. For the family of the sets with more than `k` elements, a point
of `u` is pivotal if exactly `k` of the others are in the set. This has the probability
`(n - 1).choose k * p ^ k * (1 - p) ^ (n - 1 - k)`.

For the majority vote among `n = 2 m + 1` points, the sum of the influences is at most `√n` for
every `p`, and at least `√(2 n)` times the variance `ℙ_p(S) (1 - ℙ_p(S))`. So the width of the
critical window is of the order `1 / √n`. By the optimality of the majority vote no family with
probability `1/2` at `p = 1/2` has a window of a smaller order.

## Main results

* `ProbabilityTheory.setBernoulli_real_pivotalSet_setOf_lt_encard`: the influences.
* `ProbabilityTheory.sum_pivotalSet_majority_le`: their sum is at most `√n`.
* `ProbabilityTheory.setBernoulli_real_sub_le_sqrt_card_mul`: no family with probability `1/2` at
  `1/2` has a transition of slope larger than `√n` around `1/2`.
* `ProbabilityTheory.sqrt_mul_variance_le_sum_pivotalSet_majority`: the sum of the influences is at
  least `√(2 n)` times the variance, better than the Poincaré inequality.
* `ProbabilityTheory.sub_mul_sqrt_le_of_setBernoulli_real_majority_mem_Icc`: the critical window
  has a width of at most `√2 log ((1 - ε) / ε) / √n`.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 8.2(b), (c).
-/

public section

open Finset MeasureTheory unitInterval

namespace ProbabilityTheory

variable {ι : Type*} [Countable ι]

/-- If the sum of the influences of a family is at most `C` for all parameters between `p` and `q`,
then its probability changes by at most `C (q - p)`. The family need not be increasing. -/
theorem abs_setBernoulli_real_sub_le (S : Set (Set ι)) (u : Finset ι) {p q : I} (hpq : p ≤ q)
    {C : ℝ} (hC : ∀ r ∈ Set.Icc p q, ∑ i ∈ u, setBer((u : Set ι), r).real (pivotalSet S i) ≤ C) :
    |setBer((u : Set ι), q).real S - setBer((u : Set ι), p).real S| ≤ C * (q - p) := by
  have hsub : Set.Icc (p : ℝ) q ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc p.property.1 q.property.2
  have h := (convex_Icc (p : ℝ) q).norm_image_sub_le_of_norm_hasDerivWithin_le (C := C)
    (f := fun t => setBer((u : Set ι), Set.projIcc 0 1 zero_le_one t).real S)
    (f' := fun t => ∑ i ∈ u,
      (setBer((u : Set ι), Set.projIcc 0 1 zero_le_one t).real {s | insert i s ∈ S} -
        setBer((u : Set ι), Set.projIcc 0 1 zero_le_one t).real {s | s \ {i} ∈ S}))
    (fun t ht => by
      simpa only [Set.projIcc_of_mem _ (hsub ht)] using
        (hasDerivWithinAt_setBernoulli_real u S ⟨t, hsub ht⟩).mono hsub)
    (fun t ht => ?_) (Set.left_mem_Icc.2 hpq) (Set.right_mem_Icc.2 hpq)
  · simpa only [Set.projIcc_val, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (show (p : ℝ) ≤ q
      from hpq))] using h
  simp only [Set.projIcc_of_mem _ (hsub ht)]
  refine ((norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)).trans (hC ⟨t, hsub ht⟩ ht)
  refine abs_sub_le_iff.2 ⟨sub_le_iff_le_add.2 ?_, sub_le_iff_le_add.2 ?_⟩ <;>
    refine (measureReal_mono fun s hs => ?_).trans (measureReal_union_le _ _) <;>
    simp only [Set.mem_union, mem_pivotalSet, Set.mem_ofPred_eq] at hs ⊢ <;> tauto

/-- **The influences for the sets with more than `k` elements**: a point is pivotal if exactly `k`
of the other points are in the set. -/
theorem setBernoulli_real_pivotalSet_setOf_lt_encard {u : Finset ι} {i : ι} (hi : i ∈ u) (k : ℕ)
    (p : I) :
    setBer((u : Set ι), p).real (pivotalSet {s | (k : ℕ∞) < s.encard} i) =
      (#u - 1).choose k * p ^ k * (1 - p) ^ (#u - 1 - k) := by
  classical
  have hu : ((u : Set ι) ∩ {i}ᶜ).ncard = #u - 1 := by
    simp only [← Set.sdiff_eq, ← coe_singleton, ← coe_sdiff, Set.ncard_coe_finset,
      sdiff_singleton_eq_erase, card_erase_of_mem hi]
  have hm : Measurable fun s : Set ι => s ∩ {i}ᶜ :=
    measurable_inter.comp (measurable_id.prodMk measurable_const)
  have h := map_ncard_setBernoulli_real_singleton (u.finite_toSet.inter_of_left {i}ᶜ) p k
  rw [hu, map_measureReal_apply measurable_ncard (measurableSet_singleton k),
    ← map_inter_setBernoulli,
    map_measureReal_apply hm (measurable_ncard (measurableSet_singleton k))] at h
  rw [← h]
  refine measureReal_congr ?_
  filter_upwards [setBernoulli_ae_subset] with s hs
  have hfin : (s \ {i}).Finite := (u.finite_toSet.subset hs).sdiff
  have h1 : (insert i s).ncard = (s \ {i}).ncard + 1 := by
    rw [← Set.insert_sdiff_singleton, Set.ncard_insert_of_notMem (by simp) hfin]
  change s ∈ pivotalSet {s : Set ι | (k : ℕ∞) < s.encard} i ↔ (s ∩ {i}ᶜ).ncard = k
  have h2 : (k : ℕ∞) < (insert i s).encard ↔ k < (insert i s).ncard := by
    rw [← ((u.finite_toSet.subset hs).insert i).cast_ncard_eq, Nat.cast_lt]
  have h3 : (k : ℕ∞) < (s \ {i}).encard ↔ k < (s \ {i}).ncard := by
    rw [← hfin.cast_ncard_eq, Nat.cast_lt]
  simp only [mem_pivotalSet, Set.mem_ofPred_eq, h2, h3, h1, ← Set.sdiff_eq]
  omega

/-- The sum of the influences for the majority vote among `2 m + 1` points. -/
theorem sum_pivotalSet_majority {u : Finset ι} {m : ℕ} (hu : #u = 2 * m + 1) (p : I) :
    ∑ i ∈ u, setBer((u : Set ι), p).real (pivotalSet {s | (m : ℕ∞) < s.encard} i) =
      (2 * m + 1) * m.centralBinom * (p * (1 - p)) ^ m := by
  have h1 : 2 * m + 1 - 1 - m = m := by omega
  rw [sum_congr rfl fun i hi => setBernoulli_real_pivotalSet_setOf_lt_encard hi m p, sum_const, hu]
  rw [h1, nsmul_eq_mul, mul_pow]
  simp only [Nat.add_sub_cancel, Nat.centralBinom]
  push_cast
  ring

/-- For the majority vote among `n` points the sum of the influences is at most `√n`. -/
theorem sum_pivotalSet_majority_le {u : Finset ι} {m : ℕ} (hu : #u = 2 * m + 1) (p : I) :
    ∑ i ∈ u, setBer((u : Set ι), p).real (pivotalSet {s | (m : ℕ∞) < s.encard} i) ≤ √(#u) := by
  rw [sum_pivotalSet_majority hu, hu]
  push_cast
  have h4 : ((p : ℝ) * (1 - p)) ^ m ≤ (1 / 4) ^ m :=
    pow_le_pow_left₀ (mul_nonneg p.property.1 (sub_nonneg.2 p.property.2))
      (by nlinarith [sq_nonneg (2 * (p : ℝ) - 1)]) m
  have hn : (0 : ℝ) ≤ 2 * m + 1 := by positivity
  have hc := Nat.centralBinom_mul_sqrt_le_four_pow m
  calc (2 * m + 1 : ℝ) * m.centralBinom * (p * (1 - p)) ^ m
      ≤ (2 * m + 1) * m.centralBinom * (1 / 4) ^ m := by gcongr
    _ = √(2 * m + 1) * (m.centralBinom * √(2 * m + 1)) * (1 / 4) ^ m := by
        nth_rw 1 [← Real.mul_self_sqrt hn]
        ring
    _ ≤ √(2 * m + 1) * 4 ^ m * (1 / 4) ^ m := by gcongr
    _ = √(2 * m + 1) := by rw [mul_assoc, ← mul_pow]; norm_num

/-- The probability of a majority increases with a slope of at most `√n`. -/
theorem setBernoulli_real_majority_sub_le {u : Finset ι} {m : ℕ} (hu : #u = 2 * m + 1) {p q : I}
    (hpq : p ≤ q) :
    setBer((u : Set ι), q).real {s | (m : ℕ∞) < s.encard} -
      setBer((u : Set ι), p).real {s | (m : ℕ∞) < s.encard} ≤ √(#u) * (q - p) :=
  (le_abs_self _).trans
    (abs_setBernoulli_real_sub_le _ u hpq fun r _ => sum_pivotalSet_majority_le hu r)

/-- **No transition is sharper than `1 / √n`** (van Handel, Problem 8.2(c), with part (a)): for a
family `S` of subsets of a set with an odd number `n` of points and with `ℙ_{1/2}(S) = 1/2`, the
probability increases from `p ≤ 1/2` to `q ≥ 1/2` by at most `√n (q - p)`. -/
theorem setBernoulli_real_sub_le_sqrt_card_mul {u : Finset ι} (hu : Odd #u) {S : Set (Set ι)}
    (hS : setBer((u : Set ι), half).real S = 1 / 2) {p q : I} (hp : p ≤ half) (hq : half ≤ q) :
    setBer((u : Set ι), q).real S - setBer((u : Set ι), p).real S ≤ √(#u) * (q - p) := by
  obtain ⟨m, hm⟩ := hu
  exact (sub_le_sub (setBernoulli_real_le_majority hm hS hq)
    (majority_le_setBernoulli_real hm hS hp)).trans
      (setBernoulli_real_majority_sub_le hm (hp.trans hq))

/-- A family with probability `1/2` at `1/2` consists of `4 ^ m` subsets of the `2 m + 1` points, so
that a bound for the weights of its members bounds its probability. -/
private theorem setBernoulli_real_le_four_pow_mul {u : Finset ι} {m : ℕ} (hu : #u = 2 * m + 1)
    {S : Set (Set ι)} (hS : setBer((u : Set ι), half).real S = 1 / 2) {p : I} {w : ℝ}
    (hw : ∀ t ⊆ u, (t : Set ι) ∈ S → (p : ℝ) ^ #t * (1 - p) ^ (#u - #t) ≤ w) :
    setBer((u : Set ι), p).real S ≤ 4 ^ m * w := by
  classical
  have hcard : (#(u.powerset.filter fun t : Finset ι => (t : Set ι) ∈ S) : ℝ) = 4 ^ m := by
    have hterm : ∀ t ∈ u.powerset.filter fun t : Finset ι => (t : Set ι) ∈ S,
        ((half : I) : ℝ) ^ #t * (1 - (half : I)) ^ (#u - #t) = (1 / 2 : ℝ) ^ #u := fun t ht => by
      rw [show ((half : I) : ℝ) = 1 / 2 by norm_num, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
        ← pow_add, Nat.add_sub_of_le (card_le_card (mem_powerset.1 (mem_filter.1 ht).1))]
    have h2 : (2 : ℝ) ^ #u = 4 ^ m * 2 := by rw [hu, pow_succ, pow_mul]; norm_num
    rw [setBernoulli_real_eq_sum_powerset, sum_congr rfl hterm, sum_const] at hS
    rw [nsmul_eq_mul, div_pow, one_pow, h2] at hS
    field_simp at hS
    linarith only [hS]
  rw [setBernoulli_real_eq_sum_powerset, ← hcard, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun t ht =>
    hw t (mem_powerset.1 (mem_filter.1 ht).1) (mem_filter.1 ht).2

private theorem pow_mul_one_sub_pow_le {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 1 / 2) {m a b : ℕ}
    (hab : a + b = 2 * m + 1) (ha : m < a) :
    x ^ a * (1 - x) ^ b ≤ (x * (1 - x)) ^ m / 2 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt ha
  obtain rfl : m = b + j := by omega
  have h1 : 0 ≤ 1 - x := by linarith only [hx]
  have hj : x ^ j ≤ (1 - x) ^ j := pow_le_pow_left₀ h0 (by linarith only [hx]) j
  calc x ^ (b + j + j + 1) * (1 - x) ^ b = x ^ j * (x * (x ^ (b + j) * (1 - x) ^ b)) := by ring
    _ ≤ (1 - x) ^ j * (1 / 2 * (x ^ (b + j) * (1 - x) ^ b)) := by gcongr
    _ = (x * (1 - x)) ^ (b + j) / 2 := by rw [mul_pow, pow_add (1 - x)]; ring

/-- **For the majority vote the Poincaré inequality is far from sharp** (van Handel, Problem
8.2(b)): the sum of the influences is at least `√(2 n)` times the variance, for every `p`. -/
theorem sqrt_mul_variance_le_sum_pivotalSet_majority {u : Finset ι} {m : ℕ} (hu : #u = 2 * m + 1)
    (p : I) :
    √(2 * #u) * (setBer((u : Set ι), p).real {s | (m : ℕ∞) < s.encard} *
      (1 - setBer((u : Set ι), p).real {s | (m : ℕ∞) < s.encard})) ≤
        ∑ i ∈ u, setBer((u : Set ι), p).real (pivotalSet {s | (m : ℕ∞) < s.encard} i) := by
  set T : Set (Set ι) := {s | (m : ℕ∞) < s.encard} with hT
  set x : ℝ := (p * (1 - p)) ^ m with hx
  have hx0 : 0 ≤ x := pow_nonneg (mul_nonneg p.property.1 (sub_nonneg.2 p.property.2)) m
  have hmem (t : Finset ι) : (t : Set ι) ∈ T ↔ m < #t := by
    rw [hT, Set.mem_ofPred_eq, Set.encard_coe_eq_coe_finsetCard, Nat.cast_lt]
  have hcompl (r : I) : setBer((u : Set ι), r).real Tᶜ = 1 - setBer((u : Set ι), r).real T :=
    probReal_compl_eq_one_sub (measurable_encard (.of_discrete (s := Set.Ioi (m : ℕ∞))))
  have hvar : setBer((u : Set ι), p).real T * (1 - setBer((u : Set ι), p).real T) ≤
      4 ^ m * (x / 2) := by
    have h0 : 0 ≤ setBer((u : Set ι), p).real T := measureReal_nonneg
    have h1 : 0 ≤ 1 - setBer((u : Set ι), p).real T := sub_nonneg.2 measureReal_le_one
    have hhalf := setBernoulli_half_real_setOf_lt_encard hu
    rcases le_total (p : ℝ) (1 / 2) with hp | hp
    · refine (mul_le_of_le_one_right h0 (sub_le_self 1 h0)).trans
        (setBernoulli_real_le_four_pow_mul hu hhalf fun t ht htT => ?_)
      have := card_le_card ht
      exact pow_mul_one_sub_pow_le p.property.1 hp (by omega) ((hmem t).1 htT)
    · refine (mul_le_of_le_one_left h1 measureReal_le_one).trans ?_
      rw [← hcompl]
      refine setBernoulli_real_le_four_pow_mul hu ?_ fun t ht htT => ?_
      · rw [hcompl, hhalf]
        norm_num
      have := card_le_card ht
      have hlt := not_lt.1 ((hmem t).not.1 htT)
      have h := pow_mul_one_sub_pow_le (x := 1 - p) (m := m) (a := #u - #t) (b := #t)
        (sub_nonneg.2 p.property.2) (by linarith only [hp]) (by omega) (by omega)
      rwa [sub_sub_cancel, mul_comm, mul_comm (1 - (p : ℝ))] at h
  have hc : √(2 * #u) * 4 ^ m ≤ 2 * ((2 * m + 1) * m.centralBinom) := by
    have h4 : (4 : ℝ) ^ m ≤ √(2 * #u) * m.centralBinom := by
      rcases eq_or_ne m 0 with rfl | hm
      · rw [hu]
        norm_num
      · refine (Nat.four_pow_le_two_mul_sqrt_mul_centralBinom hm).trans
          (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
        refine Real.le_sqrt_of_sq_le ?_
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), hu]
        push_cast
        linarith
    calc √(2 * #u) * 4 ^ m ≤ √(2 * #u) * (√(2 * #u) * m.centralBinom) := by gcongr
      _ = 2 * ((2 * m + 1) * m.centralBinom) := by
          rw [← mul_assoc, Real.mul_self_sqrt (by positivity), hu]
          push_cast
          ring
  rw [sum_pivotalSet_majority hu, ← hx]
  calc _ ≤ √(2 * #u) * (4 ^ m * (x / 2)) := by gcongr
    _ = √(2 * #u) * 4 ^ m * (x / 2) := by ring
    _ ≤ 2 * ((2 * m + 1) * m.centralBinom) * (x / 2) := by gcongr
    _ = _ := by ring

/-- **The critical window of the majority vote** (van Handel, Problem 8.2(c)): if a majority of
`n` points has at least the probability `ε` at `p` and at most `1 - ε` at `q`, then
`(q - p) √(2 n) ≤ 2 log ((1 - ε) / ε)`. -/
theorem sub_mul_sqrt_le_of_setBernoulli_real_majority_mem_Icc {u : Finset ι} {m : ℕ}
    (hu : #u = 2 * m + 1) {p q : I} (hpq : p ≤ q) {ε : ℝ} (hε : 0 < ε)
    (hp : ε ≤ setBer((u : Set ι), p).real {s | (m : ℕ∞) < s.encard})
    (hq : setBer((u : Set ι), q).real {s | (m : ℕ∞) < s.encard} ≤ 1 - ε) :
    ((q : ℝ) - p) * √(2 * #u) ≤ 2 * Real.log ((1 - ε) / ε) :=
  IsUpperSet.sub_mul_le_of_le_sum_pivotalSet
    (fun _ _ h hs => lt_of_lt_of_le hs (Set.encard_le_encard h)) u hpq
    (fun t _ _ => sqrt_mul_variance_le_sum_pivotalSet_majority hu t) hε hp hq

end ProbabilityTheory
