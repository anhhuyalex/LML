/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Combinatorics.MargulisRusso
import Mathlib.Algebra.Order.Chebyshev
import LeanMachineLearning.ForMathlib.Probability.Combinatorics.MajorityTransition
import LeanMachineLearning.ForMathlib.Probability.Distributions.SetBernoulli
import LeanMachineLearning.ForMathlib.Probability.Moments.CovarianceBessel
import TauCeti.Analysis.Real.Pi.Wallis

/-!
# The influences of increasing families

Let `ℙ_p` be the law of the random subset of a set `u` of `n` points which contains each point
independently with probability `p`. The influence of `i` on a family `S` is the probability that `i`
is pivotal. For an increasing family, `p (1 - p)` times the total influence is the sum of
`(#t - n p) ℙ_p {t}` over the members `t` of `S`. This is largest for the family of all sets with
more than `n p` points, so threshold families have the largest total influence.

The influences are also covariances of the indicator of `S` with uncorrelated variables. So Bessel's
inequality bounds the sum of their squares.

## Main results

* `IsUpperSet.mul_sum_setBernoulli_real_pivotalSet_eq`: the formula for the total influence.
* `IsUpperSet.sum_setBernoulli_real_pivotalSet_le`: threshold families maximize the total influence.
* `IsUpperSet.sum_setBernoulli_real_pivotalSet_le_of_eq`: the same among the families with a given
  probability.
* `IsUpperSet.setBernoulli_real_pivotalSet_le_of_forall_eq`: equal influences are small.
* `IsUpperSet.setBernoulli_real_half_pivotalSet_le`: for `p = 1 / 2` they are at most
  `√(2 / (π (n - 1)))`.
* `ProbabilityTheory.mul_sum_sq_setBernoulli_real_insert_sub_le` and
  `ProbabilityTheory.mul_sq_sum_setBernoulli_real_insert_sub_le`: the sum of the squared signed
  influences and the square of their sum, for any family.
* `IsUpperSet.mul_sum_sq_setBernoulli_real_pivotalSet_le`: the sum of the squared influences.
* `IsUpperSet.mul_sq_sum_setBernoulli_real_pivotalSet_le`: the square of the total influence.
* `ProbabilityTheory.tendsto_sum_sq_pivotalSet_majority`: its limit for the simple majority.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 9.11, Corollaries 9.12 and 9.16.
-/

public section

open Finset MeasureTheory ProbabilityTheory unitInterval

variable {ι : Type*} [Countable ι] {S : Set (Set ι)}

open scoped Classical in
/-- **The total influence of an increasing family**: `p (1 - p)` times the sum of the influences is
the sum of `(#t - #u * p) ℙ_p {t}` over the members `t ⊆ u` of the family. -/
theorem IsUpperSet.mul_sum_setBernoulli_real_pivotalSet_eq (hS : IsUpperSet S) (u : Finset ι)
    (p : I) :
    (p : ℝ) * (1 - p) * ∑ i ∈ u, setBer((u : Set ι), p).real (pivotalSet S i) =
      ∑ t ∈ u.powerset with ((t : Finset ι) : Set ι) ∈ S,
        (#t - #u * (p : ℝ)) * ((p : ℝ) ^ #t * (1 - p) ^ (#u - #t)) := by
  have h : ∑ i ∈ u, setBer((u : Set ι), p).real ({s | i ∈ s} ∩ S) =
      ∑ t ∈ u.powerset with ((t : Finset ι) : Set ι) ∈ S,
        #t * ((p : ℝ) ^ #t * (1 - p) ^ (#u - #t)) := by
    have h1 (i : ι) : setBer((u : Set ι), p).real ({s | i ∈ s} ∩ S) =
        ∑ t ∈ u.powerset with ((t : Finset ι) : Set ι) ∈ S,
          if i ∈ t then (p : ℝ) ^ #t * (1 - p) ^ (#u - #t) else 0 := by
      refine (setBernoulli_real_eq_sum_powerset u _ p).trans ?_
      rw [← sum_filter, filter_filter]
      refine sum_congr ?_ fun _ _ ↦ rfl
      ext t
      simp [and_comm]
    simp only [h1]
    rw [sum_comm]
    refine sum_congr rfl fun t ht ↦ ?_
    have htu : #{i ∈ u | i ∈ t} = #t := by
      rw [filter_mem_eq_inter, inter_eq_right.2 (mem_powerset.1 (mem_filter.1 ht).1)]
    rw [← sum_filter, sum_const, nsmul_eq_mul, htu]
  rw [mul_sum, ← sum_congr rfl fun i hi ↦ hS.setBernoulli_real_setOf_mem_inter_sub hi p,
    sum_sub_distrib, h]
  simp only [sum_const, nsmul_eq_mul, setBernoulli_real_eq_sum_powerset u S p, mul_sum,
    ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ ↦ by ring

namespace ProbabilityTheory

omit [Countable ι] in
/-- The sets with more than `k` elements form an increasing family. -/
theorem isUpperSet_setOf_lt_encard (k : ℕ) : IsUpperSet {s : Set ι | (k : ℕ∞) < s.encard} :=
  fun _ _ hst hs ↦ lt_of_lt_of_le hs (Set.encard_le_encard hst)

end ProbabilityTheory

/-- The comparison with a threshold family, with a Lagrange multiplier for the probability. -/
private theorem IsUpperSet.mul_sum_pivotalSet_sub_le (hS : IsUpperSet S) (u : Finset ι) (p : I)
    {k : ℕ} {c : ℝ} (hk : k ≤ c) (hk' : c ≤ k + 1) :
    (p : ℝ) * (1 - p) * ∑ i ∈ u, setBer((u : Set ι), p).real (pivotalSet S i) -
        (c - #u * p) * setBer((u : Set ι), p).real S ≤
      p * (1 - p) * ∑ i ∈ u, setBer((u : Set ι), p).real (pivotalSet {s | (k : ℕ∞) < s.encard} i) -
        (c - #u * p) * setBer((u : Set ι), p).real {s | (k : ℕ∞) < s.encard} := by
  classical
  have key {S : Set (Set ι)} (hS : IsUpperSet S) :
      (p : ℝ) * (1 - p) * ∑ i ∈ u, setBer((u : Set ι), p).real (pivotalSet S i) -
          (c - #u * p) * setBer((u : Set ι), p).real S =
        ∑ t ∈ u.powerset, if ((t : Finset ι) : Set ι) ∈ S then
          (#t - c) * ((p : ℝ) ^ #t * (1 - p) ^ (#u - #t)) else 0 := by
    rw [hS.mul_sum_setBernoulli_real_pivotalSet_eq u p, setBernoulli_real_eq_sum_powerset]
    rw [mul_sum, ← sum_sub_distrib, ← sum_filter]
    refine sum_congr (by congr) fun _ _ ↦ by ring
  rw [key hS, key (isUpperSet_setOf_lt_encard k)]
  refine sum_le_sum fun t _ ↦ ?_
  have hw : 0 ≤ (p : ℝ) ^ #t * (1 - p) ^ (#u - #t) :=
    mul_nonneg (pow_nonneg (unitInterval.nonneg p) _)
      (pow_nonneg (unitInterval.one_sub_nonneg p) _)
  have hmem : (t : Set ι) ∈ {s : Set ι | (k : ℕ∞) < s.encard} ↔ k < #t := by simp
  simp only [hmem]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · have : (#t : ℝ) ≤ k := mod_cast not_lt.1 h2
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hw
  · have : (k : ℝ) + 1 ≤ #t := mod_cast h2
    exact mul_nonneg (by linarith) hw
  · exact le_rfl

/-- **Threshold families maximize the total influence** (Boucheron, Lugosi and Massart,
Theorem 9.11, there for `p = 1 / 2`): for `k ≤ n p ≤ k + 1`, no increasing family has a larger total
influence than the family of the sets with more than `k` elements. -/
theorem IsUpperSet.sum_setBernoulli_real_pivotalSet_le (hS : IsUpperSet S) (u : Finset ι) {p : I}
    (hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : k ≤ #u * (p : ℝ))
    (hk' : #u * (p : ℝ) ≤ k + 1) :
    ∑ i ∈ u, setBer((u : Set ι), p).real (pivotalSet S i) ≤
      ∑ i ∈ u, setBer((u : Set ι), p).real (pivotalSet {s | (k : ℕ∞) < s.encard} i) := by
  have h := hS.mul_sum_pivotalSet_sub_le u p hk hk'
  simp only [sub_self, zero_mul, sub_zero] at h
  exact le_of_mul_le_mul_left h (mul_pos hp.1 (sub_pos.2 hp.2))

/-- **Threshold families maximize the total influence among the increasing families with the same
probability** (Boucheron, Lugosi and Massart, Theorem 9.11, there for `p = 1 / 2`). -/
theorem IsUpperSet.sum_setBernoulli_real_pivotalSet_le_of_eq (hS : IsUpperSet S) (u : Finset ι)
    {p : I} (hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ}
    (h : setBer((u : Set ι), p).real S = setBer((u : Set ι), p).real {s | (k : ℕ∞) < s.encard}) :
    ∑ i ∈ u, setBer((u : Set ι), p).real (pivotalSet S i) ≤
      ∑ i ∈ u, setBer((u : Set ι), p).real (pivotalSet {s | (k : ℕ∞) < s.encard} i) := by
  have h1 := hS.mul_sum_pivotalSet_sub_le u p (k := k) le_rfl (by linarith)
  rw [h, sub_le_sub_iff_right] at h1
  exact le_of_mul_le_mul_left h1 (mul_pos hp.1 (sub_pos.2 hp.2))

/-- **Equal influences are small** (Boucheron, Lugosi and Massart, Corollary 9.12, there for
`p = 1 / 2`): if all points of `u` have the same influence on an increasing family, then for
`k ≤ n p ≤ k + 1` it is at most the influence for the sets with more than `k` elements. -/
theorem IsUpperSet.setBernoulli_real_pivotalSet_le_of_forall_eq (hS : IsUpperSet S)
    {u : Finset ι} {p : I} (hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1) {i : ι} (hi : i ∈ u)
    (heq : ∀ j ∈ u, setBer((u : Set ι), p).real (pivotalSet S j) =
      setBer((u : Set ι), p).real (pivotalSet S i)) {k : ℕ} (hk : k ≤ #u * (p : ℝ))
    (hk' : #u * (p : ℝ) ≤ k + 1) :
    setBer((u : Set ι), p).real (pivotalSet S i) ≤
      (#u - 1).choose k * p ^ k * (1 - p) ^ (#u - 1 - k) := by
  have h := hS.sum_setBernoulli_real_pivotalSet_le u hp hk hk'
  rw [sum_congr rfl heq,
    sum_congr rfl fun j hj ↦ setBernoulli_real_pivotalSet_setOf_lt_encard hj k p] at h
  simp only [sum_const, nsmul_eq_mul] at h
  exact le_of_mul_le_mul_left h (mod_cast card_pos.2 ⟨i, hi⟩)

/-- The middle binomial coefficient is at most `2 ^ m √(2 / (π m))`. -/
private theorem choose_half_mul_sqrt_le (m : ℕ) :
    (m.choose (m / 2) : ℝ) * √(Real.pi * m / 2) ≤ 2 ^ m := by
  obtain ⟨j, rfl | rfl⟩ := m.even_or_odd'
  · have h := Nat.centralBinom_mul_sqrt_pi_mul_le_four_pow j
    rw [Nat.centralBinom_eq_two_mul_choose] at h
    rw [Nat.mul_div_cancel_left j two_pos, pow_mul]
    convert h using 3
    · push_cast
      ring
    · norm_num
  · have h := Nat.centralBinom_mul_sqrt_pi_mul_le_four_pow (j + 1)
    have h1 : ((j + 1).centralBinom : ℝ) = 2 * ((2 * j + 1).choose j : ℝ) := by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (j + 1) = 2 * j + 1 + 1 by ring,
        Nat.choose_succ_succ, Nat.choose_symm_half]
      push_cast
      ring
    have h2 : √(Real.pi * (2 * j + 1 : ℕ) / 2) ≤ √(Real.pi * (j + 1 : ℕ)) := by
      refine Real.sqrt_le_sqrt ?_
      push_cast
      linarith [Real.pi_pos]
    rw [show (2 * j + 1) / 2 = j by omega]
    have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) ((2 * j + 1).choose j))
    have h4 : (4 : ℝ) ^ (j + 1) = 2 * 2 ^ (2 * j + 1) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
      ring
    rw [h1, h4] at h
    linarith

/-- **Equal influences are of the order `1 / √n`** (Boucheron, Lugosi and Massart, Corollary 9.12):
if all points of a set `u` with `n ≥ 2` points have the same influence at `p = 1 / 2` on an
increasing family, then it is at most `√(2 / (π (n - 1)))`. -/
theorem IsUpperSet.setBernoulli_real_half_pivotalSet_le (hS : IsUpperSet S) {u : Finset ι}
    (hu : 1 < #u) {i : ι} (hi : i ∈ u)
    (heq : ∀ j ∈ u, setBer((u : Set ι), half).real (pivotalSet S j) =
      setBer((u : Set ι), half).real (pivotalSet S i)) :
    setBer((u : Set ι), half).real (pivotalSet S i) ≤ √(2 / (Real.pi * (#u - 1 : ℕ))) := by
  obtain ⟨m, hm⟩ : ∃ m, #u = m + 1 := ⟨#u - 1, by omega⟩
  have hhalf : ((half : I) : ℝ) = 1 / 2 := by norm_num
  have hdiv : 2 * (m / 2) ≤ m ∧ m + 1 ≤ 2 * (m / 2) + 2 := by omega
  have hdiv₁ : 2 * ((m / 2 : ℕ) : ℝ) ≤ m := mod_cast hdiv.1
  have hdiv₂ : (m : ℝ) + 1 ≤ 2 * ((m / 2 : ℕ) : ℝ) + 2 := mod_cast hdiv.2
  have h := hS.setBernoulli_real_pivotalSet_le_of_forall_eq (by rw [hhalf]; norm_num) hi heq
    (k := m / 2) (by rw [hm, hhalf]; push_cast; linarith) (by rw [hm, hhalf]; push_cast; linarith)
  refine h.trans ?_
  have hm0 : (0 : ℝ) < m := mod_cast (by omega : 0 < m)
  have hpow : (1 / 2 : ℝ) ^ (m / 2) * (1 - 1 / 2) ^ (m - m / 2) = (2 ^ m)⁻¹ := by
    rw [sub_half, ← pow_add, Nat.add_sub_cancel' (Nat.div_le_self m 2)]
    simp
  have hsqrt : √(2 / (Real.pi * m)) = (√(Real.pi * m / 2))⁻¹ := by
    rw [← Real.sqrt_inv, inv_div]
  rw [hm, Nat.add_sub_cancel, hhalf, mul_assoc]
  rw [hpow, hsqrt, ← div_eq_mul_inv, ← one_div]
  rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.2 (by positivity)), one_mul]
  exact choose_half_mul_sqrt_le m

/-- **The sum of the squared signed influences** of any family: `p (1 - p)` times the sum is at most
the variance `ℙ_p(S) (1 - ℙ_p(S))`. -/
theorem ProbabilityTheory.mul_sum_sq_setBernoulli_real_insert_sub_le (S : Set (Set ι))
    (u : Finset ι) (p : I) :
    (p : ℝ) * (1 - p) * ∑ i ∈ u, (setBer((u : Set ι), p).real {s | insert i s ∈ S} -
        setBer((u : Set ι), p).real {s | s \ {i} ∈ S}) ^ 2 ≤
      setBer((u : Set ι), p).real S * (1 - setBer((u : Set ι), p).real S) := by
  -- all functions on the cube `u → Bool` are square-integrable
  set μ := Measure.pi fun _ : u ↦ Ber(true, false, p)
  let X (A : Set (Set ι)) (q : u → Bool) : ℝ := A.indicator 1 (Subtype.val '' {i | q i = true})
  have hX (A : Set (Set ι)) : MemLp (X A) 2 μ := .of_discrete
  have hint (A : Set (Set ι)) : ∫ q, X A q ∂μ = setBer((u : Set ι), p).real A :=
    (setBernoulli_real_eq_integral_pi u A p).symm
  have hcov (A B : Set (Set ι)) : cov[X A, X B; μ] = setBer((u : Set ι), p).real (B ∩ A) -
      setBer((u : Set ι), p).real A * setBer((u : Set ι), p).real B := by
    rw [covariance_eq_sub (hX A) (hX B), hint, hint, ← hint (B ∩ A)]
    congr 2
    ext q
    simp only [X, Set.inter_indicator_one, Pi.mul_apply, mul_comm]
  have hvar (A : Set (Set ι)) : Var[X A; μ] =
      setBer((u : Set ι), p).real A * (1 - setBer((u : Set ι), p).real A) := by
    rw [← covariance_self (hX A).aemeasurable, hcov, Set.inter_self]
    ring
  have hmem {i : ι} (hi : i ∈ u) : setBer((u : Set ι), p).real {s | i ∈ s} = p := by
    simpa using setBernoulli_real_setOf_mem_inter hi (T := Set.univ) (by simp) (by simp) p
  have h := sum_sq_covariance_div_variance_le (s := u) (X := fun i ↦ X {s | i ∈ s}) (hX S)
    (fun i _ ↦ hX _) fun i hi j hj hij ↦ by
      beta_reduce
      rw [hcov, setBernoulli_real_setOf_mem_inter hj (by simp [hij]) (by simp [hij]) p]
      rw [hmem hi, hmem hj, sub_self]
  rw [hvar] at h
  refine le_of_eq_of_le ?_ h
  rw [mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [hcov, hvar, hmem hi, mul_comm _ (p : ℝ)]
  rw [setBernoulli_real_setOf_mem_inter_sub hi S p]
  rcases eq_or_ne ((p : ℝ) * (1 - p)) 0 with h0 | h0
  · simp [h0]
  · field_simp

/-- **The sum of the squared influences** of an increasing family: `p (1 - p) ∑ I_i²` is at most the
variance `ℙ_p(S) (1 - ℙ_p(S))`. There is equality for `S = {s | i ∈ s}`. -/
theorem IsUpperSet.mul_sum_sq_setBernoulli_real_pivotalSet_le (hS : IsUpperSet S) (u : Finset ι)
    (p : I) :
    (p : ℝ) * (1 - p) * ∑ i ∈ u, setBer((u : Set ι), p).real (pivotalSet S i) ^ 2 ≤
      setBer((u : Set ι), p).real S * (1 - setBer((u : Set ι), p).real S) := by
  simpa only [hS.setBernoulli_real_insert_sub_sdiff] using
    mul_sum_sq_setBernoulli_real_insert_sub_le S u p

/-- **The derivative of `ℙ_p(S)` is at most of the order `√n`** for any family `S`: the square of
the sum of the signed influences times `p (1 - p)` is at most `n ℙ_p(S) (1 - ℙ_p(S))`. -/
theorem ProbabilityTheory.mul_sq_sum_setBernoulli_real_insert_sub_le (S : Set (Set ι))
    (u : Finset ι) (p : I) :
    (p : ℝ) * (1 - p) * (∑ i ∈ u, (setBer((u : Set ι), p).real {s | insert i s ∈ S} -
        setBer((u : Set ι), p).real {s | s \ {i} ∈ S})) ^ 2 ≤
      #u * (setBer((u : Set ι), p).real S * (1 - setBer((u : Set ι), p).real S)) := by
  refine (mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq
    (mul_nonneg p.property.1 (sub_nonneg.2 p.property.2))).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_sum_sq_setBernoulli_real_insert_sub_le S u p)
    (Nat.cast_nonneg _)

/-- **The total influence of an increasing family is at most of the order `√n`** (Boucheron, Lugosi
and Massart, Corollary 9.16, without the factor `1 - ℙ_p(S)`): the square of the sum of the
influences times `p (1 - p)` is at most `n ℙ_p(S) (1 - ℙ_p(S))`. -/
theorem IsUpperSet.mul_sq_sum_setBernoulli_real_pivotalSet_le (hS : IsUpperSet S) (u : Finset ι)
    (p : I) :
    (p : ℝ) * (1 - p) * (∑ i ∈ u, setBer((u : Set ι), p).real (pivotalSet S i)) ^ 2 ≤
      #u * (setBer((u : Set ι), p).real S * (1 - setBer((u : Set ι), p).real S)) := by
  simpa only [hS.setBernoulli_real_insert_sub_sdiff] using
    mul_sq_sum_setBernoulli_real_insert_sub_le S u p

open Filter in
/-- **The squared influences of the simple majority** (Boucheron, Lugosi and Massart, remark after
Corollary 9.12): for `2 m + 1` points and `p = 1 / 2` their sum tends to `2 / π`. The book states
the limit `(2 / π) ^ 2`, which is a misprint. -/
theorem ProbabilityTheory.tendsto_sum_sq_pivotalSet_majority :
    Tendsto (fun m : ℕ ↦ ∑ i ∈ range (2 * m + 1),
      setBer(((range (2 * m + 1) : Finset ℕ) : Set ℕ), half).real
        (pivotalSet {s | (m : ℕ∞) < s.encard} i) ^ 2) atTop (nhds (2 / Real.pi)) := by
  have hhalf : ((half : I) : ℝ) = 1 / 2 := by norm_num
  have heq (m : ℕ) (hm : m ≠ 0) : (2 + 1 / (m : ℝ)) / Real.pi *
      ((m.centralBinom : ℝ) * √(Real.pi * m) / 4 ^ m) ^ 2 = ∑ i ∈ range (2 * m + 1),
      setBer(((range (2 * m + 1) : Finset ℕ) : Set ℕ), half).real
        (pivotalSet {s | (m : ℕ∞) < s.encard} i) ^ 2 := by
    have h4 : (4 : ℝ) ^ m = 2 ^ m * 2 ^ m := by rw [← mul_pow]; norm_num
    have hm' : (m : ℝ) ≠ 0 := mod_cast hm
    have hI (i) (hi : i ∈ range (2 * m + 1)) :
        setBer(((range (2 * m + 1) : Finset ℕ) : Set ℕ), half).real
          (pivotalSet {s | (m : ℕ∞) < s.encard} i) ^ 2 = (m.centralBinom / 4 ^ m) ^ 2 := by
      rw [setBernoulli_real_pivotalSet_setOf_lt_encard hi m half, card_range, hhalf, sub_half]
      rw [Nat.add_sub_cancel, show 2 * m - m = m by omega, ← Nat.centralBinom_eq_two_mul_choose]
      rw [one_div_pow, h4]
      field_simp
    rw [sum_congr rfl hI, sum_const, card_range, nsmul_eq_mul]
    rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    push_cast
    field_simp
  have h1 : Tendsto (fun m : ℕ ↦ 2 + 1 / (m : ℝ)) atTop (nhds 2) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.const_add (2 : ℝ)
  have h2 := (h1.div_const Real.pi).mul
    (Nat.tendsto_centralBinom_mul_sqrt_pi_mul_div_four_pow.pow 2)
  rw [one_pow, mul_one] at h2
  exact h2.congr' ((eventually_ne_atTop 0).mono heq)
