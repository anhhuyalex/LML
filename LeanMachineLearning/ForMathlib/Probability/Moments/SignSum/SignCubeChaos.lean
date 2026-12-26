/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Polynomials on the sign cube: orthonormality and the fourth moment

On the finite cube `κ → ℤˣ` with the uniform average `𝔼 u`, the Walsh characters
`walsh S u = ∏ k ∈ S, u k` are orthonormal, so for `P u = ∑ S ∈ F, c S * walsh S u` we have
`𝔼 P² = ∑ c S²` (`expect_sq_sum_walsh`). The Bonami hypercontractive bound is proved by induction on
the variables: `√(𝔼 P⁴) ≤ ∑ S, 3 ^ |S| c S²` (`sqrt_expect_pow_four_sum_walsh_le`), the induction
step being `√𝔼 (p + ε q)⁴ ≤ √𝔼 p⁴ + 3 √𝔼 q⁴`. For a polynomial of degree at most `2` this gives
`𝔼 P⁴ ≤ 81 (𝔼 P²)²` (Talagrand, (4.107) and the proof of Lemma 4.3.12).
-/

@[expose] public section

open Finset

namespace ProbabilityTheory

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The Walsh character `∏ k ∈ S, u k` of a sign vector. -/
def walsh (S : Finset κ) (u : κ → ℤˣ) : ℝ := ∏ k ∈ S, ((u k : ℤ) : ℝ)

omit [Fintype κ] [DecidableEq κ] in
theorem walsh_mul_self (S : Finset κ) (u : κ → ℤˣ) : walsh S u * walsh S u = 1 := by
  rw [walsh, ← prod_mul_distrib]
  exact prod_eq_one fun k _ => Int.cast_units_mul_self _

omit [Fintype κ] in
/-- Walsh characters multiply by the symmetric difference of the sets. -/
theorem walsh_mul_walsh (S T : Finset κ) (u : κ → ℤˣ) :
    walsh S u * walsh T u = walsh (symmDiff S T) u := by
  have h : walsh (S ∩ T) u * walsh (S ∩ T) u = 1 := walsh_mul_self _ _
  simp only [walsh] at h ⊢
  have hsplit : S ∪ T = symmDiff S T ∪ (S ∩ T) := (symmDiff_sup_inf S T).symm
  rw [← prod_union_inter, hsplit,
    prod_union (by simpa [disjoint_iff] using disjoint_symmDiff_inf S T), mul_assoc, h, mul_one]

omit [Fintype κ] in
/-- Flipping the sign of coordinate `a` multiplies `walsh S` by `-1` if `a ∈ S`. -/
theorem walsh_update_neg (S : Finset κ) (a : κ) (u : κ → ℤˣ) :
    walsh S (Function.update u a (-(u a))) = (if a ∈ S then -1 else 1) * walsh S u := by
  have h : ∀ k, (((Function.update u a (-(u a)) k : ℤˣ) : ℤ) : ℝ) =
      (if k = a then -1 else 1) * ((u k : ℤ) : ℝ) := fun k => by
    by_cases hk : k = a
    · subst hk; simp
    · simp [hk]
  rw [walsh, walsh, prod_congr rfl fun k _ => h k, prod_mul_distrib, prod_ite_eq']

omit [Fintype κ] in
theorem walsh_update_neg_of_notMem {S : Finset κ} {a : κ} (ha : a ∉ S) (u : κ → ℤˣ) :
    walsh S (Function.update u a (-(u a))) = walsh S u := by
  simp [walsh_update_neg, ha]

/-- A function that is odd under flipping coordinate `a` has mean zero; it may take values in any
`ℚ≥0`-module that is an additive group. -/
theorem expect_eq_zero_of_update_neg {M : Type*} [AddCommGroup M] [Module ℚ≥0 M]
    {h : (κ → ℤˣ) → M} (a : κ)
    (hodd : ∀ u, h (Function.update u a (-(u a))) = -h u) : univ.expect h = 0 := by
  have hinv : Function.Involutive fun u : κ → ℤˣ => Function.update u a (-(u a)) := fun u => by
    funext k
    by_cases hk : k = a
    · subst hk; simp
    · simp [Function.update_of_ne hk]
  have h1 : (univ.expect fun u => h (Function.update u a (-(u a)))) = univ.expect h :=
    Fintype.expect_equiv (hinv.toPerm _) _ _ fun u => rfl
  have h2 : (univ.expect fun u => h (Function.update u a (-(u a)))) = -univ.expect h := by
    simp_rw [hodd, Finset.expect_neg_distrib]
  rw [h1] at h2
  have h3 : (2 : ℚ≥0) • univ.expect h = 0 := by
    rw [two_smul]; nth_rewrite 1 [h2]; exact neg_add_cancel _
  rw [← inv_smul_smul₀ (two_ne_zero : (2 : ℚ≥0) ≠ 0) (univ.expect h), h3, smul_zero]

/-- **Orthonormality of Walsh characters.** -/
theorem expect_walsh_mul_walsh (S T : Finset κ) :
    univ.expect (fun u : κ → ℤˣ => walsh S u * walsh T u) = if S = T then 1 else 0 := by
  by_cases hST : S = T
  · subst hST
    simp [walsh_mul_self]
  · rw [show (if S = T then (1 : ℝ) else 0) = 0 by simp [hST]]
    obtain ⟨a, ha⟩ : ∃ a, ¬(a ∈ S ↔ a ∈ T) := by
      by_contra hcon
      push Not at hcon
      exact hST (Finset.ext hcon)
    refine expect_eq_zero_of_update_neg a fun u => ?_
    simp only [walsh_update_neg]
    by_cases h1 : a ∈ S <;> by_cases h2 : a ∈ T <;> simp_all

/-- **Second moment of a sign polynomial.** -/
theorem expect_sq_sum_walsh (F : Finset (Finset κ)) (c : Finset κ → ℝ) :
    univ.expect (fun u : κ → ℤˣ => (∑ S ∈ F, c S * walsh S u) ^ 2) = ∑ S ∈ F, c S ^ 2 := by
  have h : ∀ u : κ → ℤˣ, (∑ S ∈ F, c S * walsh S u) ^ 2 =
      ∑ S ∈ F, ∑ T ∈ F, c S * c T * (walsh S u * walsh T u) := fun u => by
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun S _ => sum_congr rfl fun T _ => by ring
  simp_rw [h]
  rw [Finset.expect_sum_comm]
  simp_rw [Finset.expect_sum_comm (s := (univ : Finset (κ → ℤˣ))) (t := F), ← mul_expect,
    expect_walsh_mul_walsh]
  refine sum_congr rfl fun S hS => ?_
  rw [sum_eq_single S]
  · simp [sq]
  · intro T _ hTS
    simp [Ne.symm hTS]
  · intro hS'; exact absurd hS hS'

/-- **The two-point step of Bonami's inequality:** if `p` and `q` do not depend on the sign `u a`,
then `√(𝔼 (p + u a * q)⁴) ≤ √(𝔼 p⁴) + 3 √(𝔼 q⁴)`. -/
theorem sqrt_expect_add_mul_pow_four_le {a : κ} {p q : (κ → ℤˣ) → ℝ}
    (hpflip : ∀ u, p (Function.update u a (-(u a))) = p u)
    (hqflip : ∀ u, q (Function.update u a (-(u a))) = q u) :
    Real.sqrt (univ.expect fun u : κ → ℤˣ => (p u + ((u a : ℤ) : ℝ) * q u) ^ 4) ≤
      Real.sqrt (univ.expect fun u => p u ^ 4) + 3 * Real.sqrt (univ.expect fun u => q u ^ 4) := by
  have hexp : ∀ u, (p u + ((u a : ℤ) : ℝ) * q u) ^ 4 =
      p u ^ 4 + 6 * (p u ^ 2 * q u ^ 2) + q u ^ 4 +
        ((u a : ℤ) : ℝ) * (4 * p u ^ 3 * q u + 4 * p u * q u ^ 3) := fun u => by
    have he : ((u a : ℤ) : ℝ) ^ 2 = 1 := by rw [sq]; exact Int.cast_units_mul_self _
    linear_combination (6 * p u ^ 2 * q u ^ 2 + 4 * p u * q u ^ 3 * ((u a : ℤ) : ℝ) +
      q u ^ 4 * (((u a : ℤ) : ℝ) ^ 2 + 1)) * he
  have hodd : univ.expect (fun u : κ → ℤˣ => ((u a : ℤ) : ℝ) *
      (4 * p u ^ 3 * q u + 4 * p u * q u ^ 3)) = 0 := by
    refine expect_eq_zero_of_update_neg a fun u => ?_
    simp only [hpflip, hqflip, Function.update_self, Units.val_neg, Int.cast_neg]
    ring
  have hmain : univ.expect (fun u : κ → ℤˣ => (p u + ((u a : ℤ) : ℝ) * q u) ^ 4) =
      univ.expect (fun u => p u ^ 4) + 6 * univ.expect (fun u => p u ^ 2 * q u ^ 2) +
        univ.expect (fun u => q u ^ 4) := by
    simp_rw [hexp]
    rw [Finset.expect_add_distrib, Finset.expect_add_distrib, Finset.expect_add_distrib,
      ← Finset.mul_expect, hodd]
    ring
  have hcs : (univ.expect fun u : κ → ℤˣ => p u ^ 2 * q u ^ 2) ^ 2 ≤
      univ.expect (fun u => p u ^ 4) * univ.expect (fun u => q u ^ 4) := by
    have := Finset.expect_mul_sq_le_sq_mul_sq (univ : Finset (κ → ℤˣ)) (fun u => p u ^ 2)
      fun u => q u ^ 2
    simpa only [← pow_mul] using this
  have hp4 : 0 ≤ univ.expect fun u : κ → ℤˣ => p u ^ 4 :=
    Finset.expect_nonneg fun u _ => by positivity
  have hq4 : 0 ≤ univ.expect fun u : κ → ℤˣ => q u ^ 4 :=
    Finset.expect_nonneg fun u _ => by positivity
  set x := Real.sqrt (univ.expect fun u : κ → ℤˣ => p u ^ 4) with hx
  set y := Real.sqrt (univ.expect fun u : κ → ℤˣ => q u ^ 4) with hy
  have hx2 : x ^ 2 = univ.expect fun u : κ → ℤˣ => p u ^ 4 := Real.sq_sqrt hp4
  have hy2 : y ^ 2 = univ.expect fun u : κ → ℤˣ => q u ^ 4 := Real.sq_sqrt hq4
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hw : univ.expect (fun u : κ → ℤˣ => p u ^ 2 * q u ^ 2) ≤ x * y :=
    (le_abs_self _).trans (abs_le_of_sq_le_sq (by rw [mul_pow, hx2, hy2]; exact hcs)
      (mul_nonneg hx0 hy0))
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [hmain, ← hx2, ← hy2]
  nlinarith [mul_nonneg hx0 hy0, sq_nonneg y]

/-- **Bonami's inequality on the sign cube (induction step form).** For
`P u = ∑ S ∈ T.powerset, c S * walsh S u`, `√(𝔼 P⁴) ≤ ∑ S ∈ T.powerset, 3 ^ |S| c S²`. -/
theorem sqrt_expect_pow_four_sum_walsh_le (T : Finset κ) (c : Finset κ → ℝ) :
    Real.sqrt (univ.expect fun u : κ → ℤˣ => (∑ S ∈ T.powerset, c S * walsh S u) ^ 4) ≤
      ∑ S ∈ T.powerset, 3 ^ S.card * c S ^ 2 := by
  induction T using Finset.induction_on generalizing c with
  | empty =>
    simp only [powerset_empty, sum_singleton, walsh, prod_empty, mul_one, card_empty, pow_zero,
      one_mul, expect_const univ_nonempty]
    rw [show c ∅ ^ 4 = (c ∅ ^ 2) ^ 2 by ring]
    exact (Real.sqrt_sq (sq_nonneg _)).le
  | insert a T haT ih =>
    set p : (κ → ℤˣ) → ℝ := fun u => ∑ S ∈ T.powerset, c S * walsh S u with hp
    set q : (κ → ℤˣ) → ℝ := fun u => ∑ S ∈ T.powerset, c (insert a S) * walsh S u with hq
    have hP : ∀ u, ∑ S ∈ (insert a T).powerset, c S * walsh S u =
        p u + ((u a : ℤ) : ℝ) * q u := fun u => by
      rw [sum_powerset_insert haT, hq, mul_sum]
      congr 1
      refine sum_congr rfl fun S hS => ?_
      have haS : a ∉ S := fun h => haT (mem_powerset.1 hS h)
      rw [walsh, walsh, prod_insert haS]
      ring
    have hpflip : ∀ u, p (Function.update u a (-(u a))) = p u := fun u =>
      sum_congr rfl fun S hS => by
        rw [walsh_update_neg_of_notMem fun h => haT (mem_powerset.1 hS h)]
    have hqflip : ∀ u, q (Function.update u a (-(u a))) = q u := fun u =>
      sum_congr rfl fun S hS => by
        rw [walsh_update_neg_of_notMem fun h => haT (mem_powerset.1 hS h)]
    have hsq := sqrt_expect_add_mul_pow_four_le hpflip hqflip
    simp_rw [hP]
    have hw3 : ∑ S ∈ (insert a T).powerset, 3 ^ S.card * c S ^ 2 =
        ∑ S ∈ T.powerset, 3 ^ S.card * c S ^ 2 +
          3 * ∑ S ∈ T.powerset, 3 ^ S.card * c (insert a S) ^ 2 := by
      rw [sum_powerset_insert haT, mul_sum]
      congr 1
      refine sum_congr rfl fun S hS => ?_
      have haS : a ∉ S := fun h => haT (mem_powerset.1 hS h)
      rw [card_insert_of_notMem haS, pow_succ]
      ring
    rw [hw3]
    refine hsq.trans ?_
    have h1 := ih c
    have h2 := ih fun S => c (insert a S)
    linarith

end ProbabilityTheory
