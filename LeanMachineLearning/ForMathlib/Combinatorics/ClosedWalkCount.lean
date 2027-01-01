/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.DombRecurrence
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Counting closed walks

A *closed word* of length `m` for steps `f : α → G` in an additive group is `w : Fin m → α` with
`∑ j, f (w j) = 0`. For steps on a disjoint union `α ⊕ β` moving in the two factors of `G × H`, the
numbers of closed words are the binomial convolution of those of the factors. Hence the numbers of
closed walks on `ℤ`, `ℤ²`, `ℤ³` of length `2n` are `(2n choose n)`, `(2n choose n)²` and
`(2n choose n) ∑ k, (n choose k)² (2k choose k)`.

## References

* Li, Li, Qi and Sun, arXiv:2612.02396, Appendix D.1: the walk series of `ℤ³`.
-/

public section

open Finset AddMonoidAlgebra

namespace Nat

variable {α α' β G G' H : Type*} [Fintype α] [Fintype α'] [Fintype β] [AddCommMonoid G]
  [AddCommMonoid G'] [AddCommMonoid H] [DecidableEq G] [DecidableEq G'] [DecidableEq H]

/-- The number of words of length `m` for the steps `f` with sum `x`. -/
local notation "N[" f ", " m ", " x "]" =>
  (Finset.card (Finset.filter (fun w : Fin m → _ ↦ ∑ j, f (w j) = x) Finset.univ))

set_option quotPrecheck false in
/-- The steps of the lattice `ℤ ^ d`: `true` goes backwards. -/
local notation "step[" d "]" =>
  (fun p : Fin d × Bool ↦ if p.2 then -(Pi.single p.1 1 : Fin d → ℤ) else Pi.single p.1 1)

/-- The numbers of words with a given sum are unchanged by renaming the letters and by an
injective homomorphism of the group. -/
theorem card_words_sum_eq_comp (e : α' ≃ α) (φ : G →+ G') (hφ : Function.Injective φ) (f : α → G)
    (m : ℕ) (x : G) : N[fun a ↦ φ (f (e a)), m, φ x] = N[f, m, x] := by
  refine card_equiv (Equiv.piCongrRight fun _ ↦ e) fun w ↦ ?_
  simp [← map_sum, hφ.eq_iff]

/-- The power of a sum of monomials is the sum over words of the monomials of their sums. -/
private lemma sum_single_one_pow {γ M : Type*} [Fintype γ] [AddCommMonoid M] (s : γ → M) (k : ℕ) :
    (∑ c, single (s c) (1 : ℕ)) ^ k = ∑ w : Fin k → γ, single (∑ i, s (w i)) 1 := by
  classical
  rw [sum_pow', Fintype.piFinset_univ]
  simp [prod_single]

/-- **Words for independent steps**: a word on `α ⊕ β` shuffles a word on `α` with one on `β`, so
the numbers of words with a given sum are a binomial convolution. -/
theorem card_words_sum_eq_sumElim (f : α → G) (g : β → H) (m : ℕ) (x : G) (y : H) :
    N[Sum.elim (fun a ↦ (f a, (0 : H))) (fun b ↦ ((0 : G), g b)), m, (x, y)] =
      ∑ j ∈ range (m + 1), m.choose j * N[f, j, x] * N[g, m - j, y] := by
  set P : AddMonoidAlgebra ℕ (G × H) := ∑ a, single (f a, 0) 1 with hP
  set Q : AddMonoidAlgebra ℕ (G × H) := ∑ b, single (0, g b) 1 with hQ
  have htot : P + Q =
      ∑ c : α ⊕ β, single (Sum.elim (fun a ↦ (f a, (0 : H))) (fun b ↦ ((0 : G), g b)) c)
        (1 : ℕ) := by
    rw [Fintype.sum_sum_type]
    simp [hP, hQ]
  have hleft : ((P + Q) ^ m).coeff (x, y) =
      N[Sum.elim (fun a ↦ (f a, (0 : H))) (fun b ↦ ((0 : G), g b)), m, (x, y)] := by
    rw [htot, sum_single_one_pow, coeff_sum, sum_apply]
    simp only [coeff_single, Finsupp.single_apply, sum_boole, cast_id]
    exact congrArg card (filter_congr fun _ _ ↦ by simp [eq_comm])
  have hterm (j k : ℕ) : (P ^ j * Q ^ k).coeff (x, y) = N[f, j, x] * N[g, k, y] := by
    rw [hP, hQ, sum_single_one_pow, sum_single_one_pow, sum_mul_sum, ← sum_product', coeff_sum,
      sum_apply]
    simp only [single_mul_single, mul_one, coeff_single, Finsupp.single_apply]
    rw [sum_boole, cast_id, ← card_product, ← filter_product, univ_product_univ]
    congr 1
    ext p
    simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, eq_comm]
  rw [← hleft, add_pow, coeff_sum, sum_apply]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm (P ^ j * Q ^ (m - j)), ← nsmul_eq_mul, coeff_smul, smul_apply, hterm,
    smul_eq_mul, mul_assoc]

/-- **The closed walks of `ℤ`**: half of the steps go backwards. -/
theorem card_closedWords_bool (m : ℕ) :
    N[fun b : Bool ↦ if b then (-1 : ℤ) else 1, m, 0] = if Even m then m.choose (m / 2) else 0 := by
  have hsum (w : Fin m → Bool) :
      ∑ j, (if w j then (-1 : ℤ) else 1) = m - 2 * #(univ.filter fun j ↦ w j = true) := by
    have h (j : Fin m) : (if w j then (-1 : ℤ) else 1) = 1 - 2 * (if w j = true then 1 else 0) := by
      split_ifs <;> simp_all
    simp only [h, sum_sub_distrib, ← mul_sum, sum_boole]
    simp
  have hcard : N[fun b : Bool ↦ if b then (-1 : ℤ) else 1, m, 0] =
      #((univ : Finset (Fin m)).powerset.filter fun s ↦ 2 * #s = m) := by
    refine card_bij' (fun w _ ↦ univ.filter fun j ↦ w j = true) (fun s _ j ↦ decide (j ∈ s))
      (fun w hw ↦ ?_) (fun s hs ↦ ?_) (fun w _ ↦ by simp) (fun s _ ↦ by simp)
    · simp only [mem_filter, mem_univ, true_and, hsum] at hw
      simp only [mem_filter, mem_powerset, subset_univ, true_and]
      lia
    · simp only [mem_filter, mem_powerset, subset_univ, true_and] at hs
      simp only [mem_filter, mem_univ, true_and, hsum, decide_eq_true_eq, filter_mem_eq_inter,
        univ_inter]
      lia
  rw [hcard]
  split_ifs with hm
  · obtain ⟨k, rfl⟩ := hm.two_dvd
    rw [show 2 * k / 2 = k by lia]
    have := card_powersetCard k (univ : Finset (Fin (2 * k)))
    rw [card_fin, powersetCard_eq_filter] at this
    rw [← this]
    exact congrArg card (filter_congr fun s _ ↦ by lia)
  · rw [card_eq_zero, filter_eq_empty_iff]
    exact fun s _ h ↦ hm ⟨#s, by lia⟩

/-- **Closed walks of `ℤ ^ (d + 1)`** from those of `ℤ ^ d` and `ℤ`. -/
theorem card_closedWalks_succ (d m : ℕ) :
    N[step[d + 1], m, 0] = ∑ j ∈ range (m + 1), m.choose j * N[step[d], j, 0] *
      N[fun b : Bool ↦ if b then (-1 : ℤ) else 1, m - j, 0] := by
  rw [← card_words_sum_eq_sumElim step[d] (fun b : Bool ↦ if b then (-1 : ℤ) else 1),
    Prod.mk_zero_zero]
  set e : Fin (d + 1) × Bool ≃ (Fin d × Bool) ⊕ Bool :=
    (Equiv.prodCongr finSumFinEquiv.symm (Equiv.refl _)).trans
      ((Equiv.sumProdDistrib _ _ _).trans (Equiv.sumCongr (Equiv.refl _) (Equiv.uniqueProd _ _)))
  set φ : (Fin d → ℤ) × ℤ →+ (Fin (d + 1) → ℤ) :=
    { toFun := fun p ↦ Fin.snoc p.1 p.2
      map_zero' := by
        ext i
        refine Fin.lastCases (by simp) (fun i ↦ by simp) i
      map_add' := fun p q ↦ by
        ext i
        refine Fin.lastCases (by simp) (fun i ↦ by simp) i } with hφ
  have hinj : Function.Injective φ := fun p q h ↦
    Prod.ext (by simpa [hφ] using congrArg Fin.init h)
      (by simpa [hφ] using congrFun h (Fin.last d))
  have hstep : step[d + 1] = fun a ↦
      φ (Sum.elim (fun p ↦ (step[d] p, 0)) (fun b ↦ (0, if b then (-1 : ℤ) else 1)) (e a)) := by
    funext p
    obtain ⟨i, b⟩ := p
    refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> ext j <;> refine Fin.lastCases ?_ (fun j ↦ ?_) j <;>
      cases b <;> simp [e, hφ, Pi.single_apply, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]
  rw [hstep, ← map_zero φ]
  exact card_words_sum_eq_comp e φ hinj _ m 0
/-- The binomial coefficient of a shuffle of two balanced words. -/
private lemma choose_two_mul_mul_centralBinom {k i : ℕ} (hi : i ≤ k) :
    (2 * k).choose (2 * i) * i.centralBinom * (k - i).centralBinom =
      k.centralBinom * k.choose i ^ 2 := by
  have h2 : 2 * k - 2 * i = 2 * (k - i) := by lia
  have hc (m : ℕ) : (m.centralBinom : ℚ) = (2 * m).factorial / (m.factorial * m.factorial) := by
    rw [centralBinom_eq_two_mul_choose, cast_choose ℚ (by lia), show 2 * m - m = m by lia]
  have h : ((2 * k).choose (2 * i) * i.centralBinom * (k - i).centralBinom : ℚ) =
      k.centralBinom * (k.choose i : ℚ) ^ 2 := by
    rw [cast_choose ℚ (by lia : 2 * i ≤ 2 * k), cast_choose ℚ hi, hc, hc, hc, h2]
    have h0 (m : ℕ) : (m.factorial : ℚ) ≠ 0 := mod_cast m.factorial_ne_zero
    field_simp
  exact_mod_cast h

/-- A sum whose odd terms vanish. -/
private lemma sum_range_two_mul_add_one {M : Type*} [AddCommMonoid M] (F : ℕ → M) (k : ℕ)
    (hF : ∀ i < k, F (2 * i + 1) = 0) :
    ∑ j ∈ range (2 * k + 1), F j = ∑ i ∈ range (k + 1), F (2 * i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by lia, sum_range_succ, sum_range_succ,
      ih fun i hi ↦ hF i (hi.trans k.lt_succ_self), hF k k.lt_succ_self, add_zero,
      sum_range_succ _ (k + 1), show 2 * k + 1 + 1 = 2 * (k + 1) by lia]

/-- The closed walks of `ℤ ^ 1` are the balanced words. -/
theorem card_closedWalks_one (m : ℕ) :
    N[step[1], m, 0] = if Even m then m.choose (m / 2) else 0 := by
  have h0 (j : ℕ) : N[step[0], j, 0] = if j = 0 then 1 else 0 := by
    rcases j.eq_zero_or_pos with rfl | hj
    · rfl
    rw [ite_eq_right hj.ne', card_eq_zero]
    exact filter_eq_empty_iff.2 fun w _ ↦ (w ⟨0, hj⟩).1.elim0
  rw [card_closedWalks_succ, sum_eq_single 0]
  · rw [h0, ite_eq_left rfl, choose_zero_right, one_mul, one_mul, Nat.sub_zero,
    card_closedWords_bool]
  · intro j _ hj
    rw [h0, ite_eq_right hj, mul_zero, zero_mul]
  · simp

/-- **The closed walks of the square lattice**: there are `(2n choose n)²` of length `2n`. -/
theorem card_closedWalks_two (n : ℕ) : N[step[2], 2 * n, 0] = n.centralBinom ^ 2 := by
  rw [card_closedWalks_succ, sum_range_two_mul_add_one _ n fun i _ ↦ by
    rw [card_closedWalks_one, ite_eq_right (Nat.not_even_two_mul_add_one i), mul_zero, zero_mul]]
  have h (i : ℕ) (hi : i ∈ range (n + 1)) :
      (2 * n).choose (2 * i) * N[step[1], 2 * i, 0] *
          N[fun b : Bool ↦ if b then (-1 : ℤ) else 1, 2 * n - 2 * i, 0] =
        n.centralBinom * n.choose i ^ 2 := by
    have hi' : i ≤ n := by simpa [Nat.lt_succ_iff] using hi
    rw [card_closedWalks_one, card_closedWords_bool, ite_eq_left (even_two_mul i),
      show 2 * n - 2 * i = 2 * (n - i) by lia, ite_eq_left (even_two_mul _),
      Nat.mul_div_cancel_left _ two_pos, Nat.mul_div_cancel_left _ two_pos,
      ← centralBinom_eq_two_mul_choose, ← centralBinom_eq_two_mul_choose,
      choose_two_mul_mul_centralBinom hi']
  rw [sum_congr rfl h, ← mul_sum, sum_range_choose_sq, ← centralBinom_eq_two_mul_choose, sq]

/-- **The closed walks of the cubic lattice**: there are `(2n choose n) b n` of length `2n`, with
`b n = ∑ k, (n choose k)² (2k choose k)` of
`Nat.sum_choose_sq_mul_centralBinom_recurrence`. -/
theorem card_closedWalks_three (n : ℕ) :
    N[step[3], 2 * n, 0] =
      n.centralBinom * ∑ k ∈ range (n + 1), n.choose k ^ 2 * k.centralBinom := by
  rw [card_closedWalks_succ, sum_range_two_mul_add_one _ n fun i hi ↦ by
    rw [card_closedWords_bool (2 * n - (2 * i + 1)),
      ite_eq_right (Nat.not_even_iff_odd.2 ⟨n - i - 1, by lia⟩), mul_zero]]
  have h (i : ℕ) (hi : i ∈ range (n + 1)) :
      (2 * n).choose (2 * i) * N[step[2], 2 * i, 0] *
          N[fun b : Bool ↦ if b then (-1 : ℤ) else 1, 2 * n - 2 * i, 0] =
        n.centralBinom * (n.choose i ^ 2 * i.centralBinom) := by
    have hi' : i ≤ n := by simpa [Nat.lt_succ_iff] using hi
    rw [card_closedWalks_two, card_closedWords_bool, show 2 * n - 2 * i = 2 * (n - i) by lia,
      ite_eq_left (even_two_mul _), Nat.mul_div_cancel_left _ two_pos,
      ← centralBinom_eq_two_mul_choose, sq, ← mul_assoc, ← mul_assoc,
      mul_right_comm _ i.centralBinom i.centralBinom,
      mul_right_comm _ i.centralBinom (n - i).centralBinom, choose_two_mul_mul_centralBinom hi',
      mul_assoc]
  rw [sum_congr rfl h, ← mul_sum]

end Nat
