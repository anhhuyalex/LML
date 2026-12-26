/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.JordanWigner
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NoncommRing

/-!
# Product states of fermion pairs

For two families of modes `u p`, `v p` and coefficients `c p`, the *pair state* is
`∏ p, (c p 0 + c p 1 c†(u p) c†(v p))` applied to the vacuum. The factors commute, so the product
needs no order. This is the form of the states on which a translation-invariant quadratic fermion
Hamiltonian acts one pair at a time.

## Main results

* `Matrix.commute_fermionPairFactor`: the factors commute.
* `Matrix.diagonal_pow_card_mulVec_fermionPairState`: the weight `t ^ N` multiplies every
  coefficient `c p 1` by `t ^ 2`.
* `Matrix.fermionPairState_apply_empty`: the vacuum component is `∏ p, c p 0`.
* `Matrix.mulVec_fermionPairState_of_commute`: an operator that commutes with all factors but one
  acts on that factor alone.

## References

* T. D. Schultz, D. C. Mattis, E. H. Lieb, *Two-dimensional Ising model as a soluble problem of
  many fermions*, Rev. Mod. Phys. 36 (1964), 856–871.
* The statements correspond to `p2U_ferm_T_W`, `p2U_ferm_W_entry` and `p2U_ferm_H_W` of
  <https://github.com/DavetheSlayer/3d-ising-formalization-evidence> at commit
  `3c6e9293e33e4cb5f704ebbdc4cbae9515d0adb4`, file `Ising/PaperII/Planar/Onsager/FermiStates.lean`,
  whose authors agreed to the reuse. Here the modes are arbitrary.
-/

public section

open Finset

namespace Matrix

variable {ι κ R : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq κ] [CommRing R]
  (u v : κ → ι → R)

local notation "C†" => Fintype.linearCombination R (fermionCreation R)

omit [DecidableEq κ] in
/-- Pair factors `x + y c†(u p) c†(v p)` of any modes commute. -/
theorem commute_fermionPairFactor (c : κ → Fin 2 → R) (p r : κ) :
    Commute (c p 0 • 1 + c p 1 • (C† (u p) * C† (v p)))
      (c r 0 • 1 + c r 1 • (C† (u r) * C† (v r))) := by
  have h (x y : ι → R) : C† x * C† y = -(C† y * C† x) :=
    eq_neg_of_add_eq_zero_left (linearCombination_fermionCreation_mul_add_mul_swap x y)
  have h1 (x y w : ι → R) : C† w * (C† x * C† y) = C† x * C† y * C† w := by
    rw [← mul_assoc, h w x, neg_mul, mul_assoc, h w y, mul_neg, neg_neg, ← mul_assoc]
  have h2 : Commute (C† (u p) * C† (v p)) (C† (u r) * C† (v r)) := by
    refine Eq.symm ?_
    change C† (u r) * C† (v r) * (C† (u p) * C† (v p)) =
      C† (u p) * C† (v p) * (C† (u r) * C† (v r))
    rw [mul_assoc, h1, ← mul_assoc (C† (u r)), h1, mul_assoc]
  exact ((Commute.one_left _).smul_left _).add_left <|
    (((Commute.one_right _).smul_right _).add_right ((h2.smul_left _).smul_right _))

omit [DecidableEq κ] in
theorem pairwise_commute_fermionPairFactor (c : κ → Fin 2 → R) (s : Finset κ) :
    (s : Set κ).Pairwise (Function.onFun Commute fun p ↦
      c p 0 • (1 : Matrix (Finset ι) (Finset ι) R) + c p 1 • (C† (u p) * C† (v p))) :=
  fun p _ r _ _ ↦ commute_fermionPairFactor u v c p r

/-- The weight `t ^ N` passes a pair of creation operators at the price `t ^ 2`. -/
theorem diagonal_pow_card_mul_fermionPair (t : R) (x y : ι → R) :
    diagonal (fun S : Finset ι ↦ t ^ #S) * (C† x * C† y) =
      t ^ 2 • (C† x * C† y * diagonal (fun S : Finset ι ↦ t ^ #S)) := by
  have h (w : ι → R) : diagonal (fun S : Finset ι ↦ t ^ #S) * C† w =
      t • (C† w * diagonal (fun S : Finset ι ↦ t ^ #S)) := by
    simp only [Fintype.linearCombination_apply, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, diagonal_pow_card_mul_fermionCreation, Finset.smul_sum,
      smul_comm t]
  rw [← Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.mul_assoc, h, Matrix.mul_smul, smul_smul,
    ← Matrix.mul_assoc, sq]

omit [DecidableEq κ] in
/-- The vacuum component of the pair state is `∏ p, c p 0`. -/
theorem fermionPairState_apply_empty (s : Finset κ) (c : κ → Fin 2 → R) :
    (s.noncommProd (fun p ↦ c p 0 • 1 + c p 1 • (C† (u p) * C† (v p)))
        (pairwise_commute_fermionPairFactor u v c _) *ᵥ Pi.single ∅ 1) ∅ =
      ∏ p ∈ s, c p 0 := by
  have hrow (x : ι → R) (w : Finset ι → R) : (C† x *ᵥ w) ∅ = 0 := by
    refine sum_eq_zero fun S _ ↦ ?_
    change C† x ∅ S * w S = 0
    have : C† x ∅ S = 0 := by
      rw [Fintype.linearCombination_apply, Matrix.sum_apply]
      refine sum_eq_zero fun i _ ↦ ?_
      simp [fermionCreation_apply, eq_comm (a := (∅ : Finset ι))]
    rw [this, zero_mul]
  induction s using Finset.cons_induction with
  | empty => rw [Finset.noncommProd_empty, one_mulVec, Pi.single_eq_same, prod_empty]
  | cons a s ha ih =>
    rw [Finset.noncommProd_cons, prod_cons, ← mulVec_mulVec, add_mulVec,
      Pi.add_apply, smul_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul, hrow, mul_zero, add_zero, ih]

omit [DecidableEq κ] in
/-- **The weight `t ^ N` on a pair state** multiplies every `c p 1` by `t ^ 2`. -/
theorem diagonal_pow_card_mulVec_fermionPairState (t : R) (s : Finset κ) (c : κ → Fin 2 → R) :
    diagonal (fun S : Finset ι ↦ t ^ #S) *ᵥ
        (s.noncommProd (fun p ↦ c p 0 • 1 + c p 1 • (C† (u p) * C† (v p)))
          (pairwise_commute_fermionPairFactor u v c _) *ᵥ Pi.single ∅ 1) =
      s.noncommProd (fun p ↦ c p 0 • 1 + (t ^ 2 * c p 1) • (C† (u p) * C† (v p)))
          (pairwise_commute_fermionPairFactor u v (fun p ↦ ![c p 0, t ^ 2 * c p 1]) s) *ᵥ
        Pi.single ∅ 1 := by
  have hvac : diagonal (fun S : Finset ι ↦ t ^ #S) *ᵥ Pi.single ∅ 1 = Pi.single ∅ 1 := by
    rw [diagonal_mulVec_single, card_empty, pow_zero, one_mul]
  induction s using Finset.cons_induction with
  | empty => exact (congrArg _ (one_mulVec _)).trans (hvac.trans (one_mulVec _).symm)
  | cons a s ha ih =>
    have hf : diagonal (fun S : Finset ι ↦ t ^ #S) *
          (c a 0 • 1 + c a 1 • (C† (u a) * C† (v a))) =
        (c a 0 • 1 + (t ^ 2 * c a 1) • (C† (u a) * C† (v a))) *
          diagonal (fun S : Finset ι ↦ t ^ #S) := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, diagonal_pow_card_mul_fermionPair,
        smul_smul, mul_comm (c a 1)]
    have h := Finset.noncommProd_cons s a (fun p ↦ c p 0 • (1 : Matrix (Finset ι) (Finset ι) R) +
        (t ^ 2 * c p 1) • (C† (u p) * C† (v p))) ha
      (pairwise_commute_fermionPairFactor u v (fun p ↦ ![c p 0, t ^ 2 * c p 1]) (cons a s ha))
    simp only [Finset.noncommProd_cons]
    rw [← mulVec_mulVec, mulVec_mulVec, hf, ← mulVec_mulVec, ih, mulVec_mulVec]
    exact (congrArg (· *ᵥ Pi.single ∅ 1) h).symm

/-- **One pair at a time.** If `H` commutes with every factor except the one of `q`, and replaces
the coefficients of that factor by `d` on the vacuum, then it replaces `c q` by `d` in the whole
pair state. -/
theorem mulVec_fermionPairState_of_commute (s : Finset κ) (c : κ → Fin 2 → R) {q : κ}
    (hq : q ∈ s) (d : Fin 2 → R) (H : Matrix (Finset ι) (Finset ι) R)
    (hH : ∀ p ∈ s, p ≠ q → Commute H (c p 0 • 1 + c p 1 • (C† (u p) * C† (v p))))
    (hd : H *ᵥ ((c q 0 • 1 + c q 1 • (C† (u q) * C† (v q))) *ᵥ Pi.single ∅ 1) =
      (d 0 • 1 + d 1 • (C† (u q) * C† (v q))) *ᵥ Pi.single ∅ 1) :
    H *ᵥ (s.noncommProd (fun p ↦ c p 0 • 1 + c p 1 • (C† (u p) * C† (v p)))
        (pairwise_commute_fermionPairFactor u v c _) *ᵥ Pi.single ∅ 1) =
      s.noncommProd (fun p ↦ (Function.update c q d) p 0 • 1 +
          (Function.update c q d) p 1 • (C† (u p) * C† (v p)))
        (pairwise_commute_fermionPairFactor u v (Function.update c q d) s) *ᵥ
        Pi.single ∅ 1 := by
  have hrest : ∀ p ∈ s.erase q,
      (Function.update c q d) p 0 • (1 : Matrix (Finset ι) (Finset ι) R) +
        (Function.update c q d) p 1 • (C† (u p) * C† (v p)) =
      c p 0 • 1 + c p 1 • (C† (u p) * C† (v p)) := fun p hp ↦ by
    rw [Function.update_of_ne (ne_of_mem_erase hp)]
  have h1 := Finset.noncommProd_erase_mul s hq
    (fun p ↦ c p 0 • (1 : Matrix (Finset ι) (Finset ι) R) + c p 1 • (C† (u p) * C† (v p)))
    (pairwise_commute_fermionPairFactor u v c s)
  have h2 := Finset.noncommProd_erase_mul s hq
    (fun p ↦ (Function.update c q d) p 0 • (1 : Matrix (Finset ι) (Finset ι) R) +
      (Function.update c q d) p 1 • (C† (u p) * C† (v p)))
    (pairwise_commute_fermionPairFactor u v (Function.update c q d) s)
  have h3 := Finset.noncommProd_congr rfl hrest
    ((pairwise_commute_fermionPairFactor u v (Function.update c q d) s).mono (erase_subset q s))
  have hH' := (Finset.noncommProd_commute (s.erase q) _
    ((pairwise_commute_fermionPairFactor u v c s).mono (erase_subset q s)) H fun p hp ↦
      hH p (mem_of_mem_erase hp) (ne_of_mem_erase hp)).eq
  refine (congrArg (fun M ↦ H *ᵥ (M *ᵥ _)) h1.symm).trans
    (Eq.trans ?_ (congrArg (· *ᵥ _) h2))
  refine Eq.trans ?_ (congrArg (fun M ↦ (M * _) *ᵥ _) h3).symm
  rw [Function.update_self, ← mulVec_mulVec, mulVec_mulVec _ H, hH', ← mulVec_mulVec, hd,
    mulVec_mulVec]

end Matrix
