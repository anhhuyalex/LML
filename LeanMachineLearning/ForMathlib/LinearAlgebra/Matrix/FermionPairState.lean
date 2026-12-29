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
* `Matrix.fermionPairState_annihilator`: the Bogoliubov operators `c p 0 · a(w) - c p 1 · c†(v p)`,
  with `w` dual to `u p`, kill the pair state.
* `Matrix.fermionPairState_annihilator_right`: the same for `c p 0 · a(w) + c p 1 · c†(u p)`, with
  `w` dual to `v p`.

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

omit [DecidableEq κ] in
/-- An annihilator of modes orthogonal to both modes of a pair commutes with its factor. -/
private lemma commute_transpose_fermionPairFactor (w : ι → R) (c : κ → Fin 2 → R) (p : κ)
    (hu : w ⬝ᵥ u p = 0) (hv : w ⬝ᵥ v p = 0) :
    Commute (C† w)ᵀ (c p 0 • 1 + c p 1 • (C† (u p) * C† (v p))) := by
  have h (x : ι → R) (hx : w ⬝ᵥ x = 0) : (C† w)ᵀ * C† x = -(C† x * (C† w)ᵀ) :=
    eq_neg_of_add_eq_zero_left <| by
      rw [linearCombination_fermionCreation_transpose_mul_add_mul_swap, hx, zero_smul]
  have h2 : Commute (C† w)ᵀ (C† (u p) * C† (v p)) := by
    change (C† w)ᵀ * (C† (u p) * C† (v p)) = C† (u p) * C† (v p) * (C† w)ᵀ
    rw [← mul_assoc, h _ hu, neg_mul, mul_assoc, h _ hv, mul_neg, neg_neg, ← mul_assoc]
  exact ((Commute.one_right _).smul_right _).add_right (h2.smul_right _)

/-- **The annihilators of a pair state** (the Bogoliubov operators). If the mode `w` is dual to
`u q` and orthogonal to all other modes of the pairs, then `c q 0 · a(w) - c q 1 · c†(v q)` kills
the pair state. Exchanging `u` with `v` and changing the sign of `c q 1` gives the other family. -/
theorem fermionPairState_annihilator (s : Finset κ) (c : κ → Fin 2 → R) {q : κ} (hq : q ∈ s)
    (w : ι → R) (hu : ∀ p ∈ s, w ⬝ᵥ u p = if p = q then 1 else 0) (hv : ∀ p ∈ s, w ⬝ᵥ v p = 0) :
    (c q 0 • (C† w)ᵀ - c q 1 • C† (v q)) *ᵥ
      (s.noncommProd (fun p ↦ c p 0 • 1 + c p 1 • (C† (u p) * C† (v p)))
        (pairwise_commute_fermionPairFactor u v c _) *ᵥ Pi.single ∅ 1) = 0 := by
  set F : κ → Matrix (Finset ι) (Finset ι) R :=
    fun p ↦ c p 0 • 1 + c p 1 • (C† (u p) * C† (v p)) with hF
  have hcomm : (s : Set κ).Pairwise (Function.onFun Commute F) :=
    pairwise_commute_fermionPairFactor u v c s
  set G := (s.erase q).noncommProd F (hcomm.mono (erase_subset q s))
  set X := G *ᵥ (Pi.single ∅ 1 : Finset ι → R) with hX
  have hΨ : s.noncommProd F hcomm *ᵥ Pi.single ∅ 1 = F q *ᵥ X := by
    rw [hX, mulVec_mulVec]
    exact congrArg (· *ᵥ _) (Finset.mul_noncommProd_erase s hq F hcomm).symm
  have hvac : (C† w)ᵀ *ᵥ (Pi.single ∅ 1 : Finset ι → R) = 0 := by
    simp [Fintype.linearCombination_apply, transpose_sum, sum_mulVec, smul_mulVec,
      -mulVec_single, fermionCreation_transpose_mulVec_single]
  have haX : (C† w)ᵀ *ᵥ X = 0 := by
    have h : Commute (C† w)ᵀ G := Finset.noncommProd_commute _ _ _ _ fun p hp ↦ by
      refine commute_transpose_fermionPairFactor u v w c p ?_ (hv p (mem_of_mem_erase hp))
      rw [hu p (mem_of_mem_erase hp), ite_eq_right (ne_of_mem_erase hp)]
    rw [hX, mulVec_mulVec, h.eq, ← mulVec_mulVec, hvac, mulVec_zero]
  have haF : (C† w)ᵀ * F q = F q * (C† w)ᵀ + c q 1 • C† (v q) := by
    have h1 := linearCombination_fermionCreation_transpose_mul_add_mul_swap w (u q)
    have h2 := linearCombination_fermionCreation_transpose_mul_add_mul_swap w (v q)
    rw [hu q hq, ite_eq_left rfl, one_smul, ← eq_sub_iff_add_eq] at h1
    rw [hv q hq, zero_smul] at h2
    have h3 : (C† w)ᵀ * (C† (u q) * C† (v q)) =
        C† (u q) * C† (v q) * (C† w)ᵀ + C† (v q) := by
      rw [← mul_assoc, h1, sub_mul, one_mul, mul_assoc, eq_neg_of_add_eq_zero_left h2, mul_neg,
        sub_neg_eq_add, add_comm, ← mul_assoc]
    simp only [hF, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, h3, smul_add, add_assoc]
  have hvF : C† (v q) * F q = c q 0 • C† (v q) := by
    have h : C† (v q) * (C† (u q) * C† (v q)) = 0 := by
      rw [← mul_assoc, eq_neg_of_add_eq_zero_left
        (linearCombination_fermionCreation_mul_add_mul_swap (v q) (u q)), neg_mul, mul_assoc,
        linearCombination_fermionCreation_mul_self, mul_zero, neg_zero]
    rw [hF, mul_add, Matrix.mul_smul, Matrix.mul_smul, h, smul_zero, add_zero, Matrix.mul_one]
  have h1 : (C† w)ᵀ *ᵥ (F q *ᵥ X) = c q 1 • (C† (v q) *ᵥ X) := by
    rw [mulVec_mulVec, haF, add_mulVec, ← mulVec_mulVec, haX, mulVec_zero, zero_add, smul_mulVec]
  have h2 : C† (v q) *ᵥ (F q *ᵥ X) = c q 0 • (C† (v q) *ᵥ X) := by
    rw [mulVec_mulVec, hvF, smul_mulVec]
  change _ *ᵥ (s.noncommProd F hcomm *ᵥ _) = 0
  rw [hΨ, sub_mulVec, smul_mulVec, smul_mulVec, h1, h2, smul_comm, sub_self]

/-- **The second family of annihilators of a pair state**: if `w` is dual to `v q` and orthogonal to
all other modes of the pairs, then `c q 0 · a(w) + c q 1 · c†(u q)` kills the pair state. -/
theorem fermionPairState_annihilator_right (s : Finset κ) (c : κ → Fin 2 → R) {q : κ} (hq : q ∈ s)
    (w : ι → R) (hu : ∀ p ∈ s, w ⬝ᵥ u p = 0) (hv : ∀ p ∈ s, w ⬝ᵥ v p = if p = q then 1 else 0) :
    (c q 0 • (C† w)ᵀ + c q 1 • C† (u q)) *ᵥ
      (s.noncommProd (fun p ↦ c p 0 • 1 + c p 1 • (C† (u p) * C† (v p)))
        (pairwise_commute_fermionPairFactor u v c _) *ᵥ Pi.single ∅ 1) = 0 := by
  have h := fermionPairState_annihilator v u s (fun p ↦ ![c p 0, -c p 1]) hq w hv hu
  have hfac : s.noncommProd (fun p ↦ c p 0 • 1 + -c p 1 • (C† (v p) * C† (u p)))
        (pairwise_commute_fermionPairFactor v u (fun p ↦ ![c p 0, -c p 1]) s) =
      s.noncommProd (fun p ↦ c p 0 • (1 : Matrix (Finset ι) (Finset ι) R) +
        c p 1 • (C† (u p) * C† (v p))) (pairwise_commute_fermionPairFactor u v c s) :=
    Finset.noncommProd_congr rfl (fun p _ ↦ by
      rw [eq_neg_of_add_eq_zero_left
        (linearCombination_fermionCreation_mul_add_mul_swap (v p) (u p)), smul_neg, neg_smul,
        neg_neg]) _
  simp only [cons_val_zero, cons_val_one, cons_val_fin_one, neg_smul (c q 1), sub_neg_eq_add] at h
  rwa [hfac] at h

end Matrix
