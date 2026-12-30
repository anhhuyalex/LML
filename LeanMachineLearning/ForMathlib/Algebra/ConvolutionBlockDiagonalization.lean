/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.MatrixBlockDiagonalization
public import Mathlib.Algebra.Group.AddChar
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# The resonant normal form of a perturbed diagonal convolution matrix

Let `δ` give a step in a finite abelian group `H` to each bond of a finite set `E`, and let the
matrix `M` have at `(s, s')` the sum of the weights `∏ e ∈ B, w e` of the sets of bonds `B` whose
steps add up to `s' - s`. When the weights lie in a nilpotent ideal, `diagonal d * M` has a normal
form, and its conjugator respects the grading of the weights by their steps.

## Main results

* `Finset.map_sum_filter_prod_eq_ite`
* `Matrix.convolution_sub_one_mem`, `Matrix.existsUnique_exp_conj_convolution`
* `Matrix.map_exp_conj_convolution`

## References

* Jinzheng Li, Yuqi Li, Yidi Qi, Hao-Yu Sun, *Differential transcendence and non-holonomicity of the
  three-dimensional Ising model*, arXiv:2612.02396, Lemma A.3. There `H` is the group of sets of
  sites of a finite graph, `δ e` the two ends of the edge `e`, and `d s = q ^ (#s / 2)`.
-/

public section

open Finset Matrix

variable {A B H E κ : Type*} [CommRing A] [CommRing B] [AddCommGroup H] [DecidableEq H]
  [Fintype E] (δ : E → H) (w : E → A)

/-- The sum of the weights of the sets of bonds with total step `h`. -/
local notation "Z[" w ", " h "]" => ∑ b : Finset E with ∑ e ∈ b, δ e = h, ∏ e ∈ b, w e

/-- If a homomorphism kills all the weights, only the empty set of bonds survives. -/
theorem Finset.map_sum_filter_prod_eq_ite (f : A →+* B) (hw : ∀ e, f (w e) = 0) (h : H) :
    f Z[w, h] = if h = 0 then 1 else 0 := by
  classical
  rw [map_sum, sum_filter, sum_eq_single ∅]
  · simp [eq_comm]
  · intro b _ hb
    obtain ⟨e, he⟩ := nonempty_of_ne_empty hb
    rw [map_prod, prod_eq_zero he (hw e), ite_self]
  · simp

namespace Matrix

variable [Algebra ℚ A] [Fintype H] {I : Ideal A} {N : ℕ} {c : H → κ}
  {d : H → Aˣ}

omit [Algebra ℚ A] [Fintype H] in
/-- A convolution matrix with weights in `I` is the identity modulo `I`. -/
theorem convolution_sub_one_mem (hw : ∀ e, w e ∈ I) (s s' : H) :
    (of (fun s s' ↦ Z[w, s' - s]) - 1 : Matrix H H A) s s' ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, Matrix.sub_apply, map_sub, of_apply,
    Finset.map_sum_filter_prod_eq_ite δ w _ fun e ↦ Ideal.Quotient.eq_zero_iff_mem.2 (hw e),
    Matrix.one_apply, apply_ite (Ideal.Quotient.mk I), map_one, map_zero]
  simp only [sub_eq_zero, eq_comm, sub_self]

omit [Algebra ℚ A] [Fintype H] in
/-- A convolution matrix over an elementary abelian `2`-group is symmetric. -/
theorem transpose_convolution (hH : ∀ h : H, -h = h) :
    (of (fun s s' ↦ Z[w, s' - s]) : Matrix H H A)ᵀ = of (fun s s' ↦ Z[w, s' - s]) := by
  ext s s'
  have h : s - s' = s' - s := by rw [← neg_sub, hH]
  simp only [transpose_apply, of_apply, h]

/-- **The resonant normal form** of a perturbed diagonal convolution matrix (Li, Li, Qi and Sun,
Lemma A.3). -/
theorem existsUnique_exp_conj_convolution (hI : I ^ (N + 1) = ⊥) (hw : ∀ e, w e ∈ I)
    (hd : ∀ s s', c s ≠ c s' → IsUnit ((d s' : A) - d s)) :
    ∃! S : Matrix H H A, (∀ s s', S s s' ∈ I) ∧ (∀ s s', c s = c s' → S s s' = 0) ∧
      ∀ s s', c s ≠ c s' →
        (IsNilpotent.exp S * (diagonal (fun s ↦ (d s : A)) * of fun s s' ↦ Z[w, s' - s]) *
          IsNilpotent.exp (-S)) s s' = 0 :=
  existsUnique_exp_conj_charge hI c d hd (convolution_sub_one_mem δ w hw)

/-- **The conjugator respects the grading by steps**: if a homomorphism `φ` of the coefficients
differs from `ψ` by multiplying each weight by the value of a character at its step, then on the
conjugator they differ by the value of the character at `s' - s`. -/
theorem map_exp_conj_convolution [Algebra ℚ B] {J : Ideal B} {K : ℕ} (hI : I ^ (N + 1) = ⊥)
    (hJ : J ^ (K + 1) = ⊥) (hw : ∀ e, w e ∈ I)
    (hd : ∀ s s', c s ≠ c s' → IsUnit ((d s' : A) - d s)) {S : Matrix H H A}
    (hS : ∀ s s', S s s' ∈ I) (h0 : ∀ s s', c s = c s' → S s s' = 0)
    (hC : ∀ s s', c s ≠ c s' →
      (IsNilpotent.exp S * (diagonal (fun s ↦ (d s : A)) * of fun s s' ↦ Z[w, s' - s]) *
        IsNilpotent.exp (-S)) s s' = 0)
    (φ ψ : A →+* B) (hφ : ∀ a ∈ I, φ a ∈ J) (hψ : ∀ a ∈ I, ψ a ∈ J)
    (hφd : ∀ s, φ (d s) = ψ (d s)) (χ : AddChar H B)
    (hφw : ∀ e, φ (w e) = χ (δ e) * ψ (w e)) (s s' : H) :
    φ (S s s') = χ (s' - s) * ψ (S s s') := by
  have hχ (a b : H) (h : a + b = 0) : χ a * χ b = 1 := by
    rw [← χ.map_add_eq_mul, h, χ.map_zero_eq_one]
  let u (s : H) : Bˣ := ⟨χ (-s), χ s, hχ _ _ (neg_add_cancel s), hχ _ _ (add_neg_cancel s)⟩
  have hmul (X : Matrix H H B) (s s' : H) :
      (diagonal (fun s ↦ (u s : B)) * X * diagonal (fun s ↦ (((u s)⁻¹ : Bˣ) : B))) s s' =
        χ (s' - s) * X s s' := by
    rw [mul_diagonal, diagonal_mul, mul_right_comm, sub_eq_neg_add, χ.map_add_eq_mul]
    rfl
  have hprod (t : Finset E) : ∏ e ∈ t, χ (δ e) = χ (∑ e ∈ t, δ e) := by
    classical
    induction t using Finset.induction with
    | empty => simp [χ.map_zero_eq_one]
    | insert e t he ih => rw [prod_insert he, sum_insert he, χ.map_add_eq_mul, ih]
  have hM : (of fun s s' ↦ Z[w, s' - s]).map φ =
      diagonal (fun s ↦ (u s : B)) * (of fun s s' ↦ Z[w, s' - s]).map ψ *
        diagonal (fun s ↦ (((u s)⁻¹ : Bˣ) : B)) := by
    ext s s'
    rw [hmul, map_apply, map_apply, of_apply, map_sum, map_sum, mul_sum]
    refine sum_congr rfl fun b hb ↦ ?_
    rw [map_prod, map_prod, prod_congr rfl fun e _ ↦ hφw e, prod_mul_distrib, hprod b,
      (mem_filter.1 hb).2]
  have h := map_eq_of_exp_conj_charge hI hJ hd (convolution_sub_one_mem δ w hw) hS h0 hC
    φ ψ hφ hψ hφd (fun s ↦ (d s).isUnit) u hM
  rw [← map_apply (f := φ), h, hmul, map_apply]

end Matrix
