/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.BlockDiagonalization
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Module
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.LinearCombination

/-!
# Block diagonalization of a perturbed diagonal matrix

Let `I` be a nilpotent ideal of a commutative `ℚ`-algebra `A`, let `d` be a diagonal of units,
let `c` be a charge on the indices such that `d j - d i` is a unit when `i` and `j` have different
charges, and let `M ≡ 1` modulo `I`. There is exactly one `S ≡ 0`, vanishing between indices of
equal charge, such that `exp S * (diagonal d * M) * exp (-S)` preserves the charge. By uniqueness,
the solution for a tensor product is that of the factors.

## Main results

* `Matrix.existsUnique_exp_conj_charge`
* `Matrix.exp_conj_charge_kronecker`

## References

* Zhiyuan Li, Peijun Li, Kuo Qi, Wenli Sun, *Geometry and formal convergence of the
  three-dimensional Ising free-energy*, arXiv:2612.02396, Lemma A.3. The source takes power series
  modulo degree `> 2 m` for `A`, and the charge of a state modulo `r`.
-/

public section

open Finset Matrix
open scoped Kronecker

namespace Matrix

variable {A n κ : Type*} [CommRing A] [Algebra ℚ A] [Fintype n] [DecidableEq n]
  {I : Ideal A} {N : ℕ}

omit [Algebra ℚ A] in
private lemma isNilpotent_of_forall_mem (hI : I ^ (N + 1) = ⊥) {X : Matrix n n A}
    (hX : ∀ i j, X i j ∈ I) : IsNilpotent X := by
  have h (k : ℕ) : ∀ i j, (X ^ k) i j ∈ I ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro i j
      rw [pow_succ X, Matrix.mul_apply, pow_succ I]
      exact sum_mem fun l _ ↦ Ideal.mul_mem_mul (ih i l) (hX l j)
  exact ⟨N + 1, Matrix.ext fun i j ↦ by simpa [hI] using h (N + 1) i j⟩

/-- The matrices which preserve a charge. -/
private def chargeSubalgebra (c : n → κ) : Subalgebra ℚ (Matrix n n A) :=
  { carrier := {X | ∀ i j, c i ≠ c j → X i j = 0}
    mul_mem' := fun {X Y} hX hY i j hij ↦ by
      rw [Matrix.mul_apply]
      refine sum_eq_zero fun k _ ↦ ?_
      rcases eq_or_ne (c i) (c k) with h | h
      · rw [hY k j (h ▸ hij), mul_zero]
      · rw [hX i k h, zero_mul]
    add_mem' := fun {X Y} hX hY i j hij ↦ by
      rw [Matrix.add_apply, hX i j hij, hY i j hij, add_zero]
    algebraMap_mem' := fun x i j hij ↦ by
      rw [algebraMap_matrix_apply, ite_eq_right fun h ↦ hij (congrArg c h)] }

/-- The projection onto the entries between equal charges. -/
private def chargeProj [DecidableEq κ] (c : n → κ) : Matrix n n A →ₗ[ℚ] Matrix n n A :=
  { toFun := fun X ↦ of fun i j ↦ if c i = c j then X i j else 0
    map_add' := fun X Y ↦ by ext i j; simp [ite_add_ite]
    map_smul' := fun x X ↦ by ext i j; simp [smul_ite] }

omit [Algebra ℚ A] [Fintype n] [DecidableEq n] in
/-- Entries between different charges can be divided by units. -/
private lemma exists_mul_eq_of_charge (c : n → κ) (u : n → n → A)
    (hu : ∀ i j, c i ≠ c j → IsUnit (u i j)) (J : Ideal A) (y : Matrix n n A)
    (hy : ∀ i j, y i j ∈ J) (hy0 : ∀ i j, c i = c j → y i j = 0) :
    ∃ δ : Matrix n n A, (∀ i j, δ i j ∈ J) ∧ (∀ i j, c i = c j → δ i j = 0) ∧
      ∀ i j, u i j * δ i j = y i j := by
  refine ⟨of fun i j ↦ Ring.inverse (u i j) * y i j, fun i j ↦ J.mul_mem_left _ (hy i j),
    fun i j h ↦ by rw [of_apply, hy0 i j h, mul_zero], fun i j ↦ ?_⟩
  rw [of_apply]
  by_cases h : c i = c j
  · rw [hy0 i j h, mul_zero, mul_zero]
  · rw [← mul_assoc, Ring.mul_inverse_cancel _ (hu i j h), one_mul]

/-- **The resonant normal form** (Li, Li, Qi and Sun, Lemma A.3): there is exactly one small `S`
between different charges such that `exp S` conjugates `diagonal d * M` to a matrix which preserves
the charge. -/
theorem existsUnique_exp_conj_charge (hI : I ^ (N + 1) = ⊥) (c : n → κ) (d : n → Aˣ)
    (hd : ∀ i j, c i ≠ c j → IsUnit ((d j : A) - d i)) {M : Matrix n n A}
    (hM : ∀ i j, (M - 1) i j ∈ I) :
    ∃! S : Matrix n n A, (∀ i j, S i j ∈ I) ∧ (∀ i j, c i = c j → S i j = 0) ∧
      ∀ i j, c i ≠ c j →
        (IsNilpotent.exp S * (diagonal (fun i ↦ (d i : A)) * M) *
          IsNilpotent.exp (-S)) i j = 0 := by
  classical
  set J : ℕ → Submodule ℚ (Matrix n n A) := fun k ↦ ((I ^ k).restrictScalars ℚ).matrix with hJ
  have hmem (k : ℕ) (X : Matrix n n A) : X ∈ J k ↔ ∀ i j, X i j ∈ I ^ k := Iff.rfl
  set C := chargeSubalgebra (A := A) c
  set π := chargeProj (A := A) c
  have hπ0 (X : Matrix n n A) : π X = 0 ↔ ∀ i j, c i = c j → X i j = 0 := by
    simp [π, chargeProj, ← Matrix.ext_iff]
  let D : (Matrix n n A)ˣ := ⟨diagonal fun i ↦ (d i : A), diagonal fun i ↦ ((d i)⁻¹ : Aˣ),
    by simp, by simp⟩
  have hL (X : Matrix n n A) (i j : n) :
      (((D⁻¹ : (Matrix n n A)ˣ) : Matrix n n A) * X * D - X) i j =
        ((d i)⁻¹ : Aˣ) * ((d j : A) - d i) * X i j := by
    change (diagonal (fun i ↦ (((d i)⁻¹ : Aˣ) : A)) * X * diagonal (fun i ↦ (d i : A))) i j -
      X i j = _
    rw [mul_diagonal, diagonal_mul]
    linear_combination X i j * (d i).inv_mul
  have hunit i j (h : c i ≠ c j) := (((d i)⁻¹).isUnit).mul (hd i j h)
  have h := IsNilpotent.existsUnique_exp_conj_mem (J := J) (N := N)
    (eq_top_iff.2 fun X _ i j ↦ by simp)
    (fun a b X hX Y hY i j ↦ by
      rw [Matrix.mul_apply, pow_add]
      exact sum_mem fun k _ ↦ Ideal.mul_mem_mul (hX i k) (hY k j))
    (fun a b hab X hX i j ↦ Ideal.pow_le_pow_right hab (hX i j))
    (eq_bot_iff.2 fun X hX ↦ (Submodule.mem_bot ℚ).2 <| Matrix.ext fun i j ↦ by
      simpa [hI] using hX i j)
    C π (fun X i j hij ↦ by simp [π, chargeProj, hij])
    (fun X hX ↦ Matrix.ext fun i j ↦ by
      by_cases h : c i = c j
      · simp [π, chargeProj, h]
      · simp [π, chargeProj, h, hX i j h])
    (fun k X hX i j ↦ by
      change (if c i = c j then X i j else 0) ∈ I ^ k
      split_ifs
      exacts [hX i j, zero_mem _])
    D (fun i j hij ↦ diagonal_apply_ne _ fun h ↦ hij (congrArg c h))
    (fun i j hij ↦ diagonal_apply_ne _ fun h ↦ hij (congrArg c h))
    (fun S hS ↦ (hπ0 _).2 fun i j hij ↦ by rw [hL, (hπ0 _).1 hS i j hij, mul_zero])
    (fun k y hy hπy ↦ by
      obtain ⟨δ, hδ, hδ0, h⟩ := exists_mul_eq_of_charge c _ hunit (I ^ k) y hy ((hπ0 _).1 hπy)
      exact ⟨δ, hδ, (hπ0 _).2 hδ0, Matrix.ext fun i j ↦ by rw [hL, h]⟩)
    (fun k S hπS hS i j ↦ by
      by_cases h : c i = c j
      · rw [(hπ0 _).1 hπS i j h]
        exact zero_mem _
      · have h' := hS i j
        rw [hL] at h'
        exact (Ideal.unit_mul_mem_iff_mem _ (hunit i j h)).1 h')
    (M := M) (by simpa only [hmem, pow_one] using hM)
  simp only [hmem, pow_one, hπ0] at h
  exact h

/-- **The normal form of a tensor product.** If `S₁` and `S₂` are the normal form conjugators of
two systems, then `S₁ ⊗ 1 + 1 ⊗ S₂` satisfies the conditions for their tensor product, with the sum
of the charges; by uniqueness it is its conjugator. So the logarithm of the normal form is additive
over systems which do not interact, which is the source of the connected supports. -/
theorem exp_conj_charge_kronecker {m κ : Type*} [Fintype m] [DecidableEq m] [AddCommGroup κ]
    (hI : I ^ (N + 1) = ⊥) {c₁ : m → κ} {c₂ : n → κ} {d₁ : m → A} {d₂ : n → A}
    {M₁ S₁ : Matrix m m A} {M₂ S₂ : Matrix n n A}
    (hS₁ : ∀ i j, S₁ i j ∈ I) (h0₁ : ∀ i j, c₁ i = c₁ j → S₁ i j = 0)
    (hC₁ : ∀ i j, c₁ i ≠ c₁ j →
      (IsNilpotent.exp S₁ * (diagonal d₁ * M₁) * IsNilpotent.exp (-S₁)) i j = 0)
    (hS₂ : ∀ i j, S₂ i j ∈ I) (h0₂ : ∀ i j, c₂ i = c₂ j → S₂ i j = 0)
    (hC₂ : ∀ i j, c₂ i ≠ c₂ j →
      (IsNilpotent.exp S₂ * (diagonal d₂ * M₂) * IsNilpotent.exp (-S₂)) i j = 0) :
    let S : Matrix (m × n) (m × n) A := S₁ ⊗ₖ 1 + 1 ⊗ₖ S₂
    (∀ p q, S p q ∈ I) ∧
      (∀ p q : m × n, c₁ p.1 + c₂ p.2 = c₁ q.1 + c₂ q.2 → S p q = 0) ∧
      ∀ p q : m × n, c₁ p.1 + c₂ p.2 ≠ c₁ q.1 + c₂ q.2 →
        (IsNilpotent.exp S * (diagonal (fun p : m × n ↦ d₁ p.1 * d₂ p.2) * (M₁ ⊗ₖ M₂)) *
          IsNilpotent.exp (-S)) p q = 0 := by
  intro S
  refine ⟨fun p q ↦ ?_, fun p q h ↦ ?_, fun p q h ↦ ?_⟩
  · change S₁ p.1 q.1 * (1 : Matrix n n A) p.2 q.2 + (1 : Matrix m m A) p.1 q.1 * S₂ p.2 q.2 ∈ I
    exact add_mem (Ideal.mul_mem_right _ _ (hS₁ _ _)) (Ideal.mul_mem_left _ _ (hS₂ _ _))
  · change S₁ p.1 q.1 * (1 : Matrix n n A) p.2 q.2 + (1 : Matrix m m A) p.1 q.1 * S₂ p.2 q.2 = 0
    rw [Matrix.one_apply, Matrix.one_apply]
    have h₁ : (S₁ p.1 q.1 * if p.2 = q.2 then 1 else 0) = 0 := by
      split_ifs with h2
      · rw [h0₁ _ _ (add_right_cancel (h2 ▸ h)), zero_mul]
      · rw [mul_zero]
    have h₂ : ((if p.1 = q.1 then 1 else 0) * S₂ p.2 q.2) = 0 := by
      split_ifs with h1
      · rw [h0₂ _ _ (add_left_cancel (h1 ▸ h)), mul_zero]
      · rw [zero_mul]
    rw [h₁, h₂, add_zero]
  have hn₁ : IsNilpotent S₁ := isNilpotent_of_forall_mem hI hS₁
  have hn₂ : IsNilpotent S₂ := isNilpotent_of_forall_mem hI hS₂
  let f : Matrix m m A →+* Matrix (m × n) (m × n) A :=
    { toFun := fun X ↦ X ⊗ₖ 1
      map_one' := one_kronecker_one
      map_mul' := fun X Y ↦ by rw [← mul_kronecker_mul, one_mul]
      map_zero' := zero_kronecker _
      map_add' := fun X Y ↦ add_kronecker _ _ _ }
  let g : Matrix n n A →+* Matrix (m × n) (m × n) A :=
    { toFun := fun Y ↦ 1 ⊗ₖ Y
      map_one' := one_kronecker_one
      map_mul' := fun X Y ↦ by rw [← mul_kronecker_mul, one_mul]
      map_zero' := kronecker_zero _
      map_add' := fun X Y ↦ kronecker_add _ _ _ }
  have hcomm (X : Matrix m m A) (Y : Matrix n n A) : Commute (f X) (g Y) := by
    change (X ⊗ₖ 1) * (1 ⊗ₖ Y) = (1 ⊗ₖ Y) * (X ⊗ₖ 1)
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, one_mul, mul_one, one_mul]
  -- The exponential of the sum is the tensor product of the exponentials.
  have hexp (X : Matrix m m A) (Y : Matrix n n A) (hX : IsNilpotent X) (hY : IsNilpotent Y) :
      IsNilpotent.exp (X ⊗ₖ (1 : Matrix n n A) + (1 : Matrix m m A) ⊗ₖ Y) =
        IsNilpotent.exp X ⊗ₖ IsNilpotent.exp Y := by
    change IsNilpotent.exp (f X + g Y) = _
    rw [IsNilpotent.exp_add_of_commute (hcomm X Y) (hX.map f) (hY.map g),
      ← IsNilpotent.map_exp hX, ← IsNilpotent.map_exp hY]
    change (IsNilpotent.exp X ⊗ₖ 1) * (1 ⊗ₖ IsNilpotent.exp Y) = _
    rw [← mul_kronecker_mul, mul_one, one_mul]
  have hneg : -S = (-S₁) ⊗ₖ (1 : Matrix n n A) + (1 : Matrix m m A) ⊗ₖ (-S₂) := by
    have h1 : (-S₁) ⊗ₖ (1 : Matrix n n A) = -(S₁ ⊗ₖ 1) := map_neg f S₁
    have h2 : (1 : Matrix m m A) ⊗ₖ (-S₂) = -(1 ⊗ₖ S₂) := map_neg g S₂
    rw [h1, h2, ← neg_add]
  rw [hneg, hexp _ _ hn₁.neg hn₂.neg, hexp _ _ hn₁ hn₂, ← diagonal_kronecker_diagonal,
    ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, kroneckerMap_apply]
  rcases eq_or_ne (c₁ p.1) (c₁ q.1) with h1 | h1
  · rw [hC₂ p.2 q.2 fun h2 ↦ h (by rw [h1, h2]), mul_zero]
  · rw [hC₁ _ _ h1, zero_mul]

end Matrix
