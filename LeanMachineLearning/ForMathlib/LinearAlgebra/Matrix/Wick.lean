/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.End
public import TauCeti.LinearAlgebra.Matrix.Pfaffian.Basic

/-!
# Wick's theorem for fermions

Let `Ω` be a vector killed by the annihilators `A i`, and `φ` a linear form that vanishes on the
range of the creators `C i`. If the annihilators anticommute and `A i C j + C j A i = g i j` is a
scalar, then the expectation of the product of the operators `C i + A i` is the Pfaffian of `g`:
`φ ((C 0 + A 0) ⋯ (C (n - 1) + A (n - 1)) Ω) = pf g * φ Ω`.

Both relations are needed only for `i < j`, and nothing is assumed about `C i C j`. The statement
holds in any module over a commutative ring, so it applies to every representation of the canonical
anticommutation relations and, by a change of the splitting `C + A`, to every Bogoliubov vacuum.

## Main results

* `Module.End.apply_prod_ofFn_of_anticomm`: an operator that kills `Ω` and has scalar
  anticommutators with the factors, moved through a product.
* `Module.End.wick`: Wick's theorem.

## References

* G. C. Wick, *The evaluation of the collision matrix*, Phys. Rev. 80 (1950), 268–272.
* E. R. Caianiello, *On quantum field theory. I*, Nuovo Cimento 10 (1953), 1634–1652, for the
  Pfaffian form.
-/

public section

open Finset Matrix

namespace Module.End

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- If `a` kills `Ω` and `a W j + W j a = c j` is a scalar for all `j`, then `a` applied to
`W 0 ⋯ W n Ω` is the alternating sum of the products with one factor removed. -/
theorem apply_prod_ofFn_of_anticomm {a : Module.End R V} {Ω : V} (ha : a Ω = 0) {n : ℕ}
    (W : Fin (n + 1) → Module.End R V) (c : Fin (n + 1) → R)
    (h : ∀ j, a * W j + W j * a = c j • 1) :
    a ((List.ofFn W).prod Ω) =
      ∑ j : Fin (n + 1), (-1 : R) ^ (j : ℕ) • c j •
        (List.ofFn fun i ↦ W (j.succAbove i)).prod Ω := by
  induction n with
  | zero =>
    have h0 := congr($(h 0) Ω)
    simp only [LinearMap.add_apply, mul_apply_eq_comp, ha, map_zero, add_zero,
      LinearMap.smul_apply, one_apply_eq_self] at h0
    simp [h0]
  | succ n ih =>
    set Y := (List.ofFn fun i : Fin (n + 1) ↦ W i.succ).prod with hY
    have h0 : a (W 0 (Y Ω)) = c 0 • Y Ω - W 0 (a (Y Ω)) := by
      refine eq_sub_of_add_eq ?_
      simpa only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply,
        one_apply_eq_self] using congr($(h 0) (Y Ω))
    rw [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp, ← hY, h0, hY,
      ih (fun i ↦ W i.succ) (fun i ↦ c i.succ) fun j ↦ h j.succ, map_sum, Fin.sum_univ_succ
        (n := n + 1), sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · simp
    refine sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, List.ofFn_succ
      (f := fun i ↦ W (j.succ.succAbove i)), List.prod_cons, mul_apply_eq_comp]
    simp only [Fin.succ_succAbove_zero, Fin.succ_succAbove_succ]

/-- **Wick's theorem** for fermions: the expectation of a product of operators `C i + A i` is the
Pfaffian of the matrix of the anticommutators `A i C j + C j A i`, `i < j`. -/
theorem wick (φ : V →ₗ[R] R) {Ω : V} {n : ℕ} (C A : Fin n → Module.End R V)
    (g : Matrix (Fin n) (Fin n) R) (hA : ∀ i, A i Ω = 0) (hC : ∀ i x, φ (C i x) = 0)
    (hAA : ∀ i j, i < j → A i * A j + A j * A i = 0)
    (hAC : ∀ i j, i < j → A i * C j + C j * A i = g i j • 1) :
    φ ((List.ofFn fun i ↦ C i + A i).prod Ω) = g.pfaffian * φ Ω := by
  induction n using Nat.twoStepInduction with
  | zero => simp [pfaffian_of_isEmpty]
  | one =>
    rw [pfaffian_eq_zero_of_odd_card g (by simp), zero_mul]
    simp [hA, hC]
  | more n ih _ =>
    have hmove := apply_prod_ofFn_of_anticomm (hA 0) (fun i : Fin (n + 1) ↦ C i.succ + A i.succ)
      (fun j ↦ g 0 j.succ) fun j ↦ by
        rw [mul_add, add_mul, add_add_add_comm, add_comm (A 0 * C j.succ + _),
          hAA 0 _ j.succ_pos, zero_add, hAC 0 _ j.succ_pos]
    rw [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp, LinearMap.add_apply, map_add,
      hC, zero_add, hmove, map_sum, pfaffian_succ_row, sum_mul]
    refine sum_congr rfl fun j _ ↦ ?_
    have hlt {k l : Fin n} (hkl : k < l) : (j.succAbove k).succ < (j.succAbove l).succ :=
      Fin.succ_lt_succ_iff.2 (j.strictMono_succAbove hkl)
    rw [map_smul, map_smul, ih (fun i ↦ C (j.succAbove i).succ) (fun i ↦ A (j.succAbove i).succ)
      (g.submatrix (fun i ↦ (j.succAbove i).succ) fun i ↦ (j.succAbove i).succ)
      (fun i ↦ hA _) (fun i ↦ hC _) (fun k l hkl ↦ hAA _ _ (hlt hkl))
      fun k l hkl ↦ hAC _ _ (hlt hkl), smul_eq_mul, smul_eq_mul, mul_assoc, mul_assoc]

end Module.End
