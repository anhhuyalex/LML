/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# A pair of fermion modes with a pairing Hamiltonian

Let `a`, `b` create and `a'`, `b'` annihilate two fermion modes, and let `w` be a state that both
annihilators kill. The Hamiltonian `x (a a' + b b' - 1) + y (a b + b' a')` preserves the span of
`w` and `a b • w`, where it acts by the matrix `!![-x, y; y, x]`. This is the two-dimensional block
on which a quadratic fermion Hamiltonian is diagonalised one pair of momenta at a time.

The statement is about elements of an arbitrary algebra acting on a module, so it applies to any
representation of the canonical anticommutation relations, and `w` may contain other modes.

## Main results

* `FermionPair.hamiltonian_smul`: the action on the span of `w` and `a b • w`.

## References

* T. D. Schultz, D. C. Mattis, E. H. Lieb, *Two-dimensional Ising model as a soluble problem of
  many fermions*, Rev. Mod. Phys. 36 (1964), 856–871.
* The statement corresponds to `p2U_ferm_hp_G` of
  <https://github.com/DavetheSlayer/3d-ising-formalization-evidence> at commit
  `3c6e9293e33e4cb5f704ebbdc4cbae9515d0adb4`, file `Ising/PaperII/Planar/Onsager/FermiStates.lean`,
  whose authors agreed to the reuse. The statement and proof here are for abstract fermion modes.
-/

public section

namespace FermionPair

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [Module A M] [IsScalarTower R A M] {a a' b b' : A} {w : M}

/-- **The pairing Hamiltonian of two fermion modes** on the span of a state `w` without these modes
and the state `a b • w` with both. -/
theorem hamiltonian_smul (ha : a' * a + a * a' = 1) (hb : b' * b + b * b' = 1)
    (hab' : a' * b + b * a' = 0) (hba' : b' * a + a * b' = 0) (hab : a * b + b * a = 0)
    (haa : a * a = 0) (ha' : a' • w = 0) (hb' : b' • w = 0) (x y c₀ c₁ : R) :
    (x • (a * a' + b * b' - 1) + y • (a * b + b' * a')) • (c₀ • w + c₁ • (a * b) • w) =
      (-x * c₀ + y * c₁) • w + (y * c₀ + x * c₁) • (a * b) • w := by
  have han : a' * (a * b) = b - a * a' * b := by
    rw [← mul_assoc, eq_sub_of_add_eq ha, sub_mul, one_mul]
  have hbn : b' * (a * b) = -a + a * b * b' := by
    rw [← mul_assoc, eq_neg_of_add_eq_zero_left hba', neg_mul, mul_assoc, eq_sub_of_add_eq hb]
    noncomm_ring
  have ha'b : a' * b = -(b * a') := eq_neg_of_add_eq_zero_left hab'
  have h1 : (a * a') • (a * b) • w = (a * b) • w := by
    rw [smul_smul, mul_assoc, han, mul_sub, mul_assoc a a', ha'b]
    simp only [mul_neg, sub_neg_eq_add, ← mul_assoc, haa, zero_mul, add_zero]
  have h2 : (b * b') • (a * b) • w = (a * b) • w := by
    have h : b * -a = a * b := by rw [mul_neg, neg_eq_of_add_eq_zero_left hab]
    rw [smul_smul, mul_assoc, hbn, mul_add, h, add_smul, ← mul_assoc, mul_smul _ b', hb',
      smul_zero, add_zero]
  have h3 : (b' * a') • (a * b) • w = w := by
    rw [smul_smul, mul_assoc, han, mul_sub, sub_smul, eq_sub_of_add_eq hb, sub_smul, one_smul,
      mul_smul b, hb', smul_zero, sub_zero, mul_assoc a a', ha'b, mul_neg, mul_neg, neg_smul,
      sub_neg_eq_add, add_eq_left, ← mul_assoc, ← mul_assoc, mul_smul _ a', ha', smul_zero]
  have h4 : (a * b) • (a * b) • w = 0 := by
    have h : b * a = -(a * b) := eq_neg_of_add_eq_zero_right hab
    rw [smul_smul, mul_assoc, ← mul_assoc b, h, neg_mul, mul_neg, ← mul_assoc, ← mul_assoc, haa,
      zero_mul, zero_mul, neg_zero, zero_smul]
  have h5 : (a * a') • w = 0 := by rw [mul_smul, ha', smul_zero]
  have h6 : (b * b') • w = 0 := by rw [mul_smul, hb', smul_zero]
  have h7 : (b' * a') • w = 0 := by rw [mul_smul, ha', smul_zero]
  have hw : (x • (a * a' + b * b' - 1) + y • (a * b + b' * a')) • w =
      -x • w + y • (a * b) • w := by
    simp only [add_smul, smul_assoc, sub_smul, one_smul, h5, h6, h7]
    generalize (a * b) • w = u
    module
  have hp : (x • (a * a' + b * b' - 1) + y • (a * b + b' * a')) • (a * b) • w =
      x • (a * b) • w + y • w := by
    simp only [add_smul _ _ ((a * b) • w), smul_assoc, sub_smul _ (1 : A), one_smul, h1, h2,
      h3, h4]
    generalize (a * b) • w = u
    module
  rw [smul_add, smul_comm _ c₀, smul_comm _ c₁, hw, hp]
  generalize (a * b) • w = u
  module

end FermionPair
