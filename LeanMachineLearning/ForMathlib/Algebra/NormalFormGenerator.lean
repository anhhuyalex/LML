/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.MatrixBlockDiagonalization
public import TauCeti.RingTheory.Nilpotent.Log
import TauCeti.Algebra.Ring.Action.ConjAct
import TauCeti.LinearAlgebra.Matrix.TensorProduct

/-!
# The generator of the resonant normal form

The generator of the normal form `N = exp S * (diagonal d * M) * exp (-S)` is the logarithm of
`diagonal d⁻¹ * N`, which is unipotent. It is additive over tensor products, and behaves well under
homomorphisms of the coefficients and changes of gauge.

## Main results

* `Matrix.log_kronecker`
* `Matrix.diagonal_inv_mul_exp_conj_sub_one_mem`,
  `Matrix.isNilpotent_diagonal_inv_mul_exp_conj_sub_one`
* `Matrix.exists_mulVec_eq_smul_of_isUnit_sub`: the eigenvector of a simple weight, by block
  diagonalization.
* `Matrix.exists_normalized_mulVec_exp_conj`: transport of a normalized eigenvector to the normal
  form.
* `Matrix.log_normalForm_kronecker`, `Matrix.map_log_normalForm`, `Matrix.log_normalForm_diagonal`

## References

* Jinzheng Li, Yuqi Li, Yidi Qi, Hao-Yu Sun, *Differential transcendence and non-holonomicity of the
  three-dimensional Ising model*, arXiv:2612.02396, Lemma A.3, where the generator is `W'`.
-/

public section

open Finset Matrix IsNilpotent
open scoped Kronecker

namespace Matrix

variable {A m n : Type*} [CommRing A] [Algebra ℚ A] [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n] {I : Ideal A} {N : ℕ}

/-- The logarithm of a tensor product of unipotent matrices is the tensor sum of their
logarithms. -/
theorem log_kronecker {U : Matrix m m A} {V : Matrix n n A} (hU : IsNilpotent (U - 1))
    (hV : IsNilpotent (V - 1)) : log (U ⊗ₖ V) = log U ⊗ₖ 1 + 1 ⊗ₖ log V := by
  set f : Matrix m m A →+* Matrix (m × n) (m × n) A :=
    (kroneckerOneAlgHom A n).toRingHom
  set g : Matrix n n A →+* Matrix (m × n) (m × n) A :=
    (oneKroneckerAlgHom A (m := m) n).toRingHom
  have hf (X : Matrix m m A) : f X = X ⊗ₖ 1 := kroneckerOneAlgHom_apply X
  have hg (Y : Matrix n n A) : g Y = 1 ⊗ₖ Y := oneKroneckerAlgHom_apply Y
  have hcomm : Commute (f U) (g V) := by
    rw [hf, hg, commute_iff_eq, ← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, one_mul,
      mul_one, one_mul]
  have hprod : f U * g V = U ⊗ₖ V := by
    rw [hf, hg, ← mul_kronecker_mul, mul_one, one_mul]
  have hfU : IsNilpotent (f U - 1) := by simpa only [map_sub, map_one] using hU.map f
  have hgV : IsNilpotent (g V - 1) := by simpa only [map_sub, map_one] using hV.map g
  rw [← hprod, IsNilpotent.log_mul_of_commute hcomm hfU hgV, ← map_log hU f, ← map_log hV g,
    hf, hg]

/-- The normal form is the diagonal matrix modulo the ideal, so `diagonal d⁻¹` times it is
unipotent. -/
theorem diagonal_inv_mul_exp_conj_sub_one_mem (hI : I ^ (N + 1) = ⊥) {d : n → Aˣ}
    {M S : Matrix n n A} (hM : ∀ i j, (M - 1) i j ∈ I) (hS : ∀ i j, S i j ∈ I) (i j : n) :
    (diagonal (fun i ↦ (((d i)⁻¹ : Aˣ) : A)) * (exp S * (diagonal (fun i ↦ (d i : A)) * M) *
      exp (-S)) - 1) i j ∈ I := by
  set π := (Ideal.Quotient.mk I).mapMatrix (m := n) with hπ
  have hzero (X : Matrix n n A) (hX : ∀ i j, X i j ∈ I) : π X = 0 :=
    Matrix.ext fun i j ↦ Ideal.Quotient.eq_zero_iff_mem.2 (hX i j)
  have hn : IsNilpotent S := isNilpotent_of_forall_mem hI hS
  have hexp (X : Matrix n n A) (hX : IsNilpotent X) (h0 : π X = 0) : π (exp X) = 1 := by
    rw [IsNilpotent.map_exp hX π, h0, exp_zero]
  have hM1 : π M = 1 := by
    rw [← sub_eq_zero, ← map_one π, ← map_sub]
    exact hzero _ hM
  have hdd : diagonal (fun i ↦ (((d i)⁻¹ : Aˣ) : A)) * diagonal (fun i ↦ (d i : A)) = 1 := by
    simp
  have h : π (diagonal (fun i ↦ (((d i)⁻¹ : Aˣ) : A)) *
      (exp S * (diagonal (fun i ↦ (d i : A)) * M) * exp (-S)) - 1) = 0 := by
    rw [map_sub, map_one, map_mul, map_mul, map_mul, map_mul, hexp S hn (hzero S hS),
      hexp (-S) hn.neg (by rw [map_neg, hzero S hS, neg_zero]), hM1, one_mul, mul_one, mul_one,
      ← map_mul, hdd, map_one, sub_self]
  exact Ideal.Quotient.eq_zero_iff_mem.1 (congrFun₂ h i j)

/-- `diagonal d⁻¹` times the normal form is unipotent. -/
theorem isNilpotent_diagonal_inv_mul_exp_conj_sub_one (hI : I ^ (N + 1) = ⊥) {d : n → Aˣ}
    {M S : Matrix n n A} (hM : ∀ i j, (M - 1) i j ∈ I) (hS : ∀ i j, S i j ∈ I) :
    IsNilpotent (diagonal (fun i ↦ (((d i)⁻¹ : Aˣ) : A)) *
      (exp S * (diagonal (fun i ↦ (d i : A)) * M) * exp (-S)) - 1) :=
  isNilpotent_of_forall_mem hI (diagonal_inv_mul_exp_conj_sub_one_mem hI hM hS)

/-- **The generator commutes with homomorphisms of the coefficients.** -/
theorem map_log_normalForm {B : Type*} [CommRing B] [Algebra ℚ B] (φ : A →+* B)
    (d e M S : Matrix n n A) (hS : IsNilpotent S)
    (hU : IsNilpotent (d * (exp S * (e * M) * exp (-S)) - 1)) :
    (log (d * (exp S * (e * M) * exp (-S)))).map φ =
      log (d.map φ * (exp (S.map φ) * (e.map φ * M.map φ) * exp (-S.map φ))) := by
  have h := map_log hU φ.mapMatrix
  rw [RingHom.mapMatrix_apply] at h
  rw [h, map_mul, map_mul, map_mul, map_mul, IsNilpotent.map_exp hS,
    IsNilpotent.map_exp hS.neg, map_neg]
  rfl

/-- **A change of gauge** commuting with the diagonal matrices acts on the generator. -/
theorem log_normalForm_diagonal (d e M S U V : Matrix n n A) (hUV : U * V = 1) (hVU : V * U = 1)
    (hd : U * d * V = d) (he : U * e * V = e) (hS : IsNilpotent S)
    (hW : IsNilpotent (d * (exp S * (e * M) * exp (-S)) - 1)) :
    log (d * (exp (U * S * V) * (e * (U * M * V)) * exp (-(U * S * V)))) =
      U * log (d * (exp S * (e * M) * exp (-S))) * V := by
  let g : Matrix n n A →+* Matrix n n A := (Units.conjRingEquiv ⟨U, V, hUV, hVU⟩).toRingHom
  have hg (X : Matrix n n A) : g X = U * X * V := Units.conjRingEquiv_apply _ X
  simp only [← hg]
  rw [map_log hW g, map_mul, map_mul, map_mul, map_mul, IsNilpotent.map_exp hS,
    IsNilpotent.map_exp hS.neg, map_neg, hg d, hg e, hd, he]

/-- **The generator of independent systems is the sum of their generators.** -/
theorem log_normalForm_kronecker {S₁ : Matrix m m A} {S₂ : Matrix n n A} (hn₁ : IsNilpotent S₁)
    (hn₂ : IsNilpotent S₂) (e₁ d₁ : m → A) (e₂ d₂ : n → A) (M₁ : Matrix m m A)
    (M₂ : Matrix n n A)
    (hU : IsNilpotent (diagonal e₁ * (exp S₁ * (diagonal d₁ * M₁) * exp (-S₁)) - 1))
    (hV : IsNilpotent (diagonal e₂ * (exp S₂ * (diagonal d₂ * M₂) * exp (-S₂)) - 1)) :
    log (diagonal (fun p : m × n ↦ e₁ p.1 * e₂ p.2) * (exp (S₁ ⊗ₖ 1 + 1 ⊗ₖ S₂) *
        (diagonal (fun p : m × n ↦ d₁ p.1 * d₂ p.2) * (M₁ ⊗ₖ M₂)) *
        exp (-(S₁ ⊗ₖ 1 + 1 ⊗ₖ S₂)))) =
      log (diagonal e₁ * (exp S₁ * (diagonal d₁ * M₁) * exp (-S₁))) ⊗ₖ 1 +
        1 ⊗ₖ log (diagonal e₂ * (exp S₂ * (diagonal d₂ * M₂) * exp (-S₂))) := by
  rw [exp_conj_kronecker_sum hn₁ hn₂, ← diagonal_kronecker_diagonal, ← mul_kronecker_mul,
    log_kronecker hU hV]

/-- The exponential of a matrix with entries in a nilpotent ideal is the identity modulo it. -/
theorem exp_apply_sub_one_apply_mem (hI : I ^ (N + 1) = ⊥) {S : Matrix n n A}
    (hS : ∀ a b, S a b ∈ I) (i j : n) : exp S i j - (1 : Matrix n n A) i j ∈ I := by
  have h0 : (Ideal.Quotient.mk I).mapMatrix S = 0 :=
    Matrix.ext fun a b ↦ Ideal.Quotient.eq_zero_iff_mem.2 (hS a b)
  have h : (Ideal.Quotient.mk I).mapMatrix (exp S) = 1 := by
    rw [IsNilpotent.map_exp (isNilpotent_of_forall_mem hI hS), h0, exp_zero]
  rw [← Matrix.sub_apply, ← Ideal.Quotient.eq_zero_iff_mem]
  have h' : (Ideal.Quotient.mk I).mapMatrix (exp S - 1) = 0 := by rw [map_sub, h, map_one, sub_self]
  exact congrFun₂ h' i j

/-- The logarithm of a matrix which is the identity modulo an ideal has its entries in the
ideal. -/
theorem log_apply_mem {U : Matrix n n A} (hn : IsNilpotent (U - 1)) (hU : ∀ a b, (U - 1) a b ∈ I)
    (i j : n) : log U i j ∈ I := by
  have h1 : (Ideal.Quotient.mk I).mapMatrix U = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk I).mapMatrix, ← map_sub]
    exact Matrix.ext fun a b ↦ Ideal.Quotient.eq_zero_iff_mem.2 (hU a b)
  have h : (Ideal.Quotient.mk I).mapMatrix (log U) = 0 := by
    rw [map_log hn, h1, log_one]
  exact Ideal.Quotient.eq_zero_iff_mem.1 (congrFun₂ h i j)

/-- A change of coefficients commutes with conjugation by the exponential. -/
theorem map_exp_conj {B : Type*} [CommRing B] [Algebra ℚ B] {S M : Matrix n n A}
    (hn : IsNilpotent S) (φ : A →+* B) :
    (exp S * M * exp (-S)).map φ = exp (S.map φ) * M.map φ * exp (-S.map φ) := by
  change φ.mapMatrix _ = _
  rw [map_mul, map_mul, IsNilpotent.map_exp hn, IsNilpotent.map_exp hn.neg, map_neg]
  rfl

/-- **The eigenvector of a simple weight**: if the weight of the state `i` differs from all the
others by a unit, then `diagonal d * M` has an eigenvector with `v i = 1` whose eigenvalue is
`d i` modulo the ideal. -/
theorem exists_mulVec_eq_smul_of_isUnit_sub (hI : I ^ (N + 1) = ⊥) {d : n → Aˣ} {i : n}
    (hd : ∀ j, j ≠ i → IsUnit ((d j : A) - d i)) {M : Matrix n n A}
    (hM : ∀ a b, (M - 1) a b ∈ I) :
    ∃ (lam : A) (v : n → A), v i = 1 ∧ lam - d i ∈ I ∧
      (diagonal (fun j ↦ (d j : A)) * M).mulVec v = lam • v := by
  classical
  obtain ⟨S, ⟨hS, -, hC⟩, -⟩ := existsUnique_exp_conj_charge hI (fun j ↦ decide (j = i)) d
    (fun a b hab ↦ by
      by_cases ha : a = i
      · subst ha
        exact hd b fun hb ↦ hab (by simp [hb])
      · have hb : b = i := by
          by_contra hb
          exact hab (by simp [ha, hb])
        subst hb
        exact neg_sub (d a : A) _ ▸ (hd a ha).neg) hM
  set T := diagonal (fun j ↦ (d j : A)) * M with hT
  set C := exp S * T * exp (-S) with hCdef
  have hn : IsNilpotent S := isNilpotent_of_forall_mem hI hS
  have hcol : C.mulVec (Pi.single i 1) = C i i • Pi.single i 1 := by
    ext j
    rw [mulVec_single_one, Pi.smul_apply, col_apply]
    obtain rfl | hj := eq_or_ne j i
    · rw [Pi.single_eq_same, smul_eq_mul, mul_one]
    · rw [Pi.single_eq_of_ne hj, smul_zero]
      exact hC j i (by simpa using hj)
  set w := (exp (-S)).mulVec (Pi.single i 1) with hw
  have heig : T.mulVec w = C i i • w := by
    have h : T * exp (-S) = exp (-S) * C := by
      rw [hCdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc, exp_neg_mul_exp_self hn, Matrix.one_mul]
    rw [hw, mulVec_mulVec, h, ← mulVec_mulVec, hcol, mulVec_smul]
  have hwi : w i - 1 ∈ I := by
    rw [hw, mulVec_single_one, col_apply, ← one_apply_eq (α := A) i]
    exact exp_apply_sub_one_apply_mem hI (fun a b ↦ neg_mem (hS a b)) i i
  have hunit : IsUnit (w i) := by
    have hnil : IsNilpotent (w i - 1) := ⟨N + 1, by
      have h := Ideal.pow_mem_pow hwi (N + 1)
      rwa [hI, Ideal.mem_bot] at h⟩
    simpa using hnil.isUnit_add_one
  have hCi : C i i - d i ∈ I := by
    have h := diagonal_inv_mul_exp_conj_sub_one_mem (d := d) hI hM hS i i
    rw [Matrix.sub_apply, diagonal_mul, one_apply_eq, ← hT, ← hCdef] at h
    have h' := Ideal.mul_mem_left I (d i : A) h
    rwa [mul_sub, mul_one, ← mul_assoc, Units.mul_inv, one_mul] at h'
  refine ⟨C i i, Ring.inverse (w i) • w, ?_, hCi, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, Ring.inverse_mul_cancel _ hunit]
  · rw [mulVec_smul, heig, smul_comm]

/-- An eigenvector with `i`th component one is transported by `exp S`, for `S` with entries in a
nilpotent ideal, to one of the conjugate matrix, again with `i`th component one. -/
theorem exists_normalized_mulVec_exp_conj (hI : I ^ (N + 1) = ⊥) {S M : Matrix n n A}
    (hS : ∀ a b, S a b ∈ I) {i : n} {w : n → A} {lam : A} (hwi : w i = 1)
    (hw : M.mulVec w = lam • w) {T : Matrix n n A} (hT : T = exp S * M * exp (-S)) :
    ∃ v : n → A, v i = 1 ∧ T.mulVec v = lam • v := by
  have hn : IsNilpotent S := isNilpotent_of_forall_mem hI hS
  set v := (exp S).mulVec w with hv
  have heig : T.mulVec v = lam • v := by
    have h : T * exp S = exp S * M := by
      rw [hT, Matrix.mul_assoc, exp_neg_mul_exp_self hn, Matrix.mul_one]
    rw [hv, mulVec_mulVec, h, ← mulVec_mulVec, hw, mulVec_smul]
  have hvi : v i - 1 ∈ I := by
    have h : v i - 1 = ∑ j, (exp S i j - (1 : Matrix n n A) i j) * w j := by
      have h1 : ∑ j, (1 : Matrix n n A) i j * w j = 1 := by
        rw [← hwi]
        exact congrFun (one_mulVec w) i
      simp only [sub_mul, Finset.sum_sub_distrib, h1]
      rfl
    rw [h]
    exact sum_mem fun j _ ↦ Ideal.mul_mem_right _ _ (exp_apply_sub_one_apply_mem hI hS i j)
  have hu : IsUnit (v i) := by
    have hnil : IsNilpotent (v i - 1) := ⟨N + 1, by
      have h := Ideal.pow_mem_pow hvi (N + 1)
      rwa [hI, Ideal.mem_bot] at h⟩
    simpa using hnil.isUnit_add_one
  refine ⟨Ring.inverse (v i) • v, ?_, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, Ring.inverse_mul_cancel _ hu]
  · rw [mulVec_smul, heig, smul_comm]

/-- **The conjugator of a normal form is natural**: a ring morphism which sends the ideal into the
ideal sends the conjugator of `diagonal d * M` to the conjugator of the image of `diagonal d * M`
(cf. Li, Li, Qi and Sun, Lemma A.5). -/
theorem map_conjugator_eq {n κ A B : Type*} [Fintype n] [DecidableEq n] [CommRing A]
    [Algebra ℚ A] [CommRing B] [Algebra ℚ B] (ψ : A →+* B) {I : Ideal A} {J : Ideal B} {N N' : ℕ}
    (hI : I ^ (N + 1) = ⊥) (hJ : J ^ (N' + 1) = ⊥) (hψ : I ≤ J.comap ψ) (c : n → κ) (d : n → Bˣ)
    (hd : ∀ i j, c i ≠ c j → IsUnit ((d j : B) - d i)) {M : Matrix n n B}
    (hM : ∀ i j, (M - 1) i j ∈ J) {S T : Matrix n n A} {D : Matrix n n A}
    (hT : T = exp S * D * exp (-S)) (hD : D.map ψ = diagonal (fun i ↦ (d i : B)) * M)
    (hS : ∀ i j, S i j ∈ I) (h0 : ∀ i j, c i = c j → S i j = 0)
    (hC : ∀ i j, c i ≠ c j → T i j = 0) {S' : Matrix n n B} (hS' : ∀ i j, S' i j ∈ J)
    (h0' : ∀ i j, c i = c j → S' i j = 0)
    (hC' : ∀ i j, c i ≠ c j →
      (exp S' * (diagonal (fun i ↦ (d i : B)) * M) * exp (-S')) i j = 0) :
    S.map ψ = S' := by
  have hn : IsNilpotent S := isNilpotent_of_forall_mem hI hS
  have hmap : T.map ψ =
      exp (S.map ψ) * (diagonal (fun i ↦ (d i : B)) * M) * exp (-S.map ψ) := by
    rw [hT, map_exp_conj hn, hD]
  refine (existsUnique_exp_conj_charge hJ c d hd hM).unique
    ⟨fun i j ↦ hψ (hS i j), fun i j h ↦ ?_, fun i j h ↦ ?_⟩ ⟨hS', h0', hC'⟩
  · rw [map_apply, h0 i j h, map_zero]
  · rw [← hmap, map_apply, hC i j h, map_zero]

/-- **The normal form of symmetric couplings is symmetric up to the weights**:
`d i * N j i = N i j * d j`. In particular `N i j = N j i` between states of the same weight. The
transpose of the normal form, conjugated by `diagonal d`, is again a normal form, so it is the
normal form by uniqueness. This is not in the source. -/
theorem weight_mul_normalForm_symm {n κ A : Type*} [Fintype n] [DecidableEq n] [CommRing A]
    [Algebra ℚ A] {I : Ideal A} {N : ℕ} (hI : I ^ (N + 1) = ⊥) (c : n → κ) (d : n → Aˣ)
    (hd : ∀ i j, c i ≠ c j → IsUnit ((d j : A) - d i)) {M : Matrix n n A} (hMsymm : Mᵀ = M)
    (hM : ∀ i j, (M - 1) i j ∈ I) {S : Matrix n n A} (hS : ∀ i j, S i j ∈ I)
    (h0 : ∀ i j, c i = c j → S i j = 0)
    (hC : ∀ i j, c i ≠ c j →
      (exp S * (diagonal (fun i ↦ (d i : A)) * M) * exp (-S)) i j = 0) (i j : n) :
    (d i : A) * (exp S * (diagonal (fun i ↦ (d i : A)) * M) * exp (-S)) j i =
      (exp S * (diagonal (fun i ↦ (d i : A)) * M) * exp (-S)) i j * d j := by
  set D : (Matrix n n A)ˣ := ⟨diagonal fun i ↦ (d i : A), diagonal fun i ↦ ((d i)⁻¹ : Aˣ),
    by simp, by simp⟩ with hD
  set Φ : Matrix n n A → Matrix n n A := fun X ↦ D * Xᵀ * (D⁻¹ : (Matrix n n A)ˣ) with hΦ
  have hΦapply (X : Matrix n n A) (a b : n) : Φ X a b = d a * X b a * ((d b)⁻¹ : Aˣ) := by
    simp [hΦ, hD, mul_diagonal, diagonal_mul]
  have hexp (X : Matrix n n A) (hX : IsNilpotent X) : exp (Φ (-X)) = Φ (exp (-X)) ∧
      exp (-Φ (-X)) = Φ (exp X) := by
    have key (Y : Matrix n n A) (hY : IsNilpotent Y) : exp (Φ Y) = Φ (exp Y) := by
      obtain ⟨k, hk⟩ := hY
      have hpow (l : ℕ) : Φ Y ^ l = Φ (Y ^ l) := by
        simp only [hΦ, Units.conj_pow, transpose_pow]
      rw [exp_eq_sum (k := k) (by rw [hpow, hk]; simp [hΦ]), exp_eq_sum hk]
      simp only [hΦ, Units.conj_pow, transpose_pow, transpose_sum, transpose_smul, Finset.mul_sum,
        Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    have hneg : -Φ (-X) = Φ X := by simp [hΦ]
    exact ⟨key _ hX.neg, hneg ▸ key X hX⟩
  have hn : IsNilpotent S := isNilpotent_of_forall_mem hI hS
  set T := diagonal (fun i ↦ (d i : A)) * M with hT
  have hΦT : Φ T = T := by
    change (D : Matrix n n A) * ((D : Matrix n n A) * M)ᵀ * (D⁻¹ : (Matrix n n A)ˣ) =
      (D : Matrix n n A) * M
    have hDt : (D : Matrix n n A)ᵀ = D := diagonal_transpose _
    rw [transpose_mul, hDt, hMsymm, ← mul_assoc, mul_assoc _ (D : Matrix n n A), Units.mul_inv,
      mul_one]
  have hΦmul (X Y : Matrix n n A) : Φ (X * Y) = Φ Y * Φ X := by
    simp only [hΦ, transpose_mul, mul_assoc, Units.inv_mul_cancel_left]
  have hconj : exp (Φ (-S)) * T * exp (-Φ (-S)) = Φ (exp S * T * exp (-S)) := by
    rw [(hexp S hn).1, (hexp S hn).2, hΦmul, hΦmul, hΦT, mul_assoc]
  have huniq : Φ (-S) = S := by
    refine (existsUnique_exp_conj_charge hI c d hd hM).unique ⟨fun a b ↦ ?_, fun a b h ↦ ?_,
      fun a b h ↦ ?_⟩ ⟨hS, h0, hC⟩
    · rw [hΦapply, Matrix.neg_apply]
      exact I.mul_mem_right _ (I.mul_mem_left _ (neg_mem (hS b a)))
    · rw [hΦapply, Matrix.neg_apply, h0 b a h.symm]
      simp
    · rw [← hT, hconj, hΦapply, hC b a h.symm]
      simp
  have h := hΦapply (exp S * T * exp (-S)) i j
  rw [← hconj, huniq] at h
  rw [h, Units.inv_mul_cancel_right]

end Matrix
