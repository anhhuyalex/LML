/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.RingTheory.Henselian
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.Matrix.IdealEntries

/-!
# The dominant eigenvalue of a perturbed rank one projector

Let `R` be Henselian at an ideal `I`, for example `I`-adically complete, and let `T` be a square
matrix which modulo `I` is the projector on one coordinate `i`. Then `T` has an eigenvalue `μ ≡ 1`
with a rank one idempotent `P` commuting with `T`, and the powers of `T` are `μ ^ N • P` up to
`I ^ N`. The eigenvectors are a column and a row of the adjugate of `μ - T`.

This is the algebraic form of the perturbation theory of a simple eigenvalue of a transfer matrix.
No analysis enters: `R` can be a ring of formal power series.

## Main results

* `Matrix.exists_isIdempotentElem_of_map_eq_single`: the eigenvalue and its projector.
* `Matrix.exists_pow_apply_sub_mem_pow`: the diagonal entry of `T ^ N` is `a * μ ^ N` up to
  `I ^ N`.

## References

* Jinzheng Li, Yuqi Li, Yidi Qi, Hao-Yu Sun, *Differential transcendence and non-holonomicity of the
  three-dimensional Ising model*, arXiv:2612.02396, proof of Lemma A.2, which uses the Riesz
  projection of a convergent transfer matrix. The statement and proof here are algebraic and are
  taken from no source.
-/

public section

open Polynomial

namespace Matrix

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- In a Henselian ring at `I`, an element which is one modulo `I` is a unit. -/
private lemma isUnit_of_mk_eq_one {I : Ideal R} [HenselianRing R I] {x : R}
    (hx : Ideal.Quotient.mk I x = 1) : IsUnit x := by
  exact Ideal.isUnit_of_sub_one_mem_jacobson x
    (HenselianRing.jac (I := I) (Ideal.Quotient.eq.1 (hx.trans (map_one _).symm)))

/-- If `T` is the projector on `i` modulo `I`, its characteristic polynomial has a simple root
`1` modulo `I`. -/
private lemma exists_isRoot_charpoly_sub_one_mem {I : Ideal R} [HenselianRing R I]
    {T : Matrix ι ι R} {i : ι} (hT : T.map (Ideal.Quotient.mk I) = single i i 1) :
    ∃ μ, T.charpoly.IsRoot μ ∧ μ - 1 ∈ I := by
  have hred : T.charpoly.map (Ideal.Quotient.mk I) =
      (X - 1) * X ^ (Finset.univ.erase i).card := by
    rw [← charpoly_map, hT, ← diagonal_single, charpoly_diagonal,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.prod_const]
    congr 1
    · simp
    · exact Finset.prod_congr rfl fun j hj ↦ by
        rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj), map_zero, sub_zero]
  refine HenselianRing.is_henselian _ T.charpoly_monic 1 ?_ ?_
  · rw [← Ideal.Quotient.eq_zero_iff_mem, ← eval₂_at_apply, ← eval_map, hred]
    simp
  · rw [← eval₂_at_apply, ← eval_map, ← derivative_map, hred, map_one]
    simp [derivative_mul]

/-- The adjugate of `μ - T` is the projector on `i` modulo `I`. -/
private lemma adjugate_map_eq_single {I : Ideal R} {T : Matrix ι ι R} {i : ι}
    (hT : T.map (Ideal.Quotient.mk I) = single i i 1) {μ : R} (hμ : μ - 1 ∈ I) :
    (scalar ι μ - T).adjugate.map (Ideal.Quotient.mk I) = single i i 1 := by
  set f := Ideal.Quotient.mk I
  have hfμ : f μ = 1 := by
    rw [← map_one f]
    exact Ideal.Quotient.eq.2 hμ
  have hMf : f.mapMatrix (scalar ι μ - T) = diagonal (1 - Pi.single i 1) := by
    rw [map_sub, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hT, ← diagonal_single,
      scalar_apply, diagonal_map (map_zero f), diagonal_sub]
    simp [hfμ, Pi.sub_def]
  rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, hMf, adjugate_diagonal, ← diagonal_single]
  refine congrArg diagonal (funext fun k ↦ ?_)
  rcases eq_or_ne k i with rfl | hk
  · rw [Pi.single_eq_same]
    exact Finset.prod_eq_one fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
  · rw [Pi.single_eq_of_ne hk]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk.symm, Finset.mem_univ i⟩) (by simp)

/-- A right and a left eigenvector of `T`, both equal to the `i`-th basis vector modulo `I`. -/
private lemma exists_eigenvectors_of_map_eq_single {I : Ideal R} [HenselianRing R I]
    {T : Matrix ι ι R} {i : ι} (hT : T.map (Ideal.Quotient.mk I) = single i i 1) :
    ∃ μ : R, ∃ v w : ι → R, μ - 1 ∈ I ∧ T *ᵥ v = μ • v ∧ w ᵥ* T = μ • w ∧
      Ideal.Quotient.mk I ∘ v = Pi.single i 1 ∧ Ideal.Quotient.mk I ∘ w = Pi.single i 1 := by
  obtain ⟨μ, hroot, hμ⟩ := exists_isRoot_charpoly_sub_one_mem hT
  have hadj := adjugate_map_eq_single hT hμ
  set f := Ideal.Quotient.mk I with hf
  set M := scalar ι μ - T with hM
  have hdet : M.det = 0 := by rwa [IsRoot, eval_charpoly] at hroot
  have hentry (a b : ι) : f (M.adjugate a b) = single i i (1 : R ⧸ I) a b := by
    rw [← map_apply (f := f), hadj]
  obtain ⟨d, hd⟩ := (isUnit_of_mk_eq_one (I := I) (x := M.adjugate i i)
    (by rw [← hf, hentry, single_apply_same])).exists_left_inv
  have hfd : f d = 1 := by simpa [hentry] using congrArg f hd
  refine ⟨μ, fun a ↦ d * M.adjugate a i, fun a ↦ d * M.adjugate i a, hμ, ?_, ?_,
    funext fun a ↦ ?_, funext fun a ↦ ?_⟩
  · have hMv : M *ᵥ (M.adjugate *ᵥ Pi.single i d) = 0 := by
      rw [mulVec_mulVec, mul_adjugate, hdet, zero_smul, zero_mulVec]
    have h : (fun a ↦ d * M.adjugate a i) = M.adjugate *ᵥ Pi.single i d := by
      ext a
      simp [mulVec_single, mul_comm]
    rw [← h, hM, sub_mulVec, sub_eq_zero] at hMv
    rw [hM, ← hMv]
    ext a
    simp [mulVec_diagonal]
  · have hwM : (Pi.single i d ᵥ* M.adjugate) ᵥ* M = 0 := by
      rw [vecMul_vecMul, adjugate_mul, hdet, zero_smul, vecMul_zero]
    have h : (fun a ↦ d * M.adjugate i a) = Pi.single i d ᵥ* M.adjugate := by
      ext a
      simp [single_vecMul]
    rw [← h, hM, vecMul_sub, sub_eq_zero] at hwM
    rw [hM, ← hwM]
    ext a
    simp [vecMul_diagonal, mul_comm]
  · simp [hfd, hentry, single_apply, Pi.single_apply, eq_comm]
  · simp [hfd, hentry, single_apply, Pi.single_apply, eq_comm]

/-- **The dominant eigenvalue of a perturbed projector.** If `T` is the projector on the
coordinate `i` modulo `I`, then `T` has an eigenvalue `μ ≡ 1` and an idempotent `P` of rank one
with `T * P = μ • P = P * T`, which is the same projector modulo `I`. -/
theorem exists_isIdempotentElem_of_map_eq_single {I : Ideal R} [HenselianRing R I]
    {T : Matrix ι ι R} {i : ι} (hT : T.map (Ideal.Quotient.mk I) = single i i 1) :
    ∃ μ : R, ∃ P : Matrix ι ι R, μ - 1 ∈ I ∧ IsIdempotentElem P ∧ T * P = μ • P ∧
      P * T = μ • P ∧ P.map (Ideal.Quotient.mk I) = single i i 1 := by
  obtain ⟨μ, v, w, hμ, hTv, hwT, hfv, hfw⟩ := exists_eigenvectors_of_map_eq_single hT
  set f := Ideal.Quotient.mk I with hf
  have hfwv : f (w ⬝ᵥ v) = 1 := by
    rw [f.map_dotProduct, hfv, hfw, single_dotProduct, Pi.single_eq_same, mul_one]
  obtain ⟨e, he⟩ := (isUnit_of_mk_eq_one (I := I) (x := w ⬝ᵥ v) hfwv).exists_left_inv
  have hfe : f e = 1 := by simpa [hfwv] using congrArg f he
  refine ⟨μ, e • vecMulVec v w, hμ, ?_, ?_, ?_, ?_⟩
  · rw [IsIdempotentElem, smul_mul_smul_comm, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_smul,
      mul_assoc, he, mul_one]
  · rw [Matrix.mul_smul, mul_vecMulVec, hTv, smul_vecMulVec, smul_comm]
  · rw [Matrix.smul_mul, vecMulVec_mul, hwT, vecMulVec_smul, smul_comm]
  · ext a b
    have ha := congrFun hfv a
    have hb := congrFun hfw b
    simp only [Function.comp_apply] at ha hb
    change f (e * (v a * w b)) = single i i 1 a b
    rw [map_mul, map_mul, hfe, one_mul, ha, hb]
    simp only [single_apply, Pi.single_apply, ite_and, eq_comm (a := i)]
    split_ifs <;> simp

/-- **The powers of a perturbed projector.** If `T` is the projector on the coordinate `i` modulo
`I`, then `(T ^ N) i i` is `a * μ ^ N` up to `I ^ N`, where `μ ≡ 1` and `a ≡ 1` do not depend
on `N`, and `μ` is an eigenvalue of `T` with an eigenvector `v i = 1`. -/
theorem exists_pow_apply_sub_mem_pow {I : Ideal R} [HenselianRing R I] {T : Matrix ι ι R} {i : ι}
    (hT : T.map (Ideal.Quotient.mk I) = single i i 1) :
    ∃ μ a : R, μ - 1 ∈ I ∧ a - 1 ∈ I ∧ (∃ v : ι → R, v i = 1 ∧ T.mulVec v = μ • v) ∧
      ∀ N ≠ 0, (T ^ N) i i - a * μ ^ N ∈ I ^ N := by
  obtain ⟨μ, P, hμ, hP, hTP, hPT, hPred⟩ := exists_isIdempotentElem_of_map_eq_single hT
  have hPii : P i i - 1 ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, ← map_apply (f := Ideal.Quotient.mk I),
      hPred, single_apply_same, sub_self]
  have hmem (a b : ι) : (T * (1 - P)) a b ∈ I := by
    have h : (T * (1 - P)).map (Ideal.Quotient.mk I) = 0 := by
      rw [← RingHom.mapMatrix_apply, map_mul, map_sub, map_one, RingHom.mapMatrix_apply,
        RingHom.mapMatrix_apply, hT, hPred, mul_sub, mul_one, single_mul_single_same, mul_one,
        sub_self]
    exact Ideal.Quotient.eq_zero_iff_mem.1 (congrFun (congrFun h a) b)
  have hcomm : Commute T (1 - P) := (Commute.one_right T).sub_right (hTP.trans hPT.symm)
  have hpow (N : ℕ) (hN : N ≠ 0) : T ^ N = μ ^ N • P + (T * (1 - P)) ^ N := by
    have h1 : T ^ N * P = μ ^ N • P := by
      clear hN
      induction N with
      | zero => simp
      | succ N ih =>
        rw [pow_succ, Matrix.mul_assoc, hTP, Matrix.mul_smul, ih, smul_smul, pow_succ']
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
    rw [hcomm.mul_pow, hP.one_sub.pow_succ_eq, mul_sub, mul_one, h1, add_sub_cancel]
  have heig : ∃ v : ι → R, v i = 1 ∧ T.mulVec v = μ • v := by
    have hu : IsUnit (P i i) := by
      simpa using Ring.mem_jacobson_iff.1 (HenselianRing.jac hPii) 1
    refine ⟨Ring.inverse (P i i) • P.col i, Ring.inverse_mul_cancel _ hu, ?_⟩
    have hcol : T.mulVec (P.col i) = μ • P.col i :=
      funext fun j ↦ (congrFun₂ hTP j i).trans rfl
    rw [mulVec_smul, hcol, smul_comm]
  refine ⟨μ, P i i, hμ, hPii, heig, fun N hN ↦ ?_⟩
  rw [hpow N hN]
  change μ ^ N * P i i + ((T * (1 - P)) ^ N) i i - P i i * μ ^ N ∈ I ^ N
  rw [mul_comm, add_sub_cancel_left]
  exact pow_apply_mem_pow hmem N i i

end Matrix
