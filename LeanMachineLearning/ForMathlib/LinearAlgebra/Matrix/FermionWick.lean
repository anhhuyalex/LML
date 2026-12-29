/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.JordanWigner
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.Wick
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
public import Mathlib.Basic.Complex.Basic

/-!
# Wick's theorem on a quasi-free state of fermions

A *mode* is a pair `m = (α, β)` of coefficient vectors, with operator
`Φ m = c†(α) + c(β)` (the annihilation part being the transpose of creation). A state `x` with
`x ⬝ᵥ x ≠ 0` is *quasi-free* when modes `l i`, one for each site, kill it and are, together with
their swaps, linearly independent. Every mode is then the sum of an annihilator of `x` and the
transpose of one, and Wick's theorem applies to `x`. This holds over any field of characteristic not
two.

## Main results

* `Matrix.fermion_wick_det`: the expectation of an alternating string of two families of modes in a
  quasi-free state is the determinant of the two-point functions.
* `Matrix.sum_symmDiff_mul_div_eq_det`: the two-point function of the ends of a chain in a real
  quasi-free state is a determinant.

## References

* G. C. Wick, *The evaluation of the collision matrix*, Phys. Rev. 80 (1950), 268–272.
* E. Lieb, T. Schultz, D. Mattis, *Two soluble models of an antiferromagnetic chain*,
  Ann. Physics 16 (1961), 407–466.
-/

public section

open Finset

/-- **A family of `2 × 2` changes of basis keeps a family linearly independent**: if `x` and `y`
are jointly independent and `a k * d k ≠ b k * c k`, then the vectors `a k • x k + b k • y k` and
`c k • x k + d k • y k` are jointly independent. -/
theorem LinearIndependent.sum_elim_smul_add_smul {R M κ : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Finite κ] {x y : κ → M}
    (h : LinearIndependent R (Sum.elim x y)) {a b c d : κ → R}
    (hdet : ∀ k, a k * d k ≠ b k * c k) :
    LinearIndependent R (Sum.elim (fun k ↦ a k • x k + b k • y k)
      fun k ↦ c k • x k + d k • y k) := by
  cases nonempty_fintype κ
  refine Fintype.linearIndependent_iff.2 fun g hg ↦ ?_
  have h0 := Fintype.linearIndependent_iff.1 h
    (Sum.elim (fun k ↦ g (.inl k) * a k + g (.inr k) * c k)
      fun k ↦ g (.inl k) * b k + g (.inr k) * d k) (by
    rw [← hg]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, smul_add, smul_smul, add_smul,
      sum_add_distrib]
    abel)
  have key (k : κ) : g (.inl k) = 0 ∧ g (.inr k) = 0 := by
    have e1 : g (.inl k) * a k + g (.inr k) * c k = 0 := h0 (.inl k)
    have e2 : g (.inl k) * b k + g (.inr k) * d k = 0 := h0 (.inr k)
    have hd : a k * d k - b k * c k ≠ 0 := sub_ne_zero.2 (hdet k)
    exact ⟨(mul_eq_zero.1 (show g (.inl k) * (a k * d k - b k * c k) = 0 by
        linear_combination d k * e1 - c k * e2)).resolve_right hd,
      (mul_eq_zero.1 (show g (.inr k) * (a k * d k - b k * c k) = 0 by
        linear_combination a k * e2 - b k * e1)).resolve_right hd⟩
  rintro (k | k)
  exacts [(key k).1, (key k).2]

namespace Matrix

variable {ι K : Type*} [Fintype ι] [LinearOrder ι] [Field K]

local notation "C†" => Fintype.linearCombination K (fermionCreation K)

local notation:max "Φ " m:max => (C† (Prod.fst m) + (C† (Prod.snd m))ᵀ)

/-- The anticommutator of two modes is a scalar. -/
theorem fermionMode_anticomm (m n : (ι → K) × (ι → K)) :
    Φ m * Φ n + Φ n * Φ m = (m.1 ⬝ᵥ n.2 + m.2 ⬝ᵥ n.1) • 1 := by
  have h1 := linearCombination_fermionCreation_mul_add_mul_swap m.1 n.1
  have h2 := congrArg transpose (linearCombination_fermionCreation_mul_add_mul_swap n.2 m.2)
  have h3 := linearCombination_fermionCreation_transpose_mul_add_mul_swap m.2 n.1
  have h4 := linearCombination_fermionCreation_transpose_mul_add_mul_swap n.2 m.1
  rw [transpose_add, transpose_mul, transpose_mul, transpose_zero] at h2
  rw [dotProduct_comm m.1, add_comm (n.2 ⬝ᵥ m.1), add_smul, ← h3, ← h4]
  simp only [add_mul, mul_add]
  linear_combination (norm := abel) h1 + h2

private lemma mode_transpose (m : (ι → K) × (ι → K)) : (Φ m)ᵀ = Φ m.swap := by
  rw [transpose_add, transpose_transpose, add_comm, Prod.fst_swap, Prod.snd_swap]

private lemma dotProduct_mode_transpose_mulVec (m : (ι → K) × (ι → K)) (x y : Finset ι → K) :
    x ⬝ᵥ ((Φ m)ᵀ *ᵥ y) = (Φ m *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, vecMul_transpose]

/-- **Every mode splits** into an annihilator of the state and the transpose of one. -/
private lemma exists_annihilator_decomposition {x : Finset ι → K}
    {l : ι → (ι → K) × (ι → K)} (hl : LinearIndependent K (Sum.elim l (Prod.swap ∘ l)))
    (h : ∀ i, Φ (l i) *ᵥ x = 0) (m : (ι → K) × (ι → K)) :
    ∃ a b : (ι → K) × (ι → K), Φ a *ᵥ x = 0 ∧ Φ b *ᵥ x = 0 ∧ m = a + b.swap := by
  have hkill (c : ι → K) : Φ (∑ i, c i • l i) *ᵥ x = 0 := by
    obtain ⟨F, hF⟩ : ∃ F : (ι → K) × (ι → K) →ₗ[K] Matrix (Finset ι) (Finset ι) K,
        ∀ m, F m = Φ m :=
      ⟨C† ∘ₗ LinearMap.fst K _ _ + (transposeLinearEquiv (Finset ι) (Finset ι) K K).toLinearMap ∘ₗ
        C† ∘ₗ LinearMap.snd K _ _, fun _ ↦ rfl⟩
    rw [← hF, map_sum, sum_mulVec]
    exact sum_eq_zero fun i _ ↦ by rw [map_smul, smul_mulVec, hF, h, smul_zero]
  have hspan := hl.span_eq_top_of_card_eq_finrank' (by
    rw [Fintype.card_sum, Module.finrank_prod, Module.finrank_fintype_fun_eq_card])
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1
    (hspan ▸ Submodule.mem_top : m ∈ Submodule.span K (Set.range (Sum.elim l (Prod.swap ∘ l))))
  refine ⟨∑ i, c (.inl i) • l i, ∑ i, c (.inr i) • l i, hkill _, hkill _, ?_⟩
  have hswap : (∑ i, c (.inr i) • l i).swap = ∑ i, c (.inr i) • (l i).swap :=
    map_sum (LinearEquiv.prodComm K (ι → K) (ι → K)) _ _
  rw [hswap, ← hc, Fintype.sum_sum_type]
  rfl

/-- The anticommutator of two annihilators of a nonzero state vanishes. -/
private lemma anticomm_eq_zero_of_annihilate {x : Finset ι → K} (hx : x ≠ 0)
    {u v : (ι → K) × (ι → K)} (hu : Φ u *ᵥ x = 0) (hv : Φ v *ᵥ x = 0) :
    Φ u * Φ v + Φ v * Φ u = 0 := by
  have h0 := congrArg (· *ᵥ x) (fermionMode_anticomm u v)
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hu, hv, mulVec_zero, mulVec_zero,
    add_zero, smul_mulVec, one_mulVec] at h0
  rw [fermionMode_anticomm, (smul_eq_zero.1 h0.symm).resolve_right hx, zero_smul]

/-- The anticommutator of an annihilator of `x` with the transpose of another one is the two-point
function of the two modes they belong to. -/
private lemma anticomm_eq_twoPoint {x : Finset ι → K} (hxx : x ⬝ᵥ x ≠ 0)
    (u v u' v' : (ι → K) × (ι → K)) (hv : Φ v *ᵥ x = 0) (hu' : Φ u' *ᵥ x = 0)
    (hu : Φ u *ᵥ x = 0) : Φ u * (Φ v')ᵀ + (Φ v')ᵀ * Φ u =
      (x ⬝ᵥ (((Φ v)ᵀ + Φ u) *ᵥ (((Φ v')ᵀ + Φ u') *ᵥ x)) / (x ⬝ᵥ x)) • 1 := by
  obtain ⟨s, hs⟩ : ∃ s : K, Φ u * (Φ v')ᵀ + (Φ v')ᵀ * Φ u = s • 1 := by
    rw [mode_transpose]
    exact ⟨_, fermionMode_anticomm u v'.swap⟩
  have h1 := congrArg (x ⬝ᵥ ·) (congrArg (· *ᵥ x) hs)
  rw [add_mulVec (Φ u * (Φ v')ᵀ), ← mulVec_mulVec x (Φ u), ← mulVec_mulVec x (Φ v')ᵀ, hu,
    mulVec_zero, add_zero, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at h1
  have h2 : x ⬝ᵥ (((Φ v)ᵀ + Φ u) *ᵥ (((Φ v')ᵀ + Φ u') *ᵥ x)) = s * (x ⬝ᵥ x) := by
    rw [add_mulVec (Φ v')ᵀ, hu', add_zero, add_mulVec, dotProduct_add,
      dotProduct_mode_transpose_mulVec v, hv, zero_dotProduct, zero_add, h1]
  rw [h2, mul_div_cancel_right₀ _ hxx, hs]

/-- Two anticommuting matrices with the same symmetry, both symmetric or both antisymmetric, have a
vanishing two-point function in any state. -/
private lemma twoPoint_eq_zero_of_anticomm {n : Type*} [Fintype n] (h2 : (2 : K) ≠ 0) (x : n → K)
    (P Q : Matrix n n K) (s : K) (hPQ : P * Q + Q * P = 0) (hP : Pᵀ = s • P) (hQ : Qᵀ = s • Q) :
    x ⬝ᵥ (P *ᵥ (Q *ᵥ x)) = 0 := by
  have key (A B : Matrix n n K) (hA : Aᵀ = s • A) :
      x ⬝ᵥ (A *ᵥ (B *ᵥ x)) = s * ((A *ᵥ x) ⬝ᵥ (B *ᵥ x)) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA, smul_mulVec, smul_dotProduct, smul_eq_mul]
  have h0 : x ⬝ᵥ (P *ᵥ (Q *ᵥ x)) + x ⬝ᵥ (Q *ᵥ (P *ᵥ x)) = 0 := by
    rw [mulVec_mulVec, mulVec_mulVec, ← dotProduct_add, ← add_mulVec, hPQ, zero_mulVec,
      dotProduct_zero]
  rw [key P Q hP, key Q P hQ, dotProduct_comm (Q *ᵥ x), ← two_mul, mul_eq_zero] at h0
  rw [key P Q hP, h0.resolve_left h2]

/-- **Wick's theorem on a quasi-free state.** Let `x ⬝ᵥ x ≠ 0` and let the modes `l i`, one for each
site, kill `x` and be linearly independent together with their swaps. If the modes `m i` anticommute
with each other and with all `n j`, the modes `n j` anticommute with each other, the `Φ (m i)` are
antisymmetric and the `Φ (n j)` symmetric, then the expectation of `∏ j, Φ (m j) Φ (n j)` in `x` is
the determinant of the two-point functions. -/
theorem fermion_wick_det (h2 : (2 : K) ≠ 0) {x : Finset ι → K} (hxx : x ⬝ᵥ x ≠ 0)
    {l : ι → (ι → K) × (ι → K)} (hl : LinearIndependent K (Sum.elim l (Prod.swap ∘ l))) (h : ∀ i, Φ
    (l i) *ᵥ x = 0) {N : ℕ}
    (m n : Fin N → (ι → K) × (ι → K)) (hm : ∀ i, (Φ (m i))ᵀ = -Φ (m i))
    (hn : ∀ i, (Φ (n i))ᵀ = Φ (n i))
    (hmm : ∀ i j, i ≠ j → Φ (m i) * Φ (m j) + Φ (m j) * Φ (m i) = 0)
    (hnn : ∀ i j, i ≠ j → Φ (n i) * Φ (n j) + Φ (n j) * Φ (n i) = 0)
    (hmn : ∀ i j, Φ (m i) * Φ (n j) + Φ (n j) * Φ (m i) = 0) :
    x ⬝ᵥ ((List.ofFn fun j ↦ Φ (m j) * Φ (n j)).prod *ᵥ x) =
      (of fun i j ↦ x ⬝ᵥ (Φ (m i) *ᵥ (Φ (n j) *ᵥ x)) / (x ⬝ᵥ x)).det * (x ⬝ᵥ x) := by
  have hx : x ≠ 0 := fun h0 ↦ hxx (by rw [h0, zero_dotProduct])
  choose a c ha hc hac using fun i ↦ exists_annihilator_decomposition hl h (m i)
  choose b d hb hd hbd using fun i ↦ exists_annihilator_decomposition hl h (n i)
  have hsplit (u v w : (ι → K) × (ι → K)) (e : w = u + v.swap) : (Φ v)ᵀ + Φ u = Φ w := by
    rw [mode_transpose, e, add_comm, Prod.fst_add, Prod.snd_add, map_add, map_add, transpose_add]
    abel
  have hMm (i) : (Φ (c i))ᵀ + Φ (a i) = Φ (m i) := hsplit _ _ _ (hac i)
  have hMn (i) : (Φ (d i))ᵀ + Φ (b i) = Φ (n i) := hsplit _ _ _ (hbd i)
  have hw := Module.End.wick_det (dotProductBilin K K x) (Ω := x)
    (fun i ↦ toLinAlgEquiv' (Φ (c i))ᵀ) (fun i ↦ toLinAlgEquiv' (Φ (a i)))
    (fun i ↦ toLinAlgEquiv' (Φ (d i))ᵀ) (fun i ↦ toLinAlgEquiv' (Φ (b i)))
    (of fun i j ↦ x ⬝ᵥ (Φ (m i) *ᵥ (Φ (n j) *ᵥ x)) / (x ⬝ᵥ x)) ha hb
    (fun i y ↦ by
      change x ⬝ᵥ ((Φ (c i))ᵀ *ᵥ y) = 0
      rw [dotProduct_mode_transpose_mulVec, hc, zero_dotProduct])
    (fun i y ↦ by
      change x ⬝ᵥ ((Φ (d i))ᵀ *ᵥ y) = 0
      rw [dotProduct_mode_transpose_mulVec, hd, zero_dotProduct])
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [← map_add, ← map_mul] at hw
    have hprod := map_list_prod toLinAlgEquiv'
      (List.ofFn fun j ↦ ((Φ (c j))ᵀ + Φ (a j)) * ((Φ (d j))ᵀ + Φ (b j)))
    rw [List.map_ofFn] at hprod
    simp only [Function.comp_def] at hprod
    rw [← hprod] at hw
    simp only [hMm, hMn] at hw
    exact hw
  all_goals intro i j
  all_goals try intro hij
  all_goals simp only [← map_mul, ← map_add]
  · rw [anticomm_eq_twoPoint hxx (a i) (c i) (a j) (c j) (hc i) (ha j) (ha i), hMm, hMm,
      twoPoint_eq_zero_of_anticomm h2 _ _ _ (-1) (hmm i j hij.ne) (by rw [neg_one_smul, hm]) (by rw
        [neg_one_smul, hm]), zero_div, zero_smul, map_zero]
  · rw [anticomm_eq_zero_of_annihilate hx (ha i) (ha j), map_zero]
  · rw [anticomm_eq_twoPoint hxx (b i) (d i) (b j) (d j) (hd i) (hb j) (hb i), hMn, hMn,
      twoPoint_eq_zero_of_anticomm h2 _ _ _ 1 (hnn i j hij.ne) (by rw [one_smul, hn])
        (by rw [one_smul, hn]),
      zero_div, zero_smul, map_zero]
  · rw [anticomm_eq_zero_of_annihilate hx (hb i) (hb j), map_zero]
  · rw [anticomm_eq_zero_of_annihilate hx (ha i) (hb j), map_zero]
  · rw [anticomm_eq_twoPoint hxx (a i) (c i) (b j) (d j) (hc i) (hb j) (ha i), hMm, hMn, map_smul,
        map_one]
    rfl
  · rw [anticomm_eq_twoPoint hxx (b i) (d i) (a j) (c j) (hd i) (ha j) (hb i), hMm, hMn, map_smul,
        map_one]
    have h0 : x ⬝ᵥ (Φ (m j) *ᵥ (Φ (n i) *ᵥ x)) + x ⬝ᵥ (Φ (n i) *ᵥ (Φ (m j) *ᵥ x)) = 0 := by
      rw [mulVec_mulVec, mulVec_mulVec, ← dotProduct_add, ← add_mulVec, hmn, zero_mulVec,
        dotProduct_zero]
    rw [eq_neg_of_add_eq_zero_right h0, neg_div]
    rfl

section Chain

open scoped symmDiff

local notation "c†" => fermionCreation ℝ

/-- **The two-point function of a chain as a determinant.** Let the real state `x` be quasi-free,
with possibly complex annihilators. Then for consecutive modes `i 0 ⋖ ⋯ ⋖ i N`, the two-point
function of the ends is the determinant of the nearest two-point functions of the Majorana operators
`c† - c` and `c† + c`. -/
theorem sum_symmDiff_mul_div_eq_det {x : Finset ι → ℝ} (hx : x ⬝ᵥ x ≠ 0)
    {l : ι → (ι → ℂ) × (ι → ℂ)} (hl : LinearIndependent ℂ (Sum.elim l (Prod.swap ∘ l)))
    (h : ∀ j, (Fintype.linearCombination ℂ (fermionCreation ℂ) (l j).1 +
      (Fintype.linearCombination ℂ (fermionCreation ℂ) (l j).2)ᵀ) *ᵥ (Complex.ofRealHom ∘ x) = 0)
    {N : ℕ} (i : Fin (N + 1) → ι) (hi : ∀ k : Fin N, i k.castSucc ⋖ i k.succ) :
    (∑ S, x (({i 0} ∆ {i (Fin.last N)}) ∆ S) * x S) / (x ⬝ᵥ x) =
      (of fun j k : Fin N ↦ x ⬝ᵥ ((c† (i j.castSucc) - (c† (i j.castSucc))ᵀ) *ᵥ
        ((c† (i k.succ) + (c† (i k.succ))ᵀ) *ᵥ x)) / (x ⬝ᵥ x)).det := by
  have hmono : StrictMono i := Fin.strictMono_iff_lt_succ.2 fun k ↦ (hi k).lt
  set f := Complex.ofRealHom with hf
  have hc (a : ι) : (c† a).map f = fermionCreation ℂ a := by
    ext T S
    simp only [map_apply, fermionCreation_apply, apply_ite f, map_pow, map_neg, map_one,
      map_zero]
  set m : Fin N → (ι → ℂ) × (ι → ℂ) :=
    fun j ↦ (Pi.single (i j.castSucc) 1, -Pi.single (i j.castSucc) 1) with hm
  set n : Fin N → (ι → ℂ) × (ι → ℂ) :=
    fun j ↦ (Pi.single (i j.succ) 1, Pi.single (i j.succ) 1) with hn
  have hsingle (a : ι) : Fintype.linearCombination ℂ (fermionCreation ℂ) (Pi.single a 1) =
      fermionCreation ℂ a := by
    rw [Fintype.linearCombination_apply_single, one_smul]
  have hA (j : Fin N) : ((c† (i j.castSucc) - (c† (i j.castSucc))ᵀ)).map f =
      Fintype.linearCombination ℂ (fermionCreation ℂ) (m j).1 +
        (Fintype.linearCombination ℂ (fermionCreation ℂ) (m j).2)ᵀ := by
    rw [hm, map_neg, hsingle, transpose_neg, ← sub_eq_add_neg, ← hc]
    exact map_sub f.mapMatrix _ _
  have hB (j : Fin N) : ((c† (i j.succ) + (c† (i j.succ))ᵀ)).map f =
      Fintype.linearCombination ℂ (fermionCreation ℂ) (n j).1 +
        (Fintype.linearCombination ℂ (fermionCreation ℂ) (n j).2)ᵀ := by
    rw [hn, hsingle, ← hc]
    exact map_add f.mapMatrix _ _
  set y := f ∘ x with hy
  have hdot (u v : Finset ι → ℝ) : f (u ⬝ᵥ v) = (f ∘ u) ⬝ᵥ (f ∘ v) := f.map_dotProduct u v
  have hmv (M : Matrix (Finset ι) (Finset ι) ℝ) (u : Finset ι → ℝ) :
      f ∘ (M *ᵥ u) = M.map f *ᵥ (f ∘ u) := funext (f.map_mulVec M u)
  have hyy : y ⬝ᵥ y ≠ 0 := by
    rw [hy, ← hdot]
    exact (map_ne_zero f).2 hx
  have hsum := dotProduct_prod_fermionBond_mulVec (R := ℝ) i hi x x
  have hw := fermion_wick_det (K := ℂ) two_ne_zero hyy hl h m n
    (fun j ↦ by
      rw [← hA, ← transpose_map, transpose_sub, transpose_transpose, ← neg_sub]
      exact map_neg f.mapMatrix _)
    (fun j ↦ by rw [← hB, ← transpose_map, transpose_add, transpose_transpose, add_comm])
    (fun j k hjk ↦ by
      have hne : i j.castSucc ≠ i k.castSucc :=
        hmono.injective.ne (mt (Fin.castSucc_inj.1) hjk)
      rw [fermionMode_anticomm]
      simp [hm, hne.symm])
    (fun j k hjk ↦ by
      have hne : i j.succ ≠ i k.succ := hmono.injective.ne (mt (Fin.succ_inj.1) hjk)
      rw [fermionMode_anticomm]
      simp [hn, hne.symm])
    (fun j k ↦ by
      rw [fermionMode_anticomm]
      simp [hm, hn])
  apply f.injective
  rw [← hsum, map_div₀, f.map_det, hdot, hdot, hmv, ← hy]
  have hprod := map_list_prod f.mapMatrix (List.ofFn fun k : Fin N ↦
    (c† (i k.castSucc) - (c† (i k.castSucc))ᵀ) * (c† (i k.succ) + (c† (i k.succ))ᵀ))
  rw [List.map_ofFn] at hprod
  simp only [Function.comp_def, map_mul] at hprod
  simp only [RingHom.mapMatrix_apply, hA, hB] at hprod
  rw [hprod, hw, mul_div_cancel_right₀ _ hyy]
  refine congrArg det (ext fun j k ↦ ?_)
  simp only [RingHom.mapMatrix_apply, map_apply, of_apply, map_div₀, hdot, hmv, hA, hB, ← hy]

end Chain

end Matrix
