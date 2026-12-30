/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.JordanWigner
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.Wick
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.NoncommRing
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

* `Matrix.of_dotProduct_majorana_eq_of_annihilate`: the Majorana two-point functions of a real
  quasi-free state are a Cayley transform.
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

omit [Fintype ι] in
private lemma map_ofReal_fermionCreation (a : ι) :
    (c† a).map Complex.ofRealHom = fermionCreation ℂ a := by
  ext T S
  simp only [map_apply, fermionCreation_apply, apply_ite Complex.ofRealHom, map_pow, map_neg,
    map_one, map_zero]

private lemma linearCombination_fermionCreation_single (a : ι) :
    Fintype.linearCombination ℂ (fermionCreation ℂ) (Pi.single a 1) = fermionCreation ℂ a := by
  rw [Fintype.linearCombination_apply_single, one_smul]

/-- The Majorana operator `c† - c` over `ℂ` as a combination of modes. -/
private lemma map_ofReal_majorana_sub (a : ι) :
    (c† a - (c† a)ᵀ).map Complex.ofRealHom =
      Fintype.linearCombination ℂ (fermionCreation ℂ) (Pi.single a 1) +
        (Fintype.linearCombination ℂ (fermionCreation ℂ) (-Pi.single a 1))ᵀ := by
  rw [map_neg, linearCombination_fermionCreation_single, transpose_neg, ← sub_eq_add_neg,
    ← map_ofReal_fermionCreation]
  exact map_sub Complex.ofRealHom.mapMatrix _ _

/-- The Majorana operator `c† + c` over `ℂ` as a combination of modes. -/
private lemma map_ofReal_majorana_add (a : ι) :
    (c† a + (c† a)ᵀ).map Complex.ofRealHom =
      Fintype.linearCombination ℂ (fermionCreation ℂ) (Pi.single a 1) +
        (Fintype.linearCombination ℂ (fermionCreation ℂ) (Pi.single a 1))ᵀ := by
  rw [linearCombination_fermionCreation_single, ← map_ofReal_fermionCreation]
  exact map_add Complex.ofRealHom.mapMatrix _ _

/-- From the annihilations of a basis of modes to those of the single sites. -/
private lemma annihilate_map_eq_of_mode {κ : Type*} [Fintype κ] [DecidableEq κ] {y : Finset ι → ℂ}
    {P : Matrix ι κ ℂ} {Q : Matrix κ ι ℂ} (hPQ : P * Q = 1) {g : κ → ℂ}
    (h : ∀ k, (Fintype.linearCombination ℂ (fermionCreation ℂ) fun a ↦ P a k)ᵀ *ᵥ y =
      g k • ((Fintype.linearCombination ℂ (fermionCreation ℂ) fun a ↦ P a k) *ᵥ y))
    {G : Matrix ι ι ℝ} (hG : ∀ a b, (G a b : ℂ) = (P * diagonal g * Q) b a) (a : ι) :
    (fermionCreation ℂ a)ᵀ *ᵥ y = ∑ b, (G a b : ℂ) • (fermionCreation ℂ b *ᵥ y) := by
  have hsum : (fermionCreation ℂ a)ᵀ =
      ∑ k, Q k a • (Fintype.linearCombination ℂ (fermionCreation ℂ) fun b ↦ P b k)ᵀ := by
    simp only [← transpose_smul, ← transpose_sum, ← map_smul, ← map_sum]
    have : ∑ k, Q k a • (fun b ↦ P b k) = Pi.single a 1 := by
      funext b
      have := congrFun (congrFun hPQ b) a
      rw [Matrix.mul_apply, Matrix.one_apply] at this
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm, Pi.single_apply]
        using this
    rw [this, linearCombination_fermionCreation_single]
  have hG' (b : ι) : (G a b : ℂ) = ∑ k, Q k a * g k * P b k := by
    rw [hG, Matrix.mul_apply]
    exact sum_congr rfl fun k _ ↦ by rw [mul_diagonal]; ring
  have hmode (k : κ) : (Fintype.linearCombination ℂ (fermionCreation ℂ) fun b ↦ P b k) *ᵥ y =
      ∑ b, P b k • (fermionCreation ℂ b *ᵥ y) := by
    rw [Fintype.linearCombination_apply, sum_mulVec]
    exact sum_congr rfl fun b _ ↦ smul_mulVec _ _ _
  rw [hsum, sum_mulVec]
  simp only [hG', sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [smul_mulVec, h, hmode, smul_sum, smul_sum]
  exact sum_congr rfl fun b _ ↦ by rw [smul_smul, smul_smul]

/-- Annihilation relations of a real state that hold over `ℂ` hold over `ℝ`. -/
private lemma annihilate_eq_of_map_annihilate {x : Finset ι → ℝ} {G : Matrix ι ι ℝ}
    (h : ∀ a, (fermionCreation ℂ a)ᵀ *ᵥ (Complex.ofRealHom ∘ x) =
      ∑ b, (G a b : ℂ) • (fermionCreation ℂ b *ᵥ (Complex.ofRealHom ∘ x))) (a : ι) :
    (c† a)ᵀ *ᵥ x = ∑ b, G a b • (c† b *ᵥ x) := by
  have hmap (M : Matrix (Finset ι) (Finset ι) ℝ) :
      Complex.ofRealHom ∘ (M *ᵥ x) = M.map Complex.ofRealHom *ᵥ (Complex.ofRealHom ∘ x) :=
    funext (Complex.ofRealHom.map_mulVec M x)
  have hb (b : ι) : fermionCreation ℂ b *ᵥ (Complex.ofRealHom ∘ x) =
      Complex.ofRealHom ∘ (c† b *ᵥ x) := by
    rw [hmap, map_ofReal_fermionCreation]
  have ha : (fermionCreation ℂ a)ᵀ *ᵥ (Complex.ofRealHom ∘ x) =
      Complex.ofRealHom ∘ ((c† a)ᵀ *ᵥ x) := by
    rw [hmap, transpose_map, map_ofReal_fermionCreation]
  refine Complex.ofRealHom.injective.comp_left (funext fun S ↦ ?_)
  have := congrFun (h a) S
  rw [ha] at this
  simp only [hb] at this
  simpa [Finset.sum_apply] using this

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
  set m : Fin N → (ι → ℂ) × (ι → ℂ) :=
    fun j ↦ (Pi.single (i j.castSucc) 1, -Pi.single (i j.castSucc) 1) with hm
  set n : Fin N → (ι → ℂ) × (ι → ℂ) :=
    fun j ↦ (Pi.single (i j.succ) 1, Pi.single (i j.succ) 1) with hn
  have hA (j : Fin N) : ((c† (i j.castSucc) - (c† (i j.castSucc))ᵀ)).map f =
      Fintype.linearCombination ℂ (fermionCreation ℂ) (m j).1 +
        (Fintype.linearCombination ℂ (fermionCreation ℂ) (m j).2)ᵀ :=
    map_ofReal_majorana_sub _
  have hB (j : Fin N) : ((c† (i j.succ) + (c† (i j.succ))ᵀ)).map f =
      Fintype.linearCombination ℂ (fermionCreation ℂ) (n j).1 +
        (Fintype.linearCombination ℂ (fermionCreation ℂ) (n j).2)ᵀ :=
    map_ofReal_majorana_add _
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

/-- One plus a real antisymmetric matrix is invertible. -/
private lemma det_one_add_ne_zero {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {G : Matrix ι ι K} (hG : Gᵀ = -G) : (1 + G).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, hGv⟩ := exists_mulVec_eq_zero_iff.2 h
  have h0 : v ⬝ᵥ (G *ᵥ v) = 0 := by
    have h1 : v ⬝ᵥ (G *ᵥ v) = -(v ⬝ᵥ (G *ᵥ v)) := by
      conv_lhs => rw [dotProduct_mulVec, ← mulVec_transpose, hG, neg_mulVec, neg_dotProduct,
        dotProduct_comm]
    linarith
  have h2 := congrArg (v ⬝ᵥ ·) hGv
  simp only [add_mulVec, one_mulVec, dotProduct_add, h0, add_zero, dotProduct_zero] at h2
  exact hv (dotProduct_self_eq_zero.1 h2)

/-- The column `a` is the creation of the mode `a` on `x`. -/
local notation "𝒱[" x "]" => (of fun S a ↦ (c† a *ᵥ x) S : Matrix (Finset ι) ι ℝ)

/-- The column `a` is the annihilation of the mode `a` on `x`. -/
local notation "𝒲[" x "]" => (of fun S a ↦ ((c† a)ᵀ *ᵥ x) S : Matrix (Finset ι) ι ℝ)

private lemma dotProduct_mulVec_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) (x y : n → ℝ) : (A *ᵥ x) ⬝ᵥ (B *ᵥ y) = x ⬝ᵥ ((Aᵀ * B) *ᵥ y) := by
  rw [← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]

private lemma annihilations_eq_neg_mul {x : Finset ι → ℝ} {G : Matrix ι ι ℝ} (hG : Gᵀ = -G)
    (h : ∀ a, (c† a)ᵀ *ᵥ x = ∑ b, G a b • (c† b *ᵥ x)) : 𝒲[x] = -(𝒱[x] * G) := by
  have : 𝒲[x] = 𝒱[x] * Gᵀ := by
    ext S a
    simp only [of_apply, h a, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply, mul_comm]
  rw [this, hG, Matrix.mul_neg]

/-- The Gram matrix `N` of the creations on a quasi-free state satisfies `N (1 - G²) = x ⬝ᵥ x`. -/
private lemma gram_creations_mul {x : Finset ι → ℝ} {G : Matrix ι ι ℝ} (hG : Gᵀ = -G)
    (h : ∀ a, (c† a)ᵀ *ᵥ x = ∑ b, G a b • (c† b *ᵥ x)) :
    (𝒱[x])ᵀ * 𝒱[x] * (1 - G) * (1 + G) = (x ⬝ᵥ x) • 1 := by
  have hWV := annihilations_eq_neg_mul hG h
  set V : Matrix (Finset ι) ι ℝ := 𝒱[x] with hV
  set W : Matrix (Finset ι) ι ℝ := 𝒲[x] with hW
  set N : Matrix ι ι ℝ := Vᵀ * V with hN
  have h1 : N + Wᵀ * W = (x ⬝ᵥ x) • 1 := by
    ext a b
    change (c† a *ᵥ x) ⬝ᵥ (c† b *ᵥ x) + ((c† a)ᵀ *ᵥ x) ⬝ᵥ ((c† b)ᵀ *ᵥ x) = _
    rw [dotProduct_comm ((c† a)ᵀ *ᵥ x), dotProduct_mulVec_mulVec,
      dotProduct_mulVec_mulVec, transpose_transpose, ← dotProduct_add,
      ← add_mulVec, fermionCreation_transpose_mul_add_mul_swap, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp
  have h2 : (Wᵀ * V)ᵀ = -(Wᵀ * V) := by
    ext a b
    change ((c† b)ᵀ *ᵥ x) ⬝ᵥ (c† a *ᵥ x) = -(((c† a)ᵀ *ᵥ x) ⬝ᵥ (c† b *ᵥ x))
    rw [dotProduct_mulVec_mulVec, dotProduct_mulVec_mulVec, transpose_transpose,
      transpose_transpose,
      eq_neg_of_add_eq_zero_left (fermionCreation_mul_add_mul_swap (R := ℝ) b a), neg_mulVec,
      dotProduct_neg]
  have hWtV : Wᵀ * V = G * N := by
    rw [hWV, transpose_neg, transpose_mul, hG]
    simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc, hN]
  have hNt : Nᵀ = N := by rw [hN, transpose_mul, transpose_transpose]
  have hcomm : N * G = G * N := by
    rw [hWtV, transpose_mul, hNt, hG, Matrix.mul_neg] at h2
    exact neg_injective h2
  have hN1 : N * (1 - G) * (1 + G) = (x ⬝ᵥ x) • 1 := by
    have hWW : Wᵀ * W = -(N * G * G) := by
      rw [hWV, Matrix.mul_neg, ← Matrix.mul_assoc, ← hWV, hWtV, ← hcomm]
    rw [← h1, hWW]
    noncomm_ring
  exact hN1

/-- **The Majorana two-point functions of a real quasi-free state are a Cayley transform.** Let the
annihilations of `x` be combinations of the creations, `c_a x = ∑ b, G a b • c†_b x`, with `G`
antisymmetric. Then the matrix of the two-point functions of `c† - c` and `c† + c` in `x` is
`(x ⬝ᵥ x) • (G - 1) * (G + 1)⁻¹`. -/
theorem of_dotProduct_majorana_eq_of_annihilate {x : Finset ι → ℝ} {G : Matrix ι ι ℝ}
    (hG : Gᵀ = -G) (h : ∀ a, (c† a)ᵀ *ᵥ x = ∑ b, G a b • (c† b *ᵥ x)) :
    (of fun a b ↦ x ⬝ᵥ ((c† a - (c† a)ᵀ) *ᵥ ((c† b + (c† b)ᵀ) *ᵥ x))) =
      (x ⬝ᵥ x) • ((G - 1) * (G + 1)⁻¹) := by
  have hWV := annihilations_eq_neg_mul hG h
  have hN1 := gram_creations_mul hG h
  set V : Matrix (Finset ι) ι ℝ := 𝒱[x] with hV
  set W : Matrix (Finset ι) ι ℝ := 𝒲[x] with hW
  set N : Matrix ι ι ℝ := Vᵀ * V with hN
  have hM : (of fun a b ↦ x ⬝ᵥ ((c† a - (c† a)ᵀ) *ᵥ ((c† b + (c† b)ᵀ) *ᵥ x))) =
      (W - V)ᵀ * (V + W) := by
    ext a b
    change _ = ((c† a)ᵀ *ᵥ x - c† a *ᵥ x) ⬝ᵥ (c† b *ᵥ x + (c† b)ᵀ *ᵥ x)
    rw [of_apply, ← sub_mulVec, ← add_mulVec, dotProduct_mulVec_mulVec, transpose_sub,
      transpose_transpose, mulVec_mulVec]
  have hdet : IsUnit (G + 1).det := by
    rw [add_comm]
    exact (det_one_add_ne_zero hG).isUnit
  have hfac : (W - V)ᵀ * (V + W) = -((1 - G) * N * (1 - G)) := by
    have e1 : W - V = -(V * (1 + G)) := by
      rw [hWV, Matrix.mul_add, Matrix.mul_one]
      abel
    have e2 : V + W = V * (1 - G) := by
      rw [hWV, Matrix.mul_sub, Matrix.mul_one, sub_eq_add_neg]
    rw [e1, e2, transpose_neg, transpose_mul, transpose_add, transpose_one, hG, ← sub_eq_add_neg,
      hN]
    simp only [Matrix.neg_mul, Matrix.mul_assoc]
  have hkey : (W - V)ᵀ * (V + W) * (G + 1) = (x ⬝ᵥ x) • (G - 1) := by
    rw [hfac, add_comm G, Matrix.neg_mul, Matrix.mul_assoc (1 - G) N,
      Matrix.mul_assoc (1 - G), hN1, Matrix.mul_smul, Matrix.mul_one, ← smul_neg, neg_sub]
  rw [hM, ← mul_nonsing_inv_cancel_right (G + 1) ((W - V)ᵀ * (V + W)) hdet, hkey, smul_mul]

/-- **The Majorana two-point functions in a basis of modes.** Let `P` be a change of basis of the
modes with inverse `Q`, and let the annihilation of each mode `k` of the real state `x` be `g k`
times its creation. If `G = -P diag(g) Q` is real and antisymmetric, then the matrix of the
two-point functions of `c† - c` and `c† + c` is `(x ⬝ᵥ x) • P diag(-(1 + g) / (1 - g)) Q`. -/
theorem map_of_dotProduct_majorana_eq_of_mode_annihilate {κ : Type*} [Fintype κ] [DecidableEq κ]
    {x : Finset ι → ℝ} {P : Matrix ι κ ℂ} {Q : Matrix κ ι ℂ} (hPQ : P * Q = 1) (hQP : Q * P = 1)
    {g : κ → ℂ} (hg : ∀ k, g k ≠ 1)
    (h : ∀ k, (Fintype.linearCombination ℂ (fermionCreation ℂ) fun a ↦ P a k)ᵀ *ᵥ
        (Complex.ofRealHom ∘ x) = g k •
      ((Fintype.linearCombination ℂ (fermionCreation ℂ) fun a ↦ P a k) *ᵥ
        (Complex.ofRealHom ∘ x)))
    {G : Matrix ι ι ℝ} (hG : Gᵀ = -G) (hGc : G.map Complex.ofRealHom = -(P * diagonal g * Q)) :
    (of fun a b ↦ x ⬝ᵥ ((c† a - (c† a)ᵀ) *ᵥ ((c† b + (c† b)ᵀ) *ᵥ x))).map Complex.ofRealHom =
      ((x ⬝ᵥ x : ℝ) : ℂ) • (P * diagonal (fun k ↦ -(1 + g k) / (1 - g k)) * Q) := by
  set f := Complex.ofRealHom with hf
  have hGab (a b : ι) : (G a b : ℂ) = (P * diagonal g * Q) b a := by
    have := congrFun (congrFun hGc b) a
    rw [map_apply, show G b a = -G a b from congrFun (congrFun hG a) b, map_neg,
      Matrix.neg_apply, neg_inj] at this
    exact this
  have hann : ∀ a, (c† a)ᵀ *ᵥ x = ∑ b, G a b • (c† b *ᵥ x) :=
    annihilate_eq_of_map_annihilate (annihilate_map_eq_of_mode hPQ h hGab)
  rw [of_dotProduct_majorana_eq_of_annihilate hG hann]
  have hdet : IsUnit (G + 1).det := by
    rw [add_comm]
    exact (det_one_add_ne_zero hG).isUnit
  have hadd (d : κ → ℂ) (c : ℂ) :
      P * diagonal d * Q + c • 1 = P * diagonal (fun k ↦ d k + c) * Q := by
    rw [← diagonal_add, ← smul_one_eq_diagonal, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, hPQ]
  have hneg : G.map f = P * diagonal (fun k ↦ -g k) * Q := by
    rw [hGc, ← diagonal_neg, Matrix.mul_neg, Matrix.neg_mul]
  have hplus : (G + 1).map f = P * diagonal (fun k ↦ 1 - g k) * Q := by
    rw [← RingHom.mapMatrix_apply, map_add, map_one, RingHom.mapMatrix_apply, hneg,
      ← one_smul ℂ (1 : Matrix ι ι ℂ), hadd]
    simp only [neg_add_eq_sub]
  have hminus : (G - 1).map f = P * diagonal (fun k ↦ -(1 + g k)) * Q := by
    rw [← RingHom.mapMatrix_apply, map_sub, map_one, RingHom.mapMatrix_apply, hneg,
      sub_eq_add_neg, ← neg_one_smul ℂ (1 : Matrix ι ι ℂ), hadd]
    simp only [neg_add, add_comm]
  have hprod : P * diagonal (fun k ↦ -(1 + g k) / (1 - g k)) * Q *
      (P * diagonal (fun k ↦ 1 - g k) * Q) = P * diagonal (fun k ↦ -(1 + g k)) * Q := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q P, hQP, Matrix.one_mul, ← Matrix.mul_assoc (diagonal _) (diagonal _),
      diagonal_mul_diagonal]
    exact congrArg (fun d ↦ P * (diagonal d * Q))
      (funext fun k ↦ div_mul_cancel₀ _ (sub_ne_zero.2 (hg k).symm))
  have hcay : ((G - 1) * (G + 1)⁻¹).map f =
      P * diagonal (fun k ↦ -(1 + g k) / (1 - g k)) * Q := by
    have h1 : ((G - 1) * (G + 1)⁻¹) * (G + 1) = G - 1 := nonsing_inv_mul_cancel_right _ _ hdet
    have h2 := congrArg f.mapMatrix h1
    rw [map_mul] at h2
    simp only [RingHom.mapMatrix_apply] at h2
    rw [hplus, hminus, ← hprod] at h2
    have hinv : (P * diagonal (fun k ↦ 1 - g k) * Q).det ≠ 0 := by
      rw [← hplus, ← RingHom.mapMatrix_apply, ← f.map_det]
      exact (map_ne_zero f).2 hdet.ne_zero
    have h3 := congrArg (· * (P * diagonal (fun k ↦ 1 - g k) * Q)⁻¹) h2
    simpa only [mul_nonsing_inv_cancel_right _ _ hinv.isUnit] using h3
  rw [← hcay]
  ext a b
  rw [map_apply, Matrix.smul_apply, Matrix.smul_apply, map_apply, smul_eq_mul, smul_eq_mul,
    map_mul]
  rfl

end Chain

end Matrix
