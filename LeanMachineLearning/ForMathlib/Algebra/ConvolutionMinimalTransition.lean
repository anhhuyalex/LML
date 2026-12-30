/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.TreeWeakOrder
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.LinearCombination

/-!
# The minimal transition of a convolution matrix whose bonds have independent boundaries

Let the variable of each bond square to zero and let distinct sets of bonds have distinct
boundaries. If the columns of `V` span subspaces which `T = diagonal d * 𝕄` maps as `N` says,
and both matrices respect the boundary grading, then the entry of `N` from the empty state to the
boundary of all bonds is the sum over the weak orders of the bonds, with weight
`d (∂ B) / (1 - d (∂ B))` on the prefix `B`.

This replaces the comparison of Schur complements in the source: the states `0` and `∂ univ`
commute through `V`, so one column of `T * V = V * N` determines the transition.

## Main results

* `Matrix.apply_eq_weakOrderSum_of_mul_eq_mul`

## References

* Jinzheng Li, Yuqi Li, Yidi Qi, Hao-Yu Sun, *Differential transcendence and non-holonomicity of the
  three-dimensional Ising model*, arXiv:2612.02396, Lemma A.4 and equation (A.4).
-/

public section

open Finset Matrix
open scoped symmDiff

/-- Monomials in variables with vanishing squares: they multiply as disjoint unions. -/
private lemma prod_symmDiff_mul_prod {E A : Type*} [DecidableEq E] [CommSemiring A] (x : E → A)
    (hx : ∀ e, x e * x e = 0) (B C : Finset E) :
    (∏ e ∈ B ∆ C, x e) * ∏ e ∈ C, x e = if C ⊆ B then ∏ e ∈ B, x e else 0 := by
  split_ifs with h
  · rw [symmDiff_of_ge h, prod_sdiff h]
  · obtain ⟨e, he, heB⟩ := not_subset.1 h
    have he' : e ∈ B ∆ C := mem_symmDiff.2 (Or.inr ⟨he, heB⟩)
    rw [← mul_prod_erase _ _ he', ← mul_prod_erase C _ he, mul_mul_mul_comm, hx, zero_mul]

/-- With steps of order two, symmetric differences of bonds add the boundaries. -/
lemma Finset.sum_symmDiff_of_add_self {E H : Type*} [DecidableEq E] [AddCommGroup H] (δ : E → H)
    (hδ : ∀ e, δ e + δ e = 0) (B C : Finset E) :
    ∑ e ∈ B ∆ C, δ e = ∑ e ∈ B, δ e + ∑ e ∈ C, δ e := by
  have h₁ : (∑ e ∈ B ∆ C, δ e) + ∑ e ∈ B ∩ C, δ e = ∑ e ∈ B ∪ C, δ e := by
    rw [← sum_union (disjoint_symmDiff_inf B C)]
    exact sum_congr (symmDiff_sup_inf B C) fun _ _ ↦ rfl
  have h₂ : (∑ e ∈ B ∩ C, δ e) + ∑ e ∈ B ∩ C, δ e = 0 := by
    rw [← sum_add_distrib]
    exact sum_eq_zero fun e _ ↦ hδ e
  rw [← sum_union_inter, ← h₁, add_assoc, h₂, add_zero]

/-- The weak order recursion solves the triangular system of a column. -/
private lemma sum_powerset_mul_prod_eq {E A : Type*} [Fintype E] [DecidableEq E] [CommRing A]
    (x : E → A) (c d φ : Finset E → A) (hc0 : c ∅ = 1)
    (hd : ∀ B : Finset E, B.Nonempty → B ≠ univ → IsUnit (1 - d B))
    (hφ : ∀ B : Finset E, B.Nonempty → B ≠ univ → φ B * (1 - d B) = d B)
    (h : ∀ B : Finset E, B.Nonempty → B ≠ univ →
      c B * ∏ e ∈ B, x e = d B * ((∑ C ∈ B.powerset, c C) * ∏ e ∈ B, x e)) :
    (∑ C ∈ (univ : Finset E).powerset, c C) * ∏ e, x e = c univ * ∏ e, x e +
      weakOrderSum (A := Empty) Empty.elim Empty.elim (∅ : Set Empty) φ univ * ∏ e, x e := by
  set m : Finset E → A := fun B ↦ ∏ e ∈ B, x e with hm
  set W := weakOrderSum (A := Empty) Empty.elim Empty.elim (∅ : Set Empty) φ with hW
  set u : Finset E → A := fun C ↦ if C = ∅ then 1 else φ C * W C with hu
  have hmul {C B : Finset E} (hCB : C ⊆ B) (h' : c C * m C = u C * m C) :
      c C * m B = u C * m B := by
    have : m B = m C * m (B \ C) := by rw [mul_comm]; exact (prod_sdiff hCB).symm
    rw [this, ← mul_assoc, h', mul_assoc]
  have hsum {B : Finset E} (ih : ∀ C ⊂ B, c C * m C = u C * m C) :
      (∑ C ∈ B.powerset, c C) * m B = c B * m B + W B * m B := by
    have hB : B ∉ B.ssubsets := fun h ↦ (mem_ssubsets.1 h).ne rfl
    have hins : B.powerset = insert B B.ssubsets := (insert_erase (mem_powerset_self B)).symm
    have hWB : W B = ∑ C ∈ B.ssubsets, u C := weakOrderSum_eq_of_isEmpty _ _ _ _ _
    rw [hins, sum_insert hB, add_mul, hWB, sum_mul, sum_mul]
    exact congrArg _ (sum_congr rfl fun C hC ↦
      hmul (mem_ssubsets.1 hC).subset (ih C (mem_ssubsets.1 hC)))
  have hcol (B : Finset E) (hB : B ≠ univ) : c B * m B = u B * m B := by
    induction B using Finset.strongInduction with
    | _ B ih =>
      obtain rfl | hBne := B.eq_empty_or_nonempty
      · rw [hc0, show u ∅ = 1 from ite_eq_left rfl]
      have h' := h B hBne hB
      change c B * m B = d B * ((∑ C ∈ B.powerset, c C) * m B) at h'
      rw [hsum fun C hC ↦ ih C hC fun hC' ↦ hB (univ_subset_iff.1 (hC' ▸ hC.subset))] at h'
      have hzero : (1 - d B) * (c B * m B - u B * m B) = 0 := by
        rw [show u B = φ B * W B from ite_eq_right hBne.ne_empty]
        linear_combination h' - W B * m B * hφ B hBne hB
      exact sub_eq_zero.1 ((hd B hBne hB).mul_right_eq_zero.1 hzero)
  exact hsum fun C hC ↦ hcol C hC.ne

namespace Matrix

variable {H E A : Type*} [AddCommGroup H] [DecidableEq H] [Fintype H] [Fintype E] [DecidableEq E]
  [CommRing A]

omit [DecidableEq E] in
/-- The row of the boundary of `B` of the convolution matrix applied to a graded column. -/
private lemma conv_mul_apply_boundary (δ : E → H) (hδ : ∀ e, δ e + δ e = 0)
    (hinj : Function.Injective fun B : Finset E ↦ ∑ e ∈ B, δ e) (x : E → A)
    (hx : ∀ e, x e * x e = 0) (d : H → A) (V : Matrix H H A)
    (hV : ∀ s, (∀ B : Finset E, ∑ e ∈ B, δ e ≠ -s) → V s 0 = 0) (c : Finset E → A)
    (hc : ∀ B : Finset E, V (∑ e ∈ B, δ e) 0 = c B * ∏ e ∈ B, x e) (B : Finset E) :
    ((diagonal d * of fun s s' ↦ ∑ b : Finset E with ∑ e ∈ b, δ e = s' - s,
        ∏ e ∈ b, x e) * V) (∑ e ∈ B, δ e) 0 =
      d (∑ e ∈ B, δ e) * ((∑ C ∈ B.powerset, c C) * ∏ e ∈ B, x e) := by
  classical
  set bd : Finset E → H := fun B ↦ ∑ e ∈ B, δ e with hbd
  have hneg (B : Finset E) : -bd B = bd B := by
    simp only [hbd, ← sum_neg_distrib, neg_eq_of_add_eq_zero_left (hδ _)]
  have hzero : ∀ t ∈ univ, t ∉ (univ : Finset (Finset E)).image bd → V t 0 = 0 := by
    refine fun t _ ht ↦ hV t fun C hC ↦ ht (mem_image.2 ⟨C, mem_univ _, ?_⟩)
    rw [← hneg C, show bd C = -t from hC, neg_neg]
  rw [Matrix.mul_assoc, diagonal_mul, Matrix.mul_apply,
    ← sum_subset (subset_univ (univ.image bd)), sum_image hinj.injOn]
  swap
  · exact fun t ht ht' ↦ by rw [hzero t ht ht', mul_zero]
  have hentry (C : Finset E) :
      (∑ b : Finset E with bd b = bd C - bd B, ∏ e ∈ b, x e) = ∏ e ∈ B ∆ C, x e := by
    have : (univ.filter fun b ↦ bd b = bd C - bd B) = {B ∆ C} := by
      ext b
      rw [mem_filter, mem_singleton, sub_eq_add_neg, hneg, add_comm,
        ← show bd (B ∆ C) = bd B + bd C from Finset.sum_symmDiff_of_add_self δ hδ B C]
      exact ⟨fun h ↦ hinj h.2, fun h ↦ ⟨mem_univ _, h ▸ rfl⟩⟩
    rw [this, sum_singleton]
  have hterm (C : Finset E) : (of fun s s' ↦ ∑ b : Finset E with bd b = s' - s, ∏ e ∈ b, x e)
      (bd B) (bd C) * V (bd C) 0 = if C ⊆ B then c C * ∏ e ∈ B, x e else 0 := by
    rw [of_apply, hentry, show V (bd C) 0 = c C * ∏ e ∈ C, x e from hc C, mul_left_comm,
      prod_symmDiff_mul_prod x hx, mul_ite, mul_zero]
  congr 1
  rw [sum_congr rfl fun C _ ↦ hterm C, ← sum_filter, sum_mul]
  exact sum_congr (by ext; simp) fun _ _ ↦ rfl

/-- **Minimal transition amplitude** (Li, Li, Qi and Sun, Lemma A.4). -/
theorem apply_eq_weakOrderSum_of_mul_eq_mul [Nonempty E] (δ : E → H) (hδ : ∀ e, δ e + δ e = 0)
    (hinj : Function.Injective fun B : Finset E ↦ ∑ e ∈ B, δ e) (x : E → A)
    (hx : ∀ e, x e * x e = 0) (d : H → A) (hd1 : d (∑ e, δ e) = 1)
    (hd : ∀ B : Finset E, B.Nonempty → B ≠ univ → IsUnit (1 - d (∑ e ∈ B, δ e)))
    (φ : Finset E → A)
    (hφ : ∀ B : Finset E, B.Nonempty → B ≠ univ →
      φ B * (1 - d (∑ e ∈ B, δ e)) = d (∑ e ∈ B, δ e))
    {V N : Matrix H H A}
    (hTV : (diagonal d * of fun s s' ↦ ∑ b : Finset E with ∑ e ∈ b, δ e = s' - s,
      ∏ e ∈ b, x e) * V = V * N)
    (hV : ∀ s s', (∀ B : Finset E, ∑ e ∈ B, δ e ≠ s' - s) → V s s' = 0)
    (hVB : ∀ (B : Finset E) s s', ∑ e ∈ B, δ e = s' - s → ∃ c, V s s' = c * ∏ e ∈ B, x e)
    (hV0 : V 0 0 = 1) (hV1 : V (∑ e, δ e) (∑ e, δ e) = 1) (hN0 : N 0 0 = 1)
    (hN : ∀ s, s ≠ 0 → s ≠ ∑ e, δ e → N s 0 = 0) (hN1 : ∃ a, N (∑ e, δ e) 0 = a * ∏ e, x e) :
    N (∑ e, δ e) 0 =
      weakOrderSum (A := Empty) Empty.elim Empty.elim (∅ : Set Empty) φ univ * ∏ e, x e := by
  set bd : Finset E → H := fun B ↦ ∑ e ∈ B, δ e with hbd
  set m : Finset E → A := fun B ↦ ∏ e ∈ B, x e with hm
  set X : H := bd univ with hX
  have hneg (B : Finset E) : -bd B = bd B := by
    simp only [hbd, ← sum_neg_distrib, neg_eq_of_add_eq_zero_left (hδ _)]
  have h0 : bd ∅ = 0 := sum_empty
  have hX0 : X ≠ 0 := fun h ↦ univ_nonempty.ne_empty (hinj (h.trans h0.symm))
  -- the columns of `V` indexed by the two resonant states
  have hVc (B : Finset E) : ∃ c, V (bd B) 0 = c * m B :=
    hVB B _ _ (by rw [zero_sub, hneg])
  choose c hc using hVc
  have hcol (s : H) : (V * N) s 0 = V s 0 + V s X * N X 0 := by
    rw [Matrix.mul_apply, ← sum_subset (subset_univ {0, X}), sum_pair hX0.symm, hN0, mul_one]
    intro t _ ht
    simp only [mem_insert, mem_singleton, not_or] at ht
    rw [hN t ht.1 ht.2, mul_zero]
  have key (B : Finset E) :
      c B * m B + V (bd B) X * N X 0 = d (bd B) * ((∑ C ∈ B.powerset, c C) * m B) := by
    rw [← hc, ← hcol, ← hTV]
    exact conv_mul_apply_boundary δ hδ hinj x hx d V
      (fun s hs ↦ hV s 0 (by simpa only [zero_sub] using hs)) c hc B
  have hzero (B : Finset E) (hB : B ≠ univ) : V (bd B) X * N X 0 = 0 := by
    obtain ⟨c', hc'⟩ := hVB (univ \ B) (bd B) X (eq_sub_iff_add_eq.2 (sum_sdiff (subset_univ B)))
    obtain ⟨a, ha⟩ := hN1
    obtain ⟨e, he⟩ : (univ \ B).Nonempty := sdiff_nonempty.2 fun h ↦
      hB (eq_univ_of_forall fun e ↦ h (mem_univ e))
    have : (∏ e ∈ univ \ B, x e) * ∏ e, x e = 0 := by
      rw [← mul_prod_erase _ x he, ← mul_prod_erase univ x (mem_univ e), mul_mul_mul_comm, hx,
        zero_mul]
    rw [hc', ha, mul_mul_mul_comm, this, mul_zero]
  have hc0 : c ∅ = 1 := by
    have := hc ∅
    rwa [h0, hV0, show m ∅ = 1 from prod_empty, mul_one, eq_comm] at this
  have h := key univ
  rw [← hX, hV1, one_mul, hd1, one_mul,
    sum_powerset_mul_prod_eq x c (fun B ↦ d (bd B)) φ hc0 hd hφ fun B _ hB ↦ by
      have := key B
      rwa [hzero B hB, add_zero] at this] at h
  exact add_left_cancel h

end Matrix
