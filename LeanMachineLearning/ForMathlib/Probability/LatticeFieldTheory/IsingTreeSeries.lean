/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.GasRecursion
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingVirialSeries
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# The Ising lattice gas on a regular tree

The Cayley graph of the free group on `k` letters is the regular tree of degree `2 k`. The density
series of the Ising lattice gas on it, with pair weight `-1` on equal points, `q - 1` on
neighbours and `0` otherwise, is algebraic: it is `T / (1 + T)` with `T = X g (S) ^ (2 k)`,
`g y = (1 + q y) / (1 + y)`, where `S = X g (S) ^ (2 k - 1)`. Consequently the derivative of the
virial series of the tree is algebraic, and subtracting the virial series of the tree from that of
`ℤ ^ d` leaves a differentially transcendental series.

## Main results

* `Ising.isAlgebraic_treeDensity`: the density series of the tree is algebraic.
* `Ising.algebraicIndependent_iterate_derivative_virialSeries_sub_tree`: the difference of the
  virial series of `ℤ ^ d` and of a tree is differentially transcendental.

## References

* J. Li, Y. Li, Y. Qi, H.-Y. Sun, arXiv:2612.31314 (2026), Theorem 6.6, which states the result
  for `d = 3` and the tree of degree six.
* R. J. Baxter, *Exactly Solved Models in Statistical Mechanics*, Academic Press, 1982,
  Chapter 4 (the recursion on the Bethe lattice).
-/

public section

open Finset PowerSeries TauCeti SimpleGraph FreeGroup
open scoped Polynomial

namespace Ising

variable {α L : Type*} [Fintype α] [DecidableEq α] [Field L] [CharZero L]

/-- The pair weight of the isotropic lattice gas with bond parameter `q` on the free group. -/
local notation "χ[" q "]" => fun e : Sym2 (FreeGroup α) ↦
  ite (Sym2.IsDiag e) (-1)
    (@ite _ (∃ (i : α) (x : FreeGroup α), e = s(x, x * FreeGroup.of i))
      (Classical.propDecidable _) (q - 1) 0)

omit [Fintype α] [DecidableEq α] in
private lemma exists_bond_iff (a b : FreeGroup α) :
    (∃ (i : α) (x : FreeGroup α), s(a, b) = s(x, x * of i)) ↔
      ∃ l : α × Bool, b = a * FreeGroup.mk [l] := by
  have hinv (i : α) : FreeGroup.mk [(i, false)] = (of i)⁻¹ := rfl
  have hof (i : α) : FreeGroup.mk [(i, true)] = of i := rfl
  constructor
  · rintro ⟨i, x, h⟩
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(i, true), by rw [hof]⟩
    · exact ⟨(i, false), by rw [hinv, mul_inv_cancel_right]⟩
  · rintro ⟨⟨i, _ | _⟩, rfl⟩
    · refine ⟨i, a * (of i)⁻¹, ?_⟩
      rw [hinv, inv_mul_cancel_right, Sym2.eq_swap]
    · exact ⟨i, a, by rw [hof]⟩

omit [Fintype α] [CharZero L] in
private lemma treeWeight_mul (q : L) (g : FreeGroup α) (e : Sym2 (FreeGroup α)) :
    χ[q] (e.map (g * ·)) = χ[q] e := by
  classical
  induction e with
  | mk a b =>
    have h : (∃ (i : α) (x : FreeGroup α), s(g * a, g * b) = s(x, x * of i)) ↔
        ∃ (i : α) (x : FreeGroup α), s(a, b) = s(x, x * of i) := by
      simp only [exists_bond_iff, mul_assoc, mul_right_inj]
    simp only [Sym2.map_mk, Sym2.mk_isDiag_iff, mul_right_inj]
    exact if_congr Iff.rfl rfl (if_congr h rfl rfl)

omit [Fintype α] [CharZero L] in
private lemma treeWeight_finite [Finite α] (q : L) :
    {h : FreeGroup α | χ[q] s(1, h) ≠ 0}.Finite := by
  classical
  refine ((Set.finite_range fun l : α × Bool ↦ FreeGroup.mk [l]).insert 1).subset fun h hh ↦ ?_
  by_cases h1 : h = 1
  · exact .inl h1
  change χ[q] s(1, h) ≠ 0 at hh
  have hd : ¬Sym2.IsDiag s(1, h) := fun hd ↦ h1 (Sym2.mk_isDiag_iff.1 hd).symm
  simp only [hd, ite_false, ne_eq, ite_eq_right_iff, Classical.not_imp] at hh
  obtain ⟨l, hl⟩ := (exists_bond_iff _ _).1 hh.1
  exact .inr ⟨l, by rw [hl, one_mul]⟩

section Words

omit [Fintype α]

/-- Multiplying on the left by a letter that does not cancel prepends it to the word. -/
private lemma toWord_letter_mul (t : α × Bool) (g : FreeGroup α)
    (h : ∀ u ∈ g.toWord.head?, u ≠ (t.1, !t.2)) :
    (FreeGroup.mk [t] * g).toWord = t :: g.toWord := by
  have hr : IsReduced (t :: g.toWord) := by
    refine List.isChain_cons.2 ⟨fun u hu h1 ↦ ?_, isReduced_toWord⟩
    by_contra h2
    exact h u hu (Prod.ext h1.symm (Bool.eq_not_iff.2 (Ne.symm h2)))
  have e : FreeGroup.mk [t] * g = FreeGroup.mk (t :: g.toWord) := by
    conv_lhs => rw [← mk_toWord (x := g)]
    rw [mul_mk]
    rfl
  rw [e, toWord_mk, IsReduced.reduce_eq hr]

/-- Multiplying a nontrivial word on the right by a letter keeps its first letter, unless the
result is trivial. -/
private lemma head_toWord_mul_letter {a : FreeGroup α} (ha : a ≠ 1) (l : α × Bool)
    (h : a * FreeGroup.mk [l] ≠ 1) : (a * FreeGroup.mk [l]).toWord.head? = a.toWord.head? := by
  have hw : a.toWord ≠ [] := mt toWord_eq_nil_iff.1 ha
  obtain ⟨u, m, hum⟩ := (List.eq_nil_or_concat a.toWord).resolve_left hw
  rw [List.concat_eq_append] at hum
  have hred : IsReduced (u ++ [m]) := hum ▸ isReduced_toWord
  have ha' : a = FreeGroup.mk (u ++ [m]) := by rw [← hum, mk_toWord]
  by_cases hm : m = (l.1, !l.2)
  · have e : a * FreeGroup.mk [l] = FreeGroup.mk u := by
      have hinv : FreeGroup.mk [m] = (FreeGroup.mk [l])⁻¹ := by rw [inv_mk, hm]; rfl
      rw [ha', ← mul_mk, hinv, inv_mul_cancel_right]
    have hu : IsReduced u := (List.isChain_append.1 hred).1
    have hu0 : u ≠ [] := fun h0 ↦ h (by rw [e, h0]; rfl)
    rw [e, toWord_mk, IsReduced.reduce_eq hu, hum, List.head?_append_of_ne_nil _ hu0]
  · have hr : IsReduced (a.toWord ++ [l]) := by
      refine List.isChain_append.2 ⟨isReduced_toWord, List.isChain_singleton _,
        fun x hx y hy h1 ↦ ?_⟩
      rw [hum, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hx
      simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq, List.head?_cons]
        at hx hy
      subst hx hy
      by_contra h2
      exact hm (Prod.ext h1 (Bool.eq_not_iff.2 h2))
    have e : a * FreeGroup.mk [l] = FreeGroup.mk (a.toWord ++ [l]) := by rw [← mul_mk, mk_toWord]
    rw [e, toWord_mk, IsReduced.reduce_eq hr, List.head?_append_of_ne_nil _ hw]

end Words

/-- The reduced words of length at most `d` whose first letter lies in `S`, built by branching. -/
private def tree : ℕ → Finset (α × Bool) → Finset (FreeGroup α)
  | 0, _ => {1}
  | d + 1, S => insert 1 (S.biUnion fun t ↦ (tree d {(t.1, !t.2)}ᶜ).image (FreeGroup.mk [t] * ·))

private lemma one_mem_tree (d : ℕ) (S : Finset (α × Bool)) : (1 : FreeGroup α) ∈ tree d S := by
  cases d <;> simp [tree]

private lemma head_of_mem_tree (d : ℕ) (S : Finset (α × Bool)) {g : FreeGroup α}
    (hg : g ∈ tree d S) : ∀ u ∈ g.toWord.head?, u ∈ S := by
  induction d generalizing S g with
  | zero => simp_all [tree]
  | succ d ih =>
    rcases mem_insert.1 hg with rfl | hg
    · simp
    obtain ⟨t, ht, hg⟩ := mem_biUnion.1 hg
    obtain ⟨h, hh, rfl⟩ := mem_image.1 hg
    rw [toWord_letter_mul t h fun u hu ↦ by simpa using ih _ hh u hu]
    simpa using ht

private lemma mem_tree (d : ℕ) (S : Finset (α × Bool)) {g : FreeGroup α}
    (hS : ∀ u ∈ g.toWord.head?, u ∈ S) (hd : g.toWord.length ≤ d) : g ∈ tree d S := by
  induction d generalizing S g with
  | zero =>
    have : g = 1 := toWord_eq_nil_iff.1 (List.length_eq_zero_iff.1 (Nat.le_zero.1 hd))
    exact this ▸ one_mem_tree 0 S
  | succ d ih =>
    cases hw : g.toWord with
    | nil => exact toWord_eq_nil_iff.1 hw ▸ one_mem_tree _ S
    | cons t w =>
      have hred : IsReduced (t :: w) := hw ▸ isReduced_toWord
      have hw' : (FreeGroup.mk w).toWord = w := by
        rw [toWord_mk, IsReduced.reduce_eq (List.isChain_cons.1 hred).2]
      have hg : g = FreeGroup.mk [t] * FreeGroup.mk w := by
        rw [mul_mk, ← mk_toWord (x := g), hw]
        rfl
      refine mem_insert_of_mem (mem_biUnion.2 ⟨t, hS t (by simp [hw]),
        mem_image.2 ⟨FreeGroup.mk w, ih _ (fun u hu ↦ ?_) ?_, hg.symm⟩⟩)
      · rw [hw'] at hu
        rw [mem_compl, mem_singleton]
        rintro rfl
        simpa using (List.isChain_cons.1 hred).1 _ hu rfl
      · rw [hw']
        simpa [hw] using hd

/-- The words of a branch start with its letter. -/
private lemma head_of_mem_branch {d : ℕ} {t : α × Bool} {a : FreeGroup α}
    (ha : a ∈ (tree d {(t.1, !t.2)}ᶜ).image (FreeGroup.mk [t] * ·)) : a.toWord.head? = some t := by
  obtain ⟨g, hg, rfl⟩ := mem_image.1 ha
  rw [toWord_letter_mul t g fun u hu ↦ by simpa using head_of_mem_tree _ _ hg u hu]
  rfl

private lemma ne_one_of_mem_branch {d : ℕ} {t : α × Bool} {a : FreeGroup α}
    (ha : a ∈ (tree d {(t.1, !t.2)}ᶜ).image (FreeGroup.mk [t] * ·)) : a ≠ 1 := fun h ↦ by
  simpa [h] using head_of_mem_branch ha

/-- The weight of a set of points. -/
local notation "w[" q ", " S "]" =>
  ∏ e ∈ Finset.sym2 S with ¬Sym2.IsDiag e, (1 + χ[q] e)

omit [Fintype α] [CharZero L] in
/-- A sum over the subsets of a translate of a set. -/
private lemma sum_powerset_translate (q : L) (g : FreeGroup α) (A : Finset (FreeGroup α))
    (F : Finset (FreeGroup α) → L) :
    ∑ T ∈ (A.image (g * ·)).powerset, monomial #T (w[q, T] * F T) =
      ∑ S ∈ A.powerset, monomial #S (w[q, S] * F (S.image (g * ·))) := by
  have hinj : Function.Injective (g * · : FreeGroup α → FreeGroup α) := mul_right_injective g
  rw [powerset_image, sum_image fun _ _ _ _ h ↦ image_injective hinj h]
  refine sum_congr rfl fun S _ ↦ ?_
  have h (e : Sym2 (FreeGroup α)) : (¬(e.map (g * ·)).IsDiag) ↔ ¬e.IsDiag := by
    rw [Sym2.isDiag_map hinj]
  rw [card_image_of_injective _ hinj, sym2_image, filter_image,
    prod_image fun _ _ _ _ h ↦ Sym2.map.injective hinj h, filter_congr fun e _ ↦ h e,
    prod_congr rfl fun e _ ↦ congrArg (1 + ·) (treeWeight_mul q g e)]

/-- The partition polynomial of a tree. -/
local notation "Z[" q ", " A "]" => ∑ S ∈ Finset.powerset A, monomial #S w[q, S]

/-- The part of the partition polynomial with an occupied root. -/
local notation "O[" q ", " A "]" =>
  ∑ S ∈ Finset.powerset A, monomial #S (w[q, S] * ite ((1 : FreeGroup α) ∈ S) 1 0)

omit [CharZero L] in
private lemma sum_branch (q : L) (d : ℕ) (t : α × Bool) :
    (∑ S ∈ ((tree d {(t.1, !t.2)}ᶜ).image (FreeGroup.mk [t] * ·)).powerset,
        monomial #S (w[q, S] * if FreeGroup.mk [t] ∈ S then q else 1)) =
      Z[q, tree d {(t.1, !t.2)}ᶜ] + PowerSeries.C (q - 1) * O[q, tree d {(t.1, !t.2)}ᶜ] := by
  rw [sum_powerset_translate, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun S _ ↦ ?_
  have h : FreeGroup.mk [t] ∈ S.image (FreeGroup.mk [t] * ·) ↔ (1 : FreeGroup α) ∈ S := by
    conv_lhs => rw [show (FreeGroup.mk [t] : FreeGroup α) = FreeGroup.mk [t] * 1 from
      (mul_one _).symm]
    exact (mul_right_injective _).mem_finset_image
  simp only [h]
  split_ifs
  · rw [mul_one, mul_comm, ← PowerSeries.smul_eq_C_mul, ← map_smul, ← map_add, smul_eq_mul]
    congr 1
    ring
  · simp

omit [CharZero L] in
/-- The partition polynomials of a root with non-interacting branches. -/
private lemma tree_split (q : L) (d : ℕ) (S : Finset (α × Bool))
    (B : α × Bool → Finset (FreeGroup α))
    (hB : B = fun t : α × Bool ↦ (tree d {(t.1, !t.2)}ᶜ).image (FreeGroup.mk [t] * ·))
    (hdis : (S : Set (α × Bool)).PairwiseDisjoint B)
    (h0 : ∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → ∀ a ∈ B t, ∀ b ∈ B t', χ[q] s(a, b) = 0)
    (h1 : (1 : FreeGroup α) ∉ S.biUnion B) (hq : ∀ t ∈ S, χ[q] s(1, FreeGroup.mk [t]) = q - 1)
    (hr0 : ∀ t ∈ S, ∀ a ∈ B t, a ≠ FreeGroup.mk [t] → χ[q] s(1, a) = 0) :
    Z[q, tree (d + 1) S] - O[q, tree (d + 1) S] =
        ∏ t ∈ S, Z[q, tree d {(t.1, !t.2)}ᶜ] ∧
      O[q, tree (d + 1) S] = PowerSeries.X * ∏ t ∈ S,
        (Z[q, tree d {(t.1, !t.2)}ᶜ] +
          PowerSeries.C (q - 1) * O[q, tree d {(t.1, !t.2)}ᶜ]) := by
  have hU : ∀ T ∈ (S.biUnion B).powerset, (1 : FreeGroup α) ∉ T := fun T hT h ↦
    h1 (mem_powerset.1 hT h)
  have htree : tree (d + 1) S = insert 1 (S.biUnion B) := by rw [hB]; rfl
  have hZU : Z[q, S.biUnion B] = ∏ t ∈ S, Z[q, tree d {(t.1, !t.2)}ᶜ] := by
    have h := GasRecursion.sum_powerset_biUnion χ[q] S B hdis h0 fun _ _ ↦ 1
    simp only [prod_const_one, mul_one] at h
    refine h.trans (prod_congr rfl fun t _ ↦ ?_)
    have h' := sum_powerset_translate q (FreeGroup.mk [t]) (tree d {(t.1, !t.2)}ᶜ) fun _ ↦ 1
    simp only [mul_one] at h'
    rw [hB]
    exact h'
  have hO : O[q, tree (d + 1) S] =
      ∑ T ∈ (S.biUnion B).powerset, monomial (#T + 1) w[q, insert 1 T] := by
    rw [htree, sum_powerset_insert h1, sum_eq_zero fun T hT ↦ by
      rw [ite_eq_right (hU T hT), mul_zero, map_zero], zero_add]
    refine sum_congr rfl fun T hT ↦ ?_
    rw [ite_eq_left (mem_insert_self _ _), mul_one, card_insert_of_notMem (hU T hT)]
  have hZ : Z[q, tree (d + 1) S] = Z[q, S.biUnion B] + O[q, tree (d + 1) S] := by
    rw [hO, htree, sum_powerset_insert h1]
    exact congrArg _ (sum_congr rfl fun T hT ↦ by rw [card_insert_of_notMem (hU T hT)])
  refine ⟨by rw [hZ, add_sub_cancel_right, hZU], ?_⟩
  rw [hO, GasRecursion.sum_powerset_biUnion_root χ[q] S B hdis h0 h1 (fun t ↦ FreeGroup.mk [t]) q
    hq hr0]
  refine congrArg _ (prod_congr rfl fun t _ ↦ ?_)
  rw [hB]
  exact sum_branch q d t

omit [CharZero L] in
/-- The recursion of the partition polynomials of the tree. -/
private lemma tree_recursion (q : L) (d : ℕ) (S : Finset (α × Bool)) :
    Z[q, tree (d + 1) S] - O[q, tree (d + 1) S] =
        ∏ t ∈ S, Z[q, tree d {(t.1, !t.2)}ᶜ] ∧
      O[q, tree (d + 1) S] = PowerSeries.X * ∏ t ∈ S,
        (Z[q, tree d {(t.1, !t.2)}ᶜ] +
          PowerSeries.C (q - 1) * O[q, tree d {(t.1, !t.2)}ᶜ]) := by
  set B : α × Bool → Finset (FreeGroup α) :=
    fun t : α × Bool ↦ (tree d {(t.1, !t.2)}ᶜ).image (FreeGroup.mk [t] * ·) with hB
  have hdis : (S : Set (α × Bool)).PairwiseDisjoint B := fun t _ t' _ h ↦
    disjoint_left.2 fun a ha ha' ↦
      h (Option.some.inj ((head_of_mem_branch ha).symm.trans (head_of_mem_branch ha')))
  have h0 : ∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → ∀ a ∈ B t, ∀ b ∈ B t', χ[q] s(a, b) = 0 := by
    intro t _ t' _ h a ha b hb
    have hab : a ≠ b := fun e ↦
      h (Option.some.inj ((head_of_mem_branch ha).symm.trans (e ▸ head_of_mem_branch hb)))
    simp only [Sym2.mk_isDiag_iff, hab, ite_false]
    refine ite_eq_right fun hbond ↦ ?_
    obtain ⟨l, rfl⟩ := (exists_bond_iff _ _).1 hbond
    have := head_toWord_mul_letter (ne_one_of_mem_branch ha) l (ne_one_of_mem_branch hb)
    exact h (Option.some.inj ((head_of_mem_branch ha).symm.trans
      (this.symm.trans (head_of_mem_branch hb))))
  have h1 : (1 : FreeGroup α) ∉ S.biUnion B := fun h ↦ by
    obtain ⟨t, -, ht⟩ := mem_biUnion.1 h
    exact ne_one_of_mem_branch ht rfl
  have hq : ∀ t ∈ S, χ[q] s(1, FreeGroup.mk [t]) = q - 1 := fun t _ ↦ by
    have ht : (1 : FreeGroup α) ≠ FreeGroup.mk [t] := fun h ↦ by
      have := congrArg (fun x : FreeGroup α ↦ x.toWord.length) h
      simp [IsReduced.reduce_eq] at this
    simp only [Sym2.mk_isDiag_iff, ht, ite_false]
    exact ite_eq_left ((exists_bond_iff _ _).2 ⟨t, (one_mul _).symm⟩)
  have hr0 : ∀ t ∈ S, ∀ a ∈ B t, a ≠ FreeGroup.mk [t] → χ[q] s(1, a) = 0 := by
    intro t _ a ha hac
    simp only [Sym2.mk_isDiag_iff, (ne_one_of_mem_branch ha).symm, ite_false]
    refine ite_eq_right fun hbond ↦ hac ?_
    obtain ⟨l, rfl⟩ := (exists_bond_iff _ _).1 hbond
    have := head_of_mem_branch ha
    simp only [one_mul, toWord_mk, IsReduced.reduce_eq (List.isChain_singleton _),
      List.head?_cons, Option.some.injEq] at this
    rw [one_mul, this]
  exact tree_split q d S B rfl hdis h0 h1 hq hr0

/-- The factor `(1 + q y) / (1 + y)` of the recursion on a tree. -/
local notation "g[" q ", " y "]" => (1 + PowerSeries.C q * y) * (1 + y)⁻¹

omit [CharZero L] in
/-- One step of the recursion: the ratio of occupied to vacant root. -/
private lemma occupied_eq_mul (q : L) (d : ℕ) (S : Finset (α × Bool)) {ρ : L⟦X⟧}
    (hρ : constantCoeff ρ = 0)
    (h : ∀ t ∈ S, O[q, tree d {(t.1, !t.2)}ᶜ] =
      ρ * (Z[q, tree d {(t.1, !t.2)}ᶜ] - O[q, tree d {(t.1, !t.2)}ᶜ])) :
    O[q, tree (d + 1) S] = PowerSeries.X * g[q, ρ] ^ #S *
      (Z[q, tree (d + 1) S] - O[q, tree (d + 1) S]) := by
  obtain ⟨h1, h2⟩ := tree_recursion q d S
  have hu : (1 + ρ) * (1 + ρ)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [hρ])
  have e : ∀ t ∈ S, Z[q, tree d {(t.1, !t.2)}ᶜ] +
      PowerSeries.C (q - 1) * O[q, tree d {(t.1, !t.2)}ᶜ] =
        g[q, ρ] * Z[q, tree d {(t.1, !t.2)}ᶜ] := fun t ht ↦ by
    have ht' := h t ht
    rw [map_sub, _root_.map_one]
    linear_combination (PowerSeries.C q - 1) * (1 + ρ)⁻¹ * ht' -
      ((PowerSeries.C q - 1) * O[q, tree d {(t.1, !t.2)}ᶜ] +
        Z[q, tree d {(t.1, !t.2)}ᶜ]) * hu
  rw [h1, h2, prod_congr rfl e, prod_mul_distrib, prod_const, mul_assoc]

omit [CharZero L] in
private lemma partition_tree_zero (q : L) (S : Finset (α × Bool)) :
    O[q, tree 0 S] = PowerSeries.X ∧ Z[q, tree 0 S] = 1 + PowerSeries.X := by
  have h : ({1} : Finset (FreeGroup α)).powerset = {∅, {1}} := rfl
  have h0 : (∅ : Finset (FreeGroup α)) ≠ {1} := (singleton_nonempty _).ne_empty.symm
  have hX : (monomial 1) (1 : L) = PowerSeries.X := by rw [← pow_one PowerSeries.X, X_pow_eq]
  simp [tree, h, sum_pair h0, sym2_singleton, filter_singleton, hX]

omit [CharZero L] in
/-- The ratio of occupied to vacant root of a branch is the iterate of the recursion. -/
private lemma occupied_branch (q : L) (d : ℕ) (t : α × Bool) :
    O[q, tree d {t}ᶜ] = (fun y ↦ PowerSeries.X * g[q, y] ^ (2 * Fintype.card α - 1))^[d + 1] 0 *
      (Z[q, tree d {t}ᶜ] - O[q, tree d {t}ᶜ]) := by
  induction d generalizing t with
  | zero =>
    obtain ⟨h1, h2⟩ := partition_tree_zero q ({t}ᶜ : Finset (α × Bool))
    rw [h1, h2]
    simp
  | succ d ih =>
    have hcard : #({t}ᶜ : Finset (α × Bool)) = 2 * Fintype.card α - 1 := by
      rw [card_compl, card_singleton, Fintype.card_prod, Fintype.card_bool, mul_comm]
    rw [Function.iterate_succ_apply' _ (d + 1), ← hcard]
    refine occupied_eq_mul q d _ ?_ fun u _ ↦ ?_
    · rw [Function.iterate_succ_apply', _root_.map_mul, constantCoeff_X, zero_mul]
    · rw [hcard]
      exact ih _

omit [CharZero L] in
/-- The recursion of the tree is a contraction for the `X`-adic topology. -/
private lemma pow_dvd_step_sub (q : L) (m : ℕ) {n : ℕ} {a b : L⟦X⟧} (ha : constantCoeff a = 0)
    (hb : constantCoeff b = 0) (h : PowerSeries.X ^ n ∣ a - b) :
    PowerSeries.X ^ (n + 1) ∣ PowerSeries.X * g[q, a] ^ m - PowerSeries.X * g[q, b] ^ m := by
  have hua : (1 + a) * (1 + a)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [ha])
  have hub : (1 + b) * (1 + b)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [hb])
  have e : g[q, a] - g[q, b] = (a - b) * ((PowerSeries.C q - 1) * (1 + a)⁻¹ * (1 + b)⁻¹) := by
    linear_combination
      (-(1 + PowerSeries.C q * a) * (1 + a)⁻¹) * hub + (1 + PowerSeries.C q * b) * (1 + b)⁻¹ * hua
  rw [← mul_sub, pow_succ']
  exact mul_dvd_mul_left _ ((h.trans (e ▸ dvd_mul_right _ _)).trans (sub_dvd_pow_sub_pow _ _ m))

omit [CharZero L] in
/-- The recursion of the tree has a fixed point, which its iterates approach. -/
private lemma exists_fixed_step (q : L) (m : ℕ) : ∃ S : L⟦X⟧, constantCoeff S = 0 ∧
    S = PowerSeries.X * g[q, S] ^ m ∧
    ∀ n, PowerSeries.X ^ n ∣ S - (fun y ↦ PowerSeries.X * g[q, y] ^ m)^[n] 0 := by
  set Φ : L⟦X⟧ → L⟦X⟧ := fun y ↦ PowerSeries.X * g[q, y] ^ m with hΦ
  have hΦ0 (y : L⟦X⟧) : constantCoeff (Φ y) = 0 := by
    rw [hΦ, _root_.map_mul, constantCoeff_X, zero_mul]
  have h0 (n : ℕ) : constantCoeff (Φ^[n] 0) = 0 := by
    cases n with
    | zero => simp
    | succ n => rw [Function.iterate_succ_apply']; exact hΦ0 _
  have hstep (n : ℕ) : PowerSeries.X ^ n ∣ Φ^[n + 1] 0 - Φ^[n] 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply' Φ (n + 1)]
      conv => arg 2; arg 2; rw [Function.iterate_succ_apply']
      exact pow_dvd_step_sub q m (h0 _) (h0 _) ih
  have hcauchy (n k : ℕ) : PowerSeries.X ^ n ∣ Φ^[n + k] 0 - Φ^[n] 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := (pow_dvd_pow _ (Nat.le_add_right n k)).trans (hstep (n + k))
      simpa [add_assoc] using dvd_add this ih
  set S : L⟦X⟧ := PowerSeries.mk fun n ↦ coeff n (Φ^[n + 1] 0) with hS
  have hlim (n : ℕ) : PowerSeries.X ^ n ∣ S - Φ^[n] 0 := by
    refine X_pow_dvd_iff.2 fun i hi ↦ ?_
    have := X_pow_dvd_iff.1 (hcauchy (i + 1) (n - (i + 1))) i (Nat.lt_succ_self i)
    rw [Nat.add_sub_cancel' hi, map_sub, sub_eq_zero] at this
    rw [map_sub, hS, coeff_mk, this, sub_self]
  have hS0 : constantCoeff S = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hS, coeff_mk, coeff_zero_eq_constantCoeff_apply, h0]
  refine ⟨S, hS0, sub_eq_zero.1 (PowerSeries.ext fun n ↦ ?_), hlim⟩
  have h1 := dvd_sub (hlim (n + 1))
    (show PowerSeries.X ^ (n + 1) ∣ Φ S - Φ^[n + 1] 0 by
      rw [Function.iterate_succ_apply']
      exact pow_dvd_step_sub q m hS0 (h0 _) (hlim n))
  rw [sub_sub_sub_cancel_right] at h1
  rw [map_zero]
  exact X_pow_dvd_iff.1 h1 n (Nat.lt_succ_self n)

/-- The sum of the cluster sums of the connected graphs on `n` vertices of the tree. -/
local notation "Cl[" q ", " n "]" =>
  ∑ G ∈ @Finset.filter _ (fun G : SimpleGraph (Fin n) ↦ G.Connected) (Classical.decPred _)
    Finset.univ, clusterWeight (Γ := FreeGroup α) χ[q] (Fin n) G

omit [CharZero L] in
/-- A connected graph placed with a nonzero weight and a point at the root stays in the ball of
radius the number of its vertices. -/
private lemma mem_tree_of_prod_ne_zero (q : L) {n d : ℕ} (hn : n ≤ d) {G : SimpleGraph (Fin n)}
    (hG : G.Connected) {x : Fin n → FreeGroup α} {i : Fin n} (hi : x i = 1)
    (hx : ∏ᶠ e ∈ G.edgeSet, χ[q] (e.map x) ≠ 0) (j : Fin n) : x j ∈ tree d univ := by
  classical
  have hstep (u v : Fin n) (h : G.Adj u v) : (x v).toWord.length ≤ (x u).toWord.length + 1 := by
    have hfin := Set.toFinite G.edgeSet
    have h0 : χ[q] s(x u, x v) ≠ 0 := by
      rw [finprod_mem_eq_finite_toFinset_prod _ hfin] at hx
      exact prod_ne_zero_iff.1 hx s(u, v) (hfin.mem_toFinset.2 h)
    by_cases huv : x u = x v
    · rw [huv]
      exact Nat.le_succ _
    simp only [Sym2.mk_isDiag_iff, huv, ite_false, ne_eq, ite_eq_right_iff,
      Classical.not_imp] at h0
    obtain ⟨l, hl⟩ := (exists_bond_iff _ _).1 h0.1
    rw [hl]
    refine (FreeGroup.norm_mul_le _ _).trans (Nat.add_le_add_left ?_ _)
    exact norm_mk_le
  have hwalk : ∀ {u v : Fin n} (p : G.Walk u v),
      (x v).toWord.length ≤ (x u).toWord.length + p.length := fun p ↦ by
    induction p with
    | nil => simp
    | cons h p ih =>
      rw [Walk.length_cons]
      exact ih.trans (by have := hstep _ _ h; omega)
  obtain ⟨p, hp⟩ := (hG.preconnected i j).exists_isPath
  refine mem_tree d univ (fun _ _ ↦ mem_univ _) ((hwalk p).trans ?_)
  have := hp.length_lt
  rw [Fintype.card_fin] at this
  simp [hi]
  omega

omit [CharZero L] in
/-- The marked placement sum of a connected graph in a large enough ball is the number of its
vertices times its cluster sum. -/
private lemma sum_marked_eq_clusterWeight (q : L) {n d : ℕ} (hn : n ≤ d)
    {G : SimpleGraph (Fin n)} (hG : G.Connected) :
    ∑ x : Fin n → tree (α := α) d univ,
        (∏ᶠ e ∈ G.edgeSet, χ[q] ((e.map x).map Subtype.val)) *
          ∑ i, ite ((x i).val = 1) (1 : L) 0 =
      n * clusterWeight (Γ := FreeGroup α) χ[q] (Fin n) G := by
  classical
  set A := tree (α := α) d univ with hA
  set w : (Fin n → FreeGroup α) → L := fun x ↦ ∏ᶠ e ∈ G.edgeSet, χ[q] (e.map x) with hw
  have h (i : Fin n) : ∑ x : Fin n → A, w (Subtype.val ∘ x) * ite ((x i).val = 1) (1 : L) 0 =
      clusterWeight (Γ := FreeGroup α) χ[q] (Fin n) G := by
    rw [clusterWeight_eq (treeWeight_mul q) hG i]
    set t : Finset (Fin n → FreeGroup α) :=
      (Fintype.piFinset fun _ ↦ A).filter fun x ↦ x i = 1 with ht
    rw [finsum_mem_eq_sum_of_subset (t := t)]
    · rw [ht, sum_filter]
      symm
      refine sum_bij (fun x hx j ↦ (⟨x j, Fintype.mem_piFinset.1 hx j⟩ : A))
        (fun _ _ ↦ mem_univ _) (fun a _ b _ e ↦ funext fun j ↦
          congrArg Subtype.val (congrFun e j)) (fun y _ ↦
          ⟨fun j ↦ (y j).val, Fintype.mem_piFinset.2 fun j ↦ (y j).property, rfl⟩) fun x _ ↦ ?_
      split_ifs
      · simp only [mul_one]
        congr!
      · rw [mul_zero]
    · rintro x ⟨hx1, hx0⟩
      rw [ht, coe_filter]
      exact ⟨Fintype.mem_piFinset.2 (mem_tree_of_prod_ne_zero q hn hG hx1 hx0), hx1⟩
    · intro x hx
      exact (mem_filter.1 hx).2
  simp only [Sym2.map_map, mul_sum]
  rw [sum_comm]
  have h' := sum_congr (s₁ := (univ : Finset (Fin n))) rfl fun i _ ↦ h i
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h'
  convert h' using 1
  congr! 6
  beta_reduce
  split_ifs <;> rfl

omit [DecidableEq α] [CharZero L] [Fintype α] in
/-- A sum over the sets of points of a finite subset. -/
private lemma sum_finset_coe {M : Type*} [AddCommMonoid M] (A : Finset (FreeGroup α))
    (F : Finset (FreeGroup α) → M) :
    ∑ S : Finset A, F (S.map (Function.Embedding.subtype _)) = ∑ T ∈ A.powerset, F T := by
  classical
  refine sum_bij (fun S _ ↦ S.map (Function.Embedding.subtype _)) (fun S _ ↦ ?_)
    (fun a _ b _ h ↦ map_injective _ h) (fun T hT ↦ ?_) fun _ _ ↦ rfl
  · exact mem_powerset.2 (map_subtype_subset S)
  · exact ⟨T.subtype (· ∈ A), mem_univ _, subtype_map_of_mem fun x hx ↦ mem_powerset.1 hT hx⟩

/-- **Locality.** The root density of a ball agrees with the density series of the tree up to the
radius of the ball. -/
private lemma exists_ball_density (q : L) (d : ℕ) : ∃ C : L⟦X⟧,
    O[q, tree d univ] = C * Z[q, tree (α := α) d univ] ∧
      PowerSeries.X ^ (d + 1) ∣ C - egf fun n ↦ (n : L) * Cl[q, n] := by
  classical
  set A := tree (α := α) d univ with hA
  set f : Sym2 A → L := fun e ↦ χ[q] (e.map Subtype.val) with hf
  set m : A → L := fun v ↦ ite (v.val = 1) 1 0 with hm
  have hf1 : ∀ a : A, f s(a, a) = -1 := fun a ↦ by simp [hf]
  have hweight (S : Finset A) : ∏ e ∈ S.sym2 with ¬e.IsDiag, (1 + f e) =
      w[q, S.map (Function.Embedding.subtype _)] := by
    have h (e : Sym2 A) : ¬e.IsDiag ↔ ¬(e.map (Function.Embedding.subtype (· ∈ A))).IsDiag := by
      rw [Sym2.isDiag_map (Function.Embedding.subtype _).injective]
    rw [sym2_map, filter_map, prod_map, filter_congr fun e _ ↦ h e]
    rfl
  have hmark (S : Finset A) : ∑ v ∈ S, m v =
      ite ((1 : FreeGroup α) ∈ S.map (Function.Embedding.subtype _)) 1 0 := by
    have h1 : (1 : FreeGroup α) ∈ A := one_mem_tree d univ
    have e (v : A) : v.val = 1 ↔ v = ⟨1, h1⟩ := by rw [Subtype.ext_iff]
    simp only [hm, e, sum_ite_eq']
    refine if_congr ?_ rfl rfl
    simp [mem_map, h1]
  have h := sum_marked_gas_eq f hf1 m
  simp only [hweight, hmark, card_map (Function.Embedding.subtype (· ∈ A)) |>.symm] at h
  rw [sum_finset_coe A fun T ↦ monomial #T (w[q, T] * ite ((1 : FreeGroup α) ∈ T) 1 0),
    sum_finset_coe A fun T ↦ monomial #T w[q, T]] at h
  refine ⟨_, h, X_pow_dvd_iff.2 fun n hn ↦ ?_⟩
  rw [map_sub, sub_eq_zero, coeff_egf, coeff_egf]
  refine congrArg _ ?_
  rw [mul_sum]
  exact sum_congr rfl fun G hG ↦
    sum_marked_eq_clusterWeight q (Nat.lt_succ_iff.1 hn) (mem_filter.1 hG).2

/-- The equation for the density series of the tree. -/
private lemma density_mul_eq (q : L) {S : L⟦X⟧}
    (hfix : ∀ n, PowerSeries.X ^ n ∣ S -
      (fun y ↦ PowerSeries.X * g[q, y] ^ (2 * Fintype.card α - 1))^[n] 0)
    (hS0 : constantCoeff S = 0) :
    (egf fun n ↦ (n : L) * Cl[q, n]) *
        (1 + PowerSeries.X * g[q, S] ^ (2 * Fintype.card α)) =
      PowerSeries.X * g[q, S] ^ (2 * Fintype.card α) := by
  set R : L⟦X⟧ := egf fun n ↦ (n : L) * Cl[q, n] with hR
  set T : L⟦X⟧ := PowerSeries.X * g[q, S] ^ (2 * Fintype.card α) with hT
  refine sub_eq_zero.1 (PowerSeries.ext fun k ↦ ?_)
  rw [map_zero]
  refine X_pow_dvd_iff.1 (?_ : PowerSeries.X ^ (k + 2) ∣ R * (1 + T) - T) k (by omega)
  set s := (fun y ↦ PowerSeries.X * g[q, y] ^ (2 * Fintype.card α - 1))^[k + 1] 0 with hs
  set Td : L⟦X⟧ := PowerSeries.X * g[q, s] ^ (2 * Fintype.card α) with hTd
  have hs0 : constantCoeff s = 0 := by
    rw [hs, Function.iterate_succ_apply', _root_.map_mul, constantCoeff_X, zero_mul]
  obtain ⟨C, hC, hCR⟩ := exists_ball_density (α := α) q (k + 1)
  have hocc := occupied_eq_mul q k (univ : Finset (α × Bool)) hs0 fun t _ ↦
    occupied_branch q k _
  rw [card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm (Fintype.card α), ← hTd] at hocc
  have hvac : Z[q, tree (α := α) (k + 1) univ] - O[q, tree (α := α) (k + 1) univ] ≠ 0 := by
    rw [(tree_recursion q k univ).1]
    refine prod_ne_zero_iff.2 fun t _ h ↦ ?_
    have := congrArg (coeff 0) h
    rw [map_sum, sum_eq_single ∅ (fun S _ hS ↦ by
      rw [coeff_monomial, ite_eq_right fun h ↦ hS (card_eq_zero.1 h.symm)]) (by simp)] at this
    simp at this
  have hCT : C * (1 + Td) = Td := by
    refine mul_right_cancel₀ hvac ?_
    linear_combination (1 - C) * hocc - hC
  have hdvd : PowerSeries.X ^ (k + 2) ∣ T - Td :=
    pow_dvd_step_sub q _ hS0 hs0 (hfix (k + 1))
  have e : R * (1 + T) - T = (R - C) * (1 + T) + C * (T - Td) - (T - Td) := by
    linear_combination hCT
  rw [e]
  refine dvd_sub (dvd_add (Dvd.dvd.mul_right ?_ _) (hdvd.mul_left _)) hdvd
  rw [← dvd_neg, neg_sub]
  exact hCR

omit [Fintype α] in
/-- **The density series of the Ising lattice gas on a regular tree is algebraic.** -/
theorem isAlgebraic_treeDensity [Finite α] (q : L) : IsAlgebraic L[X]
    (egf fun n ↦ (n : L) * ∑ G ∈ @Finset.filter _
      (fun G : SimpleGraph (Fin n) ↦ G.Connected) (Classical.decPred _) Finset.univ,
      clusterWeight (Γ := FreeGroup α) χ[q] (Fin n) G) := by
  have := Fintype.ofFinite α
  set m := 2 * Fintype.card α - 1 with hm
  obtain ⟨S, hS0, hS, hfix⟩ := exists_fixed_step q m
  have hR := density_mul_eq (α := α) q (by rwa [← hm]) hS0
  set R : L⟦X⟧ := egf fun n ↦ (n : L) * Cl[q, n] with hRdef
  set T : L⟦X⟧ := PowerSeries.X * g[q, S] ^ (2 * Fintype.card α) with hT
  have hu : (1 + S) * (1 + S)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [hS0])
  have halgS : IsAlgebraic L[X] S := by
    set P : Polynomial L[X] := Polynomial.X * (1 + Polynomial.X) ^ m -
      Polynomial.C Polynomial.X *
        (1 + Polynomial.C (Polynomial.C q) * Polynomial.X) ^ m with hP
    refine ⟨P, fun h ↦ ?_, ?_⟩
    · have h0 := congrArg (Polynomial.map (Polynomial.evalRingHom (0 : L))) h
      have h1 : (1 + Polynomial.X : Polynomial L).Monic := by
        rw [add_comm, ← Polynomial.C_1]
        exact Polynomial.monic_X_add_C 1
      have hmon : (Polynomial.X * (1 + Polynomial.X) ^ m : Polynomial L).Monic :=
        Polynomial.monic_X.mul (h1.pow _)
      exact hmon.ne_zero (by simpa [hP] using h0)
    · have hX : algebraMap L[X] L⟦X⟧ Polynomial.X = PowerSeries.X := by simp [algebraMap_apply']
      have hq : algebraMap L[X] L⟦X⟧ (Polynomial.C q) = PowerSeries.C q := by
        simp [algebraMap_apply']
      simp only [hP, map_sub, _root_.map_mul, map_pow, map_add, _root_.map_one, Polynomial.aeval_X,
        Polynomial.aeval_C, hX, hq]
      have h1 : S * (1 + S) ^ m = PowerSeries.X * (1 + PowerSeries.C q * S) ^ m := by
        conv_lhs => arg 1; rw [hS]
        rw [mul_assoc, ← mul_pow, mul_assoc, mul_comm (1 + S)⁻¹, hu, mul_one]
      exact sub_eq_zero.2 h1
  have halg1 : IsAlgebraic L[X] (1 : L⟦X⟧) := isAlgebraic_one
  have halgX : IsAlgebraic L[X] (PowerSeries.X : L⟦X⟧) := by
    simpa [algebraMap_apply'] using isAlgebraic_algebraMap (R := L[X]) (A := L⟦X⟧) Polynomial.X
  have halgq : IsAlgebraic L[X] (PowerSeries.C q) := by
    simpa [algebraMap_apply'] using
      isAlgebraic_algebraMap (R := L[X]) (A := L⟦X⟧) (Polynomial.C q)
  have hne : (1 + S : L⟦X⟧) ≠ 0 := left_ne_zero_of_mul_eq_one hu
  have halgI : IsAlgebraic L[X] ((1 + S : L⟦X⟧)⁻¹) :=
    .of_mul (mem_nonZeroDivisors_of_ne_zero hne) (halg1.add halgS) (by rw [hu]; exact halg1)
  have halgT : IsAlgebraic L[X] T :=
    halgX.mul (((halg1.add (halgq.mul halgS)).mul halgI).pow _)
  have hT0 : (1 + T : L⟦X⟧) ≠ 0 := fun h ↦ by
    simpa [hT] using congrArg constantCoeff h
  refine .of_mul (mem_nonZeroDivisors_of_ne_zero hT0) (halg1.add halgT) ?_
  rw [mul_comm, hR]
  exact halgT

/-- The virial series of a pair weight on a group: the generating function of the cluster sums of
the two-connected graphs. -/
local notation "Vir[" Gp ", " w "]" =>
  egf fun k ↦ ite (k = 0) 0
    (∑ H ∈ @Finset.filter _
      (fun H : SimpleGraph (Fin (k + 1)) ↦ H.Connected ∧ ¬∃ v, H.IsCutVertex v)
      (Classical.decPred _) Finset.univ, clusterWeight (Γ := Gp) w (Fin (k + 1)) H)

omit [Fintype α] in
/-- **The virial series of a regular tree has an algebraic derivative.** -/
theorem isAlgebraic_derivative_treeVirialSeries [Finite α] (q : L) :
    IsAlgebraic L[X] (d⁄dX (Vir[FreeGroup α, χ[q]])) := by
  classical
  refine isAlgebraic_derivative_of_eq_X_mul_exp ?_ ?_ (isAlgebraic_treeDensity (α := α) q)
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_egf, ite_eq_left rfl, mul_zero]
  · convert egf_connected_sum_eq_X_mul_exp (isBlockMultiplicative_clusterWeight (f := χ[q])
      (treeWeight_mul q) (treeWeight_finite q))

omit [Fintype α] in
/-- **The difference of the virial series of a lattice and of a regular tree is differentially
transcendental.** For `d ≥ 2`, `q` transcendental and a tree of degree `2 k`, the difference of
the two virial series satisfies no algebraic differential equation. -/
theorem algebraicIndependent_iterate_derivative_virialSeries_sub_tree [Finite α] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (hd : 2 ≤ Fintype.card ι) {q : L} (hq : Transcendental ℚ q)
    (r : ℕ) :
    AlgebraicIndependent L[X] fun j : Fin r ↦ (⇑(PowerSeries.derivative (R := L)))^[j]
      (Vir[Multiplicative (ι → ℤ), fun e : Sym2 (Multiplicative (ι → ℤ)) ↦
          ite (Sym2.IsDiag (Sym2.map Multiplicative.toAdd e)) (-1)
            (@ite _ (∃ (i : ι) (x : ι → ℤ),
                Sym2.map Multiplicative.toAdd e = s(x, x + Pi.single i 1))
              (Classical.propDecidable _) (q - 1) 0)] -
        Vir[FreeGroup α, χ[q]]) :=
  algebraicIndependent_iterate_derivative_sub (isAlgebraic_derivative_treeVirialSeries q)
    (algebraicIndependent_iterate_derivative_virialSeries hd hq) r

end Ising
