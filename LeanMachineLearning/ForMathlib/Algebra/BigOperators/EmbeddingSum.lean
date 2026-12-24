/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Logic.Equiv.Embedding

/-!
# Embedding sums (rectangular permanents)

For finite types `α`, `β` and weights `a : α → β → R` in a commutative semiring, the *embedding
sum* `∑ σ : α ↪ β, ∏ x, a x (σ x)` sums the weight of every injection of the rows `α` into the
columns `β`. For `α = β` it is the permanent (`Fintype.sum_embedding_eq_permanent`); for
`card α < card β` it is the partition function of the random assignment problem of Talagrand's
Chapter 7, where `a x y = exp (-β N c(x, y))` for the costs `c`.

The cavity method removes one row or one column at a time. We therefore define the sum over the
*remaining* rows `S : Finset ι` and columns `T : Finset κ` of ambient types, `Finset.embeddingSum`,
with the scoped notation `Z[a](S, T)` (`open scoped EmbeddingSum`). Talagrand's `Z_{N,M}(A; B)` is
`Z[a](Aᶜ, Bᶜ)`; removing a row `i` is `S.erase i` and removing a column `j` is `T.erase j`.

## Main definition

* `Finset.embeddingSum`: the embedding sum over the rows in `S` and the columns in `T`.

## Main statements

* `Fintype.sum_embedding_eq_sum_mul`, `Finset.embeddingSum_eq_sum_mul_erase`: expansion along a
  row, `Z(S, T) = ∑_{l ∈ T} a i l Z(S - i, T - l)` (Talagrand (7.21)).
* `Fintype.sum_embedding_eq_add_sum_mul`, `Finset.embeddingSum_eq_erase_add_sum_mul`: expansion
  along a column, `Z(S, T) = Z(S, T - j) + ∑_{k ∈ S} a k j Z(S - k, T - j)` (Talagrand (7.22)).
* `Fintype.sum_sum_embedding_subtype_ne`, `Finset.sum_embeddingSum_erase`: the column-removal sum
  `∑_{j ∈ T} Z(S, T - j) = (card T - card S) Z(S, T)` (Talagrand (7.25)).
* `Fintype.sum_embedding_apply_eq`, `Finset.embeddingSum_filter_apply_eq`: the injections with
  `σ i = l` contribute `a i l Z(S - i, T - l)`.
* `Finset.embeddingSum_filter_apply_eq_apply_eq`: the injections with `σ i₁ = l₁` and
  `σ i₂ = l₂` contribute `a i₁ l₁ a i₂ l₂ Z(S - i₁ - i₂, T - l₁ - l₂)` (Talagrand (7.100)).
* `Finset.embeddingSum_comp`: relabelling rows and columns.
* `Finset.embeddingSum_pos`, `Finset.embeddingSum_mono`, `Finset.embeddingSum_eq_zero_of_card_lt`,
  `Finset.embeddingSum_one`: positivity, monotonicity in the columns, vanishing when there are
  more rows than columns, and the count `card T` descending factorial `card S`.
* `Finset.embeddingSum_mem_Icc`: entrywise bounds `c ≤ a ≤ d` bound `Z(S, T)` by `c ^ #S` and
  `d ^ #S` times the number of injections.

## Implementation notes

The identities hold over any commutative semiring, with natural-number subtraction in (7.25):
when `card S > card T` both sides vanish, so no cardinality hypothesis is needed. Every identity
is first proved for finite types, then transported to `Finset`s by `Fintype.sum_embedding_congr`
and `Finset.subtypeEraseEquiv`.

`Finset.embeddingSum` is a definition and not only a notation, because Lean would otherwise search
for the finiteness of the set of injections, and compare it, at every occurrence.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 7.3.
-/

@[expose] public section

open Finset

namespace Function.Embedding

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Embeddings sending `i` to `l` are the embeddings of the complement of `i` into the
complement of `l`. -/
def subtypeApplyEqEquiv (i : α) (l : β) :
    {σ : α ↪ β // σ i = l} ≃ ({x // x ≠ i} ↪ {y // y ≠ l}) where
  toFun σ := σ.val.subtypeMap fun x hx h => hx (σ.val.injective (h.trans σ.property.symm))
  invFun τ := ⟨⟨fun x => if h : x = i then l else (τ ⟨x, h⟩ : β), by
      intro x y hxy
      by_cases hx : x = i <;> by_cases hy : y = i <;> simp only [hx, hy, dite_true,
        dite_false] at hxy
      · exact hx.trans hy.symm
      · exact absurd hxy.symm (τ ⟨y, hy⟩).property
      · exact absurd hxy (τ ⟨x, hx⟩).property
      · exact congrArg Subtype.val (τ.injective (Subtype.ext hxy))⟩, by simp⟩
  left_inv σ := by
    ext x
    by_cases hx : x = i
    · subst hx; simp [σ.property]
    · change (if h : x = i then l else _) = _
      simp only [hx, dite_false]; rfl
  right_inv τ := by
    ext x
    simp [Function.Embedding.subtypeMap, x.property]

end Function.Embedding

namespace Fintype

variable {α β α' β' R : Type*} [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
  [CommSemiring R]

/-- **Relabelling.** Embedding sums are invariant under relabelling the rows and the columns by
equivalences. -/
theorem sum_embedding_congr (e : α ≃ α') (f : β ≃ β') {a : α → β → R} {b : α' → β' → R}
    (h : ∀ x y, a x y = b (e x) (f y)) :
    ∑ σ : α ↪ β, ∏ x, a x (σ x) = ∑ σ : α' ↪ β', ∏ x, b x (σ x) := by
  refine Fintype.sum_equiv (e.embeddingCongr f) _ _ fun σ => ?_
  exact Fintype.prod_equiv e _ _ fun x => by simp [Equiv.embeddingCongr_apply, h]

/-- With more rows than columns there is no injection, and the embedding sum vanishes. -/
theorem sum_embedding_eq_zero_of_card_lt (h : card β < card α) (a : α → β → R) :
    ∑ σ : α ↪ β, ∏ x, a x (σ x) = 0 := by
  have := Function.Embedding.isEmpty_of_card_lt h
  exact Finset.sum_of_isEmpty _

/-- With unit weights the embedding sum counts the injections. -/
theorem sum_embedding_one : ∑ _σ : α ↪ β, ∏ _x : α, (1 : R) =
    (card β).descFactorial (card α) := by
  simp [Fintype.card_embedding_eq]

section Order

variable {R : Type*} [CommSemiring R] [PartialOrder R]

/-- An embedding sum of nonnegative weights is nonnegative. -/
theorem sum_embedding_nonneg [IsOrderedRing R] {a : α → β → R} (ha : ∀ x y, 0 ≤ a x y) :
    0 ≤ ∑ σ : α ↪ β, ∏ x, a x (σ x) :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => ha _ _

/-- Enlarging the set of columns along an embedding `e` can only increase an embedding sum
with nonnegative weights. -/
theorem sum_embedding_comp_le [IsOrderedRing R] {a : α → β' → R} (ha : ∀ x y, 0 ≤ a x y)
    (e : β ↪ β') :
    ∑ σ : α ↪ β, ∏ x, a x (e (σ x)) ≤ ∑ σ : α ↪ β', ∏ x, a x (σ x) := by
  let E : (α ↪ β) ↪ (α ↪ β') := ⟨fun σ => σ.trans e, fun σ τ h =>
    Function.Embedding.ext fun x => e.injective (DFunLike.congr_fun h x)⟩
  calc ∑ σ : α ↪ β, ∏ x, a x (e (σ x)) = ∑ σ ∈ univ.map E, ∏ x, a x (σ x) :=
        (Finset.sum_map univ E fun σ => ∏ x, a x (σ x)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun _ _ _ => Finset.prod_nonneg fun _ _ => ha _ _

/-- An embedding sum of positive weights is positive when there are at least as many columns as
rows. -/
theorem sum_embedding_pos [IsStrictOrderedRing R] {a : α → β → R} (ha : ∀ x y, 0 < a x y)
    (h : card α ≤ card β) : 0 < ∑ σ : α ↪ β, ∏ x, a x (σ x) := by
  have := Function.Embedding.nonempty_of_card_le h
  exact Finset.sum_pos (fun _ _ => Finset.prod_pos fun _ _ => ha _ _) univ_nonempty

end Order

variable [DecidableEq β]

/-- The injections that miss the column `l` are the injections into the other columns. -/
theorem sum_embedding_filter_forall_ne (a : α → β → R) (l : β) :
    ∑ σ : α ↪ β with ∀ x, σ x ≠ l, ∏ x, a x (σ x) =
      ∑ σ : α ↪ {y // y ≠ l}, ∏ x, a x (σ x).val := by
  rw [Finset.sum_subtype _ (p := fun σ : α ↪ β => ∀ x, σ x ≠ l) (fun σ => by simp)]
  exact Fintype.sum_equiv (Equiv.codRestrict α {l}ᶜ) _ _ fun σ => rfl

/-- **Removing one column at a time** (Talagrand (7.25)): summing the embedding sums without
the column `l` over all `l` counts every injection `card β - card α` times, once for each column
it misses. -/
theorem sum_sum_embedding_subtype_ne (a : α → β → R) :
    ∑ l, ∑ σ : α ↪ {y // y ≠ l}, ∏ x, a x (σ x).val =
      (card β - card α) • ∑ σ : α ↪ β, ∏ x, a x (σ x) := by
  simp_rw [← sum_embedding_filter_forall_ne, Finset.sum_filter]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const]
  congr 1
  have : ({l | ∀ x, σ x ≠ l} : Finset β) = (univ.map σ)ᶜ := by ext; simp
  rw [this, card_compl, card_map, card_univ]

variable [DecidableEq α]

/-- **The fibre of a row.** The injections sending the row `i` to the column `l` contribute
`a i l` times the embedding sum of the other rows into the other columns. -/
theorem sum_embedding_apply_eq (a : α → β → R) (i : α) (l : β) :
    ∑ σ : α ↪ β with σ i = l, ∏ x, a x (σ x) =
      a i l * ∑ σ : {x // x ≠ i} ↪ {y // y ≠ l}, ∏ x, a x.val (σ x).val := by
  rw [Finset.sum_subtype _ (p := fun σ : α ↪ β => σ i = l) (fun σ => by simp), Finset.mul_sum]
  refine Fintype.sum_equiv (Function.Embedding.subtypeApplyEqEquiv i l) _ _ fun σ => ?_
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, σ.property]
  rfl

/-- **Expansion along a row** (Talagrand (7.21)): split the injections according to the
column of the row `i`. -/
theorem sum_embedding_eq_sum_mul (a : α → β → R) (i : α) :
    ∑ σ : α ↪ β, ∏ x, a x (σ x) =
      ∑ l, a i l * ∑ σ : {x // x ≠ i} ↪ {y // y ≠ l}, ∏ x, a x.val (σ x).val := by
  rw [← Finset.sum_fiberwise Finset.univ (fun σ : α ↪ β => σ i)]
  exact Finset.sum_congr rfl fun l _ => sum_embedding_apply_eq a i l

/-- **Expansion along a column** (Talagrand (7.22)): either no row is sent to the column `l`, or
exactly one row `k` is. -/
theorem sum_embedding_eq_add_sum_mul (a : α → β → R) (l : β) :
    ∑ σ : α ↪ β, ∏ x, a x (σ x) = ∑ σ : α ↪ {y // y ≠ l}, ∏ x, a x (σ x).val +
      ∑ k, a k l * ∑ σ : {x // x ≠ k} ↪ {y // y ≠ l}, ∏ x, a x.val (σ x).val := by
  rw [← Finset.sum_filter_not_add_sum_filter univ (fun σ : α ↪ β => ∃ x, σ x = l)]
  simp_rw [not_exists]
  rw [sum_embedding_filter_forall_ne]
  congr 1
  simp_rw [← sum_embedding_apply_eq]
  rw [← Finset.sum_biUnion]
  · congr 1; ext σ; simp
  · intro k _ k' _ hk
    simp only [Function.onFun, Finset.disjoint_left, mem_filter, mem_univ, true_and]
    exact fun σ h h' => hk (σ.injective (h.trans h'.symm))

/-- For a square matrix the embedding sum is the permanent. -/
theorem sum_embedding_eq_permanent (M : Matrix α α R) :
    ∑ σ : α ↪ α, ∏ x, M x (σ x) = M.permanent := by
  rw [← Matrix.permanent_transpose, Matrix.permanent]
  exact Fintype.sum_equiv (Equiv.embeddingEquivOfFinite α) _ _ fun σ => rfl

end Fintype

namespace Finset

variable {ι : Type*} [DecidableEq ι]

/-- The elements of `S.erase i` are the elements of `S` other than `i`. -/
def subtypeEraseEquiv {S : Finset ι} {i : ι} (hi : i ∈ S) :
    {x // x ∈ S.erase i} ≃ {x : {x // x ∈ S} // x ≠ ⟨i, hi⟩} where
  toFun x := ⟨⟨x.val, mem_of_mem_erase x.property⟩, fun h => ne_of_mem_erase x.property
      (congrArg Subtype.val h)⟩
  invFun x := ⟨x.val.val, mem_erase.2 ⟨fun h => x.property (Subtype.ext h), x.val.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Finset

/-- The **embedding sum** (rectangular permanent) of `a` over the remaining rows `S` and
columns `T`: the sum over injections `σ : S ↪ T` of `∏_{x ∈ S} a x (σ x)`. -/
def Finset.embeddingSum {ι κ R : Type*} [CommSemiring R] (a : ι → κ → R) (S : Finset ι)
    (T : Finset κ) [Fintype ({x // x ∈ S} ↪ {y // y ∈ T})] : R :=
  ∑ σ : ({x // x ∈ S} ↪ {y // y ∈ T}), ∏ x : {x // x ∈ S}, a x.val (σ x).val

/-- The defining formula of `Finset.embeddingSum`. -/
theorem Finset.embeddingSum_def {ι κ R : Type*} [CommSemiring R] (a : ι → κ → R) (S : Finset ι)
    (T : Finset κ) [Fintype ({x // x ∈ S} ↪ {y // y ∈ T})] :
    embeddingSum a S T =
      ∑ σ : ({x // x ∈ S} ↪ {y // y ∈ T}), ∏ x : {x // x ∈ S}, a x.val (σ x).val := rfl

namespace EmbeddingSum

@[inherit_doc] scoped notation "Z[" a "](" S ", " T ")" => Finset.embeddingSum a S T

end EmbeddingSum

open scoped EmbeddingSum

namespace Finset

variable {ι κ R : Type*} [DecidableEq ι] [DecidableEq κ] [CommSemiring R] (a : ι → κ → R)
  {S : Finset ι} {T : Finset κ} {i : ι} {j l : κ}

/-- The embedding sum of `S` without `i` into `T` without `l`, written over subtypes of
subtypes, is the embedding sum over `S.erase i` and `T.erase l`. -/
theorem embeddingSum_erase_eq (hi : i ∈ S) (hl : l ∈ T) :
    ∑ σ : {x : {x // x ∈ S} // x ≠ ⟨i, hi⟩} ↪ {y : {y // y ∈ T} // y ≠ ⟨l, hl⟩},
      ∏ x, a x.val.val (σ x).val.val = Z[a](S.erase i, T.erase l) :=
  Fintype.sum_embedding_congr (a := fun x y => a x.val.val y.val.val)
      (b := fun x y => a x.val y.val)
    (subtypeEraseEquiv hi).symm (subtypeEraseEquiv hl).symm fun _ _ => rfl

/-- **Expansion along a row** (Talagrand (7.21)): for a remaining row `i`,
`Z(S, T) = ∑_{l ∈ T} a i l Z(S - i, T - l)`. -/
theorem embeddingSum_eq_sum_mul_erase (hi : i ∈ S) :
    Z[a](S, T) = ∑ l ∈ T, a i l * Z[a](S.erase i, T.erase l) := by
  rw [embeddingSum_def, Fintype.sum_embedding_eq_sum_mul
    (fun (x : {x // x ∈ S}) (y : {y // y ∈ T}) => a x.val y.val) ⟨i, hi⟩, ← Finset.sum_coe_sort T]
  exact Finset.sum_congr rfl fun l _ => by rw [embeddingSum_erase_eq a hi l.property]

omit [DecidableEq ι] in
/-- Embeddings missing the column `j` are the embeddings into `T.erase j`. -/
theorem embeddingSum_subtype_ne_eq (hj : j ∈ T) :
    ∑ σ : {x // x ∈ S} ↪ {y : {y // y ∈ T} // y ≠ ⟨j, hj⟩}, ∏ x, a x.val (σ x).val.val =
      Z[a](S, T.erase j) :=
  Fintype.sum_embedding_congr (a := fun (x : {x // x ∈ S}) y => a x.val y.val.val)
    (b := fun x y => a x.val y.val) (Equiv.refl _) (subtypeEraseEquiv hj).symm fun _ _ => rfl

/-- **Expansion along a column** (Talagrand (7.22)): for a remaining column `j`,
`Z(S, T) = Z(S, T - j) + ∑_{k ∈ S} a k j Z(S - k, T - j)`. -/
theorem embeddingSum_eq_erase_add_sum_mul (hj : j ∈ T) :
    Z[a](S, T) = Z[a](S, T.erase j) + ∑ k ∈ S, a k j * Z[a](S.erase k, T.erase j) := by
  rw [embeddingSum_def, Fintype.sum_embedding_eq_add_sum_mul
    (fun (x : {x // x ∈ S}) (y : {y // y ∈ T}) => a x.val y.val) ⟨j, hj⟩,
    embeddingSum_subtype_ne_eq a hj, ← Finset.sum_coe_sort S]
  exact congrArg _ (Finset.sum_congr rfl fun k _ => by rw [embeddingSum_erase_eq a k.property hj])

omit [DecidableEq ι] in
/-- **Removing one column at a time** (Talagrand (7.25)):
`∑_{j ∈ T} Z(S, T - j) = (card T - card S) Z(S, T)`, with natural-number subtraction (both sides
vanish when `card S > card T`). -/
theorem sum_embeddingSum_erase :
    ∑ j ∈ T, Z[a](S, T.erase j) = (#T - #S) • Z[a](S, T) := by
  have h := Fintype.sum_sum_embedding_subtype_ne
    fun (x : {x // x ∈ S}) (y : {y // y ∈ T}) => a x.val y.val
  rw [Fintype.card_coe, Fintype.card_coe] at h
  rw [embeddingSum_def a S T, ← h, ← Finset.sum_coe_sort T]
  exact Finset.sum_congr rfl fun j _ => (embeddingSum_subtype_ne_eq a j.property).symm

/-- **The fibre of a row.** The injections sending the row `i` to the column `l` contribute
`a i l Z(S - i, T - l)`; divided by `Z(S, T)` this is the Gibbs probability that `σ i = l`
(Talagrand, line after (7.7)). -/
theorem embeddingSum_filter_apply_eq (hi : i ∈ S) (hl : l ∈ T) :
    ∑ σ : {x // x ∈ S} ↪ {y // y ∈ T} with (σ ⟨i, hi⟩ : κ) = l, ∏ x, a x.val (σ x).val =
      a i l * Z[a](S.erase i, T.erase l) := by
  have : univ.filter (fun σ : {x // x ∈ S} ↪ {y // y ∈ T} => (σ ⟨i, hi⟩ : κ) = l) =
      univ.filter (fun σ => σ ⟨i, hi⟩ = ⟨l, hl⟩) :=
    Finset.filter_congr fun σ _ => by rw [Subtype.ext_iff]
  rw [this, Fintype.sum_embedding_apply_eq (fun (x : {x // x ∈ S}) (y : {y // y ∈ T}) =>
    a x.val y.val), embeddingSum_erase_eq a hi hl]

omit [DecidableEq ι] [DecidableEq κ] in
/-- `Z(S, T)` only depends on the weights of the remaining rows and columns. -/
theorem embeddingSum_congr {b : ι → κ → R} (h : ∀ x ∈ S, ∀ y ∈ T, a x y = b x y) :
    Z[a](S, T) = Z[b](S, T) :=
  sum_congr rfl fun σ _ => prod_congr rfl fun x _ => h x.val x.property _ (σ x).property

/-- **The fibre of two rows** (Talagrand (7.100), corrected). The injections sending the
distinct rows `i₁`, `i₂` to the distinct columns `l₁`, `l₂` contribute
`a i₁ l₁ a i₂ l₂ Z(S - i₁ - i₂, T - l₁ - l₂)`. The book prints the weight as `a(i₁, i₂) a(j₁, j₂)`.
The proof sets the weights of the row `i₂` outside the column `l₂` to zero and expands twice. -/
theorem embeddingSum_filter_apply_eq_apply_eq {i₁ i₂ : ι} {l₁ l₂ : κ} (hi₁ : i₁ ∈ S)
    (hi₂ : i₂ ∈ S) (hi : i₁ ≠ i₂) (hl₁ : l₁ ∈ T) (hl₂ : l₂ ∈ T) (hl : l₁ ≠ l₂) :
    ∑ σ : {x // x ∈ S} ↪ {y // y ∈ T} with (σ ⟨i₁, hi₁⟩ : κ) = l₁ ∧ (σ ⟨i₂, hi₂⟩ : κ) = l₂,
      ∏ x, a x.val (σ x).val =
      a i₁ l₁ * a i₂ l₂ * Z[a]((S.erase i₁).erase i₂, (T.erase l₁).erase l₂) := by
  have hstep : ∑ σ : {x // x ∈ S} ↪ {y // y ∈ T} with
      (σ ⟨i₁, hi₁⟩ : κ) = l₁ ∧ (σ ⟨i₂, hi₂⟩ : κ) = l₂, ∏ x, a x.val (σ x).val =
      ∑ σ : {x // x ∈ S} ↪ {y // y ∈ T} with (σ ⟨i₁, hi₁⟩ : κ) = l₁,
        ∏ x, (fun x y => if x = i₂ ∧ y ≠ l₂ then 0 else a x y) x.val (σ x).val := by
    rw [sum_filter, sum_filter]
    refine sum_congr rfl fun σ _ => ?_
    by_cases h₁ : (σ ⟨i₁, hi₁⟩ : κ) = l₁
    · by_cases h₂ : (σ ⟨i₂, hi₂⟩ : κ) = l₂
      · rw [ite_eq_left ⟨h₁, h₂⟩, ite_eq_left h₁]
        refine prod_congr rfl fun x _ => ?_
        by_cases hx : x.val = i₂
        · have : x = ⟨i₂, hi₂⟩ := Subtype.ext hx
          subst this
          simp [h₂]
        · simp [hx]
      · rw [ite_eq_right (fun h => h₂ h.2), ite_eq_left h₁]
        exact (prod_eq_zero (i := ⟨i₂, hi₂⟩) (mem_univ _) (by simp [h₂])).symm
    · rw [ite_eq_right (fun h => h₁ h.1), ite_eq_right h₁]
  have hi₂' : i₂ ∈ S.erase i₁ := mem_erase.2 ⟨hi.symm, hi₂⟩
  have hl₂' : l₂ ∈ T.erase l₁ := mem_erase.2 ⟨hl.symm, hl₂⟩
  rw [hstep, embeddingSum_filter_apply_eq (fun x y => if x = i₂ ∧ y ≠ l₂ then 0 else a x y) hi₁ hl₁,
    embeddingSum_eq_sum_mul_erase (fun x y => if x = i₂ ∧ y ≠ l₂ then 0 else a x y) hi₂',
    sum_eq_single_of_mem l₂ hl₂' fun l _ hl => by simp [hl], ite_eq_right (fun h => hi h.1),
    ite_eq_right (fun h => h.2 rfl), mul_assoc]
  congr 2
  exact embeddingSum_congr (fun x y => if x = i₂ ∧ y ≠ l₂ then 0 else a x y)
    fun x hx y _ => ite_eq_right fun h => ne_of_mem_erase hx h.1

omit [DecidableEq ι] [DecidableEq κ] in
/-- **Relabelling.** Composing the weights with injections of the rows and of the columns is the
same as mapping the remaining sets. -/
theorem embeddingSum_comp {ι' κ' : Type*} (e : ι ↪ ι') (f : κ ↪ κ') (b : ι' → κ' → R) :
    Z[fun x y => b (e x) (f y)](S, T) = Z[b](S.map e, T.map f) :=
  Fintype.sum_embedding_congr
    (a := fun (x : {x // x ∈ S}) (y : {y // y ∈ T}) => b (e x) (f y))
        (b := fun x y => b x.val y.val)
    (equivMap e S) (equivMap f T) fun _ _ => rfl

omit [DecidableEq ι] [DecidableEq κ] in
/-- More remaining rows than columns: no injection, `Z(S, T) = 0`. -/
theorem embeddingSum_eq_zero_of_card_lt (h : #T < #S) : Z[a](S, T) = 0 :=
  Fintype.sum_embedding_eq_zero_of_card_lt (by simpa using h)
    (fun (x : {x // x ∈ S}) (y : {y // y ∈ T}) => a x.val y.val)

omit [DecidableEq ι] [DecidableEq κ] in
/-- With unit weights, `Z(S, T)` is the number `card T (card T - 1) ⋯ (card T - card S + 1)` of
injections. -/
theorem embeddingSum_one : Z[fun _ _ => (1 : R)](S, T) = (#T).descFactorial #S := by
  simp [embeddingSum_def]

omit [DecidableEq ι] [DecidableEq κ] in
/-- No remaining rows: the empty injection has weight one. -/
@[simp]
theorem embeddingSum_empty : Z[a]((∅ : Finset ι), T) = 1 := by
  simp [embeddingSum_def]

end Finset

namespace Finset

variable {ι κ R : Type*} [CommSemiring R] [PartialOrder R] {a : ι → κ → R}
  {S : Finset ι} {T T' : Finset κ}

/-- Positive weights and at least as many columns as rows give `0 < Z(S, T)`. -/
theorem embeddingSum_pos [IsStrictOrderedRing R] (ha : ∀ x ∈ S, ∀ y ∈ T, 0 < a x y)
    (h : #S ≤ #T) : 0 < Z[a](S, T) :=
  Fintype.sum_embedding_pos (a := fun (x : {x // x ∈ S}) (y : {y // y ∈ T}) => a x.val y.val)
    (fun x y => ha x.val x.property y.val y.property) (by simpa using h)

/-- Nonnegative weights give `0 ≤ Z(S, T)`. -/
theorem embeddingSum_nonneg [IsOrderedRing R] (ha : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ a x y) :
    0 ≤ Z[a](S, T) :=
  Fintype.sum_embedding_nonneg (a := fun (x : {x // x ∈ S}) (y : {y // y ∈ T}) => a x.val y.val)
    fun x y => ha x.val x.property y.val y.property

/-- **Monotonicity in the columns.** With nonnegative weights, `Z(S, T) ≤ Z(S, T')` for
`T ⊆ T'`. -/
theorem embeddingSum_mono [IsOrderedRing R] (ha : ∀ x ∈ S, ∀ y ∈ T', 0 ≤ a x y)
    (h : T ⊆ T') : Z[a](S, T) ≤ Z[a](S, T') :=
  Fintype.sum_embedding_comp_le (α := {x // x ∈ S}) (β := {y // y ∈ T}) (β' := {y // y ∈ T'})
    (a := fun x y => a x.val y.val)
    (fun x y => ha x.val x.property y.val y.property) ⟨fun y => ⟨y.val, h y.property⟩, fun _ _ hy =>
      Subtype.ext (Subtype.mk.inj hy)⟩

/-- **Entrywise bounds.** If every weight lies in `[c, d]` with `0 ≤ c`, then `Z(S, T)` lies
between `c ^ #S` and `d ^ #S` times the number `(#T).descFactorial #S` of injections. -/
theorem embeddingSum_mem_Icc [IsOrderedRing R] {c d : R} (hc : 0 ≤ c)
    (ha : ∀ x ∈ S, ∀ y ∈ T, c ≤ a x y ∧ a x y ≤ d) :
    Z[a](S, T) ∈ Set.Icc (((#T).descFactorial #S : ℕ) * c ^ #S)
      (((#T).descFactorial #S : ℕ) * d ^ #S) := by
  have hconst (e : R) : ∑ _σ : ({x // x ∈ S} ↪ {y // y ∈ T}), ∏ _x : {x // x ∈ S}, e =
      ((#T).descFactorial #S : ℕ) * e ^ #S := by
    simp [Fintype.card_embedding_eq]
  have hax (σ : {x // x ∈ S} ↪ {y // y ∈ T}) (x : {x // x ∈ S}) := ha x.val x.property (σ x).val
      (σ x).property
  refine ⟨?_, ?_⟩ <;> rw [← hconst] <;> refine Finset.sum_le_sum fun σ _ => ?_
  · exact Finset.prod_le_prod₀ (fun _ _ => hc) fun x _ => (hax σ x).1
  · exact Finset.prod_le_prod₀ (fun x _ => hc.trans (hax σ x).1) fun x _ => (hax σ x).2

end Finset
