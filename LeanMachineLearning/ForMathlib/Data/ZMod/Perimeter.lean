/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import TauCeti.Data.ZMod.Induction

/-!
# Sets with few boundary points in periodic lattices

A set of residues with exactly one point whose successor lies outside it is a cyclic interval, so
there are `n` such sets of each size `0 < a < n` in `ZMod n`. On the periodic square lattice
`(ZMod n)²`, a set of `m < n` sites has at least as many bonds leaving it in the positive directions
as its two projections have points. So a set of `⌊b² / 4⌋` sites with `b` such bonds is a product of
two cyclic intervals of sides `⌊b / 2⌋` and `⌈b / 2⌉`: there are `n²` of them for even `b` and
`2 n²` for odd `b`. These are the standard facts on minimal polyominoes, proved here on the torus;
we took them from no source.

## Main results

* `ZMod.card_filter_card_exit_eq_one`: the number of cyclic intervals of a given length.
* `ZMod.four_mul_card_le_sq`: `4 |T| ≤ p²` for the number `p` of leaving bonds.
* `ZMod.card_filter_card_eq_sq_div_four`: the number of extremal sets.
-/

public section

open Finset

namespace ZMod

variable {n : ℕ} [NeZero n] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The points of `I` whose successor is not in `I`. -/
local notation "∂[" I "]" => Finset.filter (fun x ↦ x + 1 ∉ I) I

/-- The points of `T` whose neighbour in the direction `i` is not in `T`. -/
local notation "∂[" T ", " i "]" => Finset.filter (fun x ↦ x + Pi.single i 1 ∉ T) T

/-- The interval of `a` residues starting at `z`. -/
local notation "J[" z ", " a "]" => Finset.image (fun t : ℕ ↦ z + (t : ZMod _)) (Finset.range a)

omit [NeZero n] in
private lemma injOn_add_natCast (z : ZMod n) {a : ℕ} (ha : a ≤ n) :
    Set.InjOn (fun t : ℕ ↦ z + (t : ZMod n)) (range a) := fun s hs t ht h ↦ by
  have hs' := mem_range.1 (mem_coe.1 hs)
  have ht' := mem_range.1 (mem_coe.1 ht)
  have h' := congrArg ZMod.val (add_left_cancel h)
  rwa [val_natCast_of_lt (by omega), val_natCast_of_lt (by omega)] at h'

omit [NeZero n] in
/-- An interval of `a < n` residues is left only from its last point. -/
private lemma filter_exit_interval (z : ZMod n) {a : ℕ} (ha0 : 0 < a) (ha : a < n) :
    ∂[J[z, a]] = {z + ((a - 1 : ℕ) : ZMod n)} := by
  have hmem (t : ℕ) (ht : t < n) : z + (t : ZMod n) ∈ J[z, a] ↔ t < a := by
    refine ⟨fun h ↦ ?_, fun h ↦ mem_image_of_mem _ (mem_range.2 h)⟩
    obtain ⟨s, hs, hst⟩ := mem_image.1 h
    have hs' := mem_range.1 hs
    have h' := congrArg ZMod.val (add_left_cancel hst)
    rw [val_natCast_of_lt (by omega), val_natCast_of_lt ht] at h'
    omega
  have hsucc (t : ℕ) (ht : t < a) : z + (t : ZMod n) + 1 ∈ J[z, a] ↔ t + 1 < a := by
    rw [add_assoc, ← Nat.cast_add_one]
    rcases eq_or_lt_of_le (show t + 1 ≤ n by omega) with h | h
    · omega
    · exact hmem _ h
  ext x
  rw [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hx, hx'⟩
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hx
    rw [hsucc t (mem_range.1 ht)] at hx'
    rw [show t = a - 1 by have := mem_range.1 ht; omega]
  · rintro rfl
    refine ⟨(hmem _ (by omega)).2 (by omega), ?_⟩
    rw [hsucc _ (by omega)]
    omega

/-- A set of `a < n` residues with a single exit `e` is the interval ending at `e`. -/
private lemma eq_interval_of_filter_exit {I : Finset (ZMod n)} {e : ZMod n}
    (he : ∂[I] = {e}) (hI : #I < n) : I = J[e - ((#I - 1 : ℕ) : ZMod n), #I] := by
  refine eq_of_subset_of_card_le (fun y hy ↦ ?_)
    (by rw [card_image_of_injOn (injOn_add_natCast _ hI.le), card_range])
  have hex : ∃ t : ℕ, y + (t : ZMod n) ∉ I ∧ t < n := by
    obtain ⟨c, -, hc⟩ := exists_mem_notMem_of_card_lt_card (s := I) (t := univ)
      (by rwa [card_univ, ZMod.card])
    exact ⟨(c - y).val, by rwa [natCast_zmod_val, add_sub_cancel], val_lt _⟩
  set t := Nat.find hex with ht
  have hspec := Nat.find_spec hex
  have ht0 : t ≠ 0 := fun h ↦ hspec.1 (by rw [← ht, h, Nat.cast_zero, add_zero]; exact hy)
  have hbelow (s : ℕ) (hs : s < t) : y + (s : ZMod n) ∈ I :=
    by_contra fun h ↦ Nat.find_min hex hs ⟨h, hs.trans hspec.2⟩
  have hlast : y + ((t - 1 : ℕ) : ZMod n) = e := by
    refine mem_singleton.1 (he ▸ mem_filter.2 ⟨hbelow _ (by omega), ?_⟩)
    rw [add_assoc, ← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
    exact hspec.1
  have htI : t ≤ #I := by
    refine le_of_eq_of_le ?_ (card_le_card (s := J[y, t])
      (image_subset_iff.2 fun s hs ↦ hbelow s (mem_range.1 hs)))
    rw [card_image_of_injOn (injOn_add_natCast _ hspec.2.le), card_range]
  refine mem_image.2 ⟨#I - t, mem_range.2 (by omega), ?_⟩
  rw [← hlast, Nat.cast_sub htI, Nat.cast_sub (show 1 ≤ t by omega),
    Nat.cast_sub (show 1 ≤ #I by omega)]
  ring

/-- **The cyclic intervals.** `ZMod n` has `n` sets of `0 < a < n` residues which are left by `+ 1`
from a single point. -/
theorem card_filter_card_exit_eq_one {a : ℕ} (ha0 : 0 < a) (ha : a < n) :
    #{I : Finset (ZMod n) | #I = a ∧ #∂[I] = 1} = n := by
  have h : ({I : Finset (ZMod n) | #I = a ∧ #∂[I] = 1} : Finset _) =
      univ.image fun z : ZMod n ↦ J[z, a] := by
    ext I
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨-, rfl, hI⟩
      obtain ⟨e, he⟩ := card_eq_one.1 hI
      exact ⟨_, mem_univ _, (eq_interval_of_filter_exit he ha).symm⟩
    · rintro ⟨z, -, rfl⟩
      refine ⟨mem_univ _, ?_, by rw [filter_exit_interval z ha0 ha, card_singleton]⟩
      rw [card_image_of_injOn (injOn_add_natCast _ ha.le), card_range]
  rw [h, card_image_of_injective, card_univ, ZMod.card]
  intro z w hzw
  have h' := congrArg (fun I : Finset (ZMod n) ↦ ∂[I]) hzw
  simp only [filter_exit_interval _ ha0 ha, singleton_inj] at h'
  exact add_right_cancel h'

/-- A set of fewer than `n` sites of `(ZMod n)^ι` is left in the direction `i` at least once on
every line which meets it. So the projection along `i` has at most as many points. -/
private lemma card_image_le_card_exit {T : Finset (ι → ZMod n)} (hT : #T < n) {i j : ι}
    (hij : i ≠ j) (hι : ∀ k, k = i ∨ k = j) : #(T.image fun x ↦ x j) ≤ #∂[T, i] := by
  refine le_trans (card_le_card fun y hy ↦ ?_) (card_image_le (f := fun x : ι → ZMod n ↦ x j))
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
  set L : Finset (ZMod n) := {z | Function.update x i z ∈ T} with hL
  have hmem (z : ZMod n) : z ∈ L ↔ Function.update x i z ∈ T := by simp [hL]
  have hne : L.Nonempty := ⟨x i, (hmem _).2 (by rwa [Function.update_eq_self])⟩
  have hcard : #L ≤ #T := card_le_card_of_injOn (Function.update x i) (fun z hz ↦ (hmem z).1 hz)
    (Function.update_injective x i).injOn
  have huniv : (L : Set (ZMod n)) ≠ Set.univ := fun h ↦ by
    rw [coe_eq_univ] at h
    rw [h, card_univ, ZMod.card] at hcard
    omega
  obtain ⟨z, hz, hz'⟩ := exists_mem_add_one_notMem (A := (L : Set (ZMod n))) hne huniv
  rw [mem_coe, hmem] at hz hz'
  refine mem_image.2 ⟨Function.update x i z, mem_filter.2 ⟨hz, ?_⟩,
    Function.update_of_ne hij.symm _ _⟩
  have h : Function.update x i z + Pi.single i 1 = Function.update x i (z + 1) := by
    funext k
    rcases eq_or_ne k i with rfl | hk
    · simp
    · simp [hk]
  rwa [h]

/-- **Isoperimetry on the periodic square lattice.** A set of fewer than `n` sites with `p` leaving
bonds in the positive directions has `4 |T| ≤ p²`. -/
theorem four_mul_card_le_sq (hι : Fintype.card ι = 2) {T : Finset (ι → ZMod n)} (hT : #T < n) :
    4 * #T ≤ (∑ i, #∂[T, i]) ^ 2 := by
  obtain ⟨i, j, hij, huniv⟩ := card_eq_two.1 (card_univ.trans hι)
  have hk (k : ι) : k = i ∨ k = j := by simpa [huniv] using mem_univ k
  rw [huniv, sum_pair hij]
  have hprod : #T ≤ #(T.image fun x ↦ x i) * #(T.image fun x ↦ x j) := by
    have hsub : T ⊆ Fintype.piFinset fun k ↦ T.image fun x ↦ x k := fun x hx ↦
      Fintype.mem_piFinset.2 fun k ↦ mem_image_of_mem (fun x ↦ x k) hx
    refine (card_le_card hsub).trans_eq ?_
    rw [Fintype.card_piFinset, huniv, prod_pair hij]
  have hi := card_image_le_card_exit hT hij hk
  have hj := card_image_le_card_exit hT hij.symm fun k ↦ (hk k).symm
  have := four_mul_le_sq_add (#(T.image fun x ↦ x i)) (#(T.image fun x ↦ x j))
  nlinarith

omit [NeZero n] in
/-- A product of two sets is left in one direction from the product of its exits there with the
other side. -/
private lemma card_exit_piFinset {i j : ι} (hij : i ≠ j) (huniv : (univ : Finset ι) = {i, j})
    (A : ι → Finset (ZMod n)) :
    #∂[Fintype.piFinset A, i] = #∂[A i] * #(A j) := by
  have hk (k : ι) : k = i ∨ k = j := by simpa [huniv] using mem_univ k
  have h : ∂[Fintype.piFinset A, i] = Fintype.piFinset (Function.update A i ∂[A i]) := by
    ext x
    simp only [mem_filter, Fintype.mem_piFinset]
    have hsplit (B : ι → Finset (ZMod n)) (y : ι → ZMod n) :
        (∀ k, y k ∈ B k) ↔ y i ∈ B i ∧ y j ∈ B j :=
      ⟨fun h ↦ ⟨h i, h j⟩, fun h k ↦ by rcases hk k with rfl | rfl; exacts [h.1, h.2]⟩
    rw [hsplit, hsplit, hsplit, Function.update_self, Function.update_of_ne hij.symm,
      mem_filter]
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, add_zero]
    tauto
  rw [h, Fintype.card_piFinset, huniv, prod_pair hij, Function.update_self,
    Function.update_of_ne hij.symm]

/-- The sides of a rectangle with half perimeter at most `b` and area at least `⌊b² / 4⌋`. -/
private lemma eq_half_of_sq_div_four_le_mul {a c b : ℕ} (hb : 2 ≤ b) (hac : a + c ≤ b)
    (h : b ^ 2 / 4 ≤ a * c) : a + c = b ∧ (a = b / 2 ∨ a = b - b / 2) ∧ a * c = b ^ 2 / 4 := by
  have hsum : a + c = b := by
    refine le_antisymm hac (not_lt.1 fun hlt ↦ ?_)
    have h1 : 4 * (a * c) ≤ (a + c) ^ 2 := by
      rw [← mul_assoc]
      exact four_mul_le_sq_add a c
    have h2 : (a + c) ^ 2 ≤ (b - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h3 : b ^ 2 ≤ 4 * (b ^ 2 / 4) + 1 := by
      obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' b
      · rw [show (2 * r) ^ 2 = 4 * (r * r) by ring, Nat.mul_div_cancel_left _ four_pos]
        omega
      · rw [show (2 * r + 1) ^ 2 = 1 + 4 * (r * (r + 1)) by ring,
          Nat.add_mul_div_left _ _ four_pos]
        omega
    have h5 : b ^ 2 ≤ (b - 1) ^ 2 + 1 := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hb
    rw [show 2 + d - 1 = d + 1 by omega] at h5
    nlinarith
  obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' b
  · have h4 : (2 * r) ^ 2 / 4 = r * r := by
      rw [show (2 * r) ^ 2 = 4 * (r * r) by ring, Nat.mul_div_cancel_left _ four_pos]
    rw [h4] at h ⊢
    have ha : a = r := by
      have hc : c = 2 * r - a := by omega
      zify [show a ≤ 2 * r by omega] at h hc
      rw [hc] at h
      have : ((a : ℤ) - r) ^ 2 ≤ 0 := by nlinarith
      have := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
      omega
    obtain rfl : c = r := by omega
    exact ⟨hsum, Or.inl (by omega), by rw [ha]⟩
  · have h4 : (2 * r + 1) ^ 2 / 4 = r * (r + 1) := by
      rw [show (2 * r + 1) ^ 2 = 1 + 4 * (r * (r + 1)) by ring,
        Nat.add_mul_div_left _ _ four_pos, Nat.div_eq_of_lt (by omega), zero_add]
    rw [h4] at h ⊢
    have ha : a = r ∨ a = r + 1 := by
      have hc : c = 2 * r + 1 - a := by omega
      zify [show a ≤ 2 * r + 1 by omega] at h hc
      rw [hc] at h
      by_contra! hne
      rcases lt_or_gt_of_ne hne.1 with h5 | h5
      · have : (a : ℤ) ≤ r - 1 := by omega
        nlinarith
      · have : (r : ℤ) + 2 ≤ a := by omega
        nlinarith
    refine ⟨hsum, by omega, ?_⟩
    rcases ha with rfl | rfl
    · rw [show c = a + 1 by omega]
    · rw [show c = r by omega, mul_comm]

/-- The two sides of the extremal rectangles are positive and have the right product. -/
private lemma pos_of_eq_half {a b : ℕ} (hb : 2 ≤ b) (ha : a = b / 2 ∨ a = b - b / 2) :
    0 < a ∧ 0 < b - a ∧ a * (b - a) = b ^ 2 / 4 := by
  have h4 : (b / 2) * (b - b / 2) = b ^ 2 / 4 := by
    obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' b
    · rw [show 2 * r / 2 = r by omega, show 2 * r - r = r by omega,
        show (2 * r) ^ 2 = 4 * (r * r) by ring, Nat.mul_div_cancel_left _ four_pos]
    · rw [show (2 * r + 1) / 2 = r by omega, show 2 * r + 1 - r = r + 1 by omega,
        show (2 * r + 1) ^ 2 = 1 + 4 * (r * (r + 1)) by ring,
        Nat.add_mul_div_left _ _ four_pos, Nat.div_eq_of_lt (by omega), zero_add]
  rcases ha with rfl | rfl
  · exact ⟨by omega, by omega, h4⟩
  · refine ⟨by omega, by omega, ?_⟩
    rw [show b - (b - b / 2) = b / 2 by omega, mul_comm, h4]

/-- The number of pairs of cyclic intervals with sides `⌊b / 2⌋` and `⌈b / 2⌉`, in either
order. -/
private lemma card_biUnion_intervals {b : ℕ} (hb : 2 ≤ b) (hn : b ^ 2 / 4 < n) :
    #(({b / 2, b - b / 2} : Finset ℕ).biUnion fun a ↦
      ({I : Finset (ZMod n) | #I = a ∧ #∂[I] = 1} : Finset _) ×ˢ
        ({I : Finset (ZMod n) | #I = b - a ∧ #∂[I] = 1} : Finset _)) =
      (if Even b then 1 else 2) * n ^ 2 := by
  set V : ℕ → Finset (Finset (ZMod n)) := fun a ↦ {I | #I = a ∧ #∂[I] = 1} with hV
  rw [card_biUnion]
  · have h (a : ℕ) (ha : a ∈ ({b / 2, b - b / 2} : Finset ℕ)) :
        #(V a ×ˢ V (b - a)) = n ^ 2 := by
      have ha' := pos_of_eq_half hb (by simpa using ha)
      have hmn : a * (b - a) < n := ha'.2.2 ▸ hn
      rw [card_product, card_filter_card_exit_eq_one ha'.1
          ((Nat.le_mul_of_pos_right _ ha'.2.1).trans_lt hmn),
        card_filter_card_exit_eq_one ha'.2.1
          ((Nat.le_mul_of_pos_left _ ha'.1).trans_lt hmn), sq]
    rw [sum_congr rfl h, sum_const, smul_eq_mul]
    congr 1
    split_ifs with hev
    · rw [show b - b / 2 = b / 2 by have := Nat.even_iff.1 hev; omega, pair_eq_singleton,
        card_singleton]
    · exact card_pair (by have := Nat.odd_iff.1 (Nat.not_even_iff_odd.1 hev); omega)
  · refine fun a _ c _ hac ↦ disjoint_left.2 fun q hqa hqc ↦ hac ?_
    exact (mem_filter.1 (mem_product.1 hqa).1).2.1.symm.trans
      (mem_filter.1 (mem_product.1 hqc).1).2.1

/-- A set of `⌊b² / 4⌋` sites with `b` leaving bonds is a product of two cyclic intervals. -/
private lemma exists_eq_piFinset {b : ℕ} (hb : 2 ≤ b) {T : Finset (ι → ZMod n)} (hn : #T < n)
    {i j : ι} (hij : i ≠ j) (huniv : (univ : Finset ι) = {i, j}) (hT : #T = b ^ 2 / 4)
    (hp : ∑ k, #∂[T, k] = b) : ∃ A : ι → Finset (ZMod n), T = Fintype.piFinset A ∧
      (#(A i) = b / 2 ∨ #(A i) = b - b / 2) ∧ #(A j) = b - #(A i) ∧
      #∂[A i] = 1 ∧ #∂[A j] = 1 := by
  have hk (k : ι) : k = i ∨ k = j := by simpa [huniv] using mem_univ k
  set A : ι → Finset (ZMod n) := fun k ↦ T.image fun x ↦ x k with hA
  have hsub : T ⊆ Fintype.piFinset A := fun x hx ↦
    Fintype.mem_piFinset.2 fun k ↦ mem_image_of_mem (fun x ↦ x k) hx
  have hcard : #(Fintype.piFinset A) = #(A i) * #(A j) := by
    rw [Fintype.card_piFinset, huniv, prod_pair hij]
  have hi : #(A j) ≤ #∂[T, i] := card_image_le_card_exit hn hij hk
  have hj : #(A i) ≤ #∂[T, j] := card_image_le_card_exit hn hij.symm fun k ↦ (hk k).symm
  rw [huniv, sum_pair hij] at hp
  obtain ⟨hsum, hside, harea⟩ := eq_half_of_sq_div_four_le_mul (a := #(A i)) (c := #(A j)) hb
    (by omega) (hT ▸ hcard ▸ card_le_card hsub)
  have heq : T = Fintype.piFinset A :=
    eq_of_subset_of_card_le hsub (by rw [hcard, harea, hT])
  have hEi : #∂[T, i] = #∂[A i] * #(A j) := by
    conv_lhs => rw [heq]
    exact card_exit_piFinset hij huniv A
  have hEj : #∂[T, j] = #∂[A j] * #(A i) := by
    conv_lhs => rw [heq]
    exact card_exit_piFinset hij.symm (by rw [huniv, pair_comm]) A
  have hAi : 0 < #(A i) := by omega
  have hAj : 0 < #(A j) := by omega
  have h1 : #∂[T, i] = #(A j) := by omega
  have h2 : #∂[T, j] = #(A i) := by omega
  exact ⟨A, heq, hside, by omega,
    Nat.eq_of_mul_eq_mul_right hAj (by rw [← hEi, h1, one_mul]),
    Nat.eq_of_mul_eq_mul_right hAi (by rw [← hEj, h2, one_mul])⟩

/-- A product of two nonempty sets in two coordinates determines its factors. -/
private lemma eq_of_piFinset_ite_eq {α : Type*} {i j : ι} (hij : i ≠ j)
    (hk : ∀ k, k = i ∨ k = j) {q r : Finset α × Finset α} (hq : q.1.Nonempty ∧ q.2.Nonempty)
    (hr : r.1.Nonempty ∧ r.2.Nonempty)
    (h : Fintype.piFinset (fun k ↦ if k = i then q.1 else q.2) =
      Fintype.piFinset fun k ↦ if k = i then r.1 else r.2) : q = r := by
  have hmem (q : Finset α × Finset α) (x y : α) :
      (fun k ↦ if k = i then x else y) ∈ Fintype.piFinset (fun k ↦ if k = i then q.1 else q.2) ↔
        x ∈ q.1 ∧ y ∈ q.2 := by
    rw [Fintype.mem_piFinset]
    refine ⟨fun h ↦ ⟨by simpa using h i, by simpa [hij.symm] using h j⟩, fun hxy k ↦ ?_⟩
    rcases hk k with hki | hkj
    · simpa [hki] using hxy.1
    · simpa [hkj, hij.symm] using hxy.2
  have hsub (q r : Finset α × Finset α) (hq : q.1.Nonempty ∧ q.2.Nonempty)
      (h : Fintype.piFinset (fun k ↦ if k = i then q.1 else q.2) =
        Fintype.piFinset fun k ↦ if k = i then r.1 else r.2) : q.1 ⊆ r.1 ∧ q.2 ⊆ r.2 := by
    obtain ⟨x₀, hx₀⟩ := hq.1
    obtain ⟨y₀, hy₀⟩ := hq.2
    exact ⟨fun x hx ↦ ((hmem r x y₀).1 (h ▸ (hmem q x y₀).2 ⟨hx, hy₀⟩)).1,
      fun y hy ↦ ((hmem r x₀ y).1 (h ▸ (hmem q x₀ y).2 ⟨hx₀, hy⟩)).2⟩
  have h1 := hsub q r hq h
  have h2 := hsub r q hr h.symm
  exact Prod.ext (h1.1.antisymm h2.1) (h1.2.antisymm h2.2)

/-- **The minimal sets of the periodic square lattice.** For `b ≥ 2` and `⌊b² / 4⌋ < n`, the number
of sets of `⌊b² / 4⌋` sites with `b` leaving bonds in the positive directions is `n²` for even `b`
and `2 n²` for odd `b`. -/
theorem card_filter_card_eq_sq_div_four (hι : Fintype.card ι = 2) {b : ℕ} (hb : 2 ≤ b)
    (hn : b ^ 2 / 4 < n) :
    #{T : Finset (ι → ZMod n) | #T = b ^ 2 / 4 ∧ ∑ i, #∂[T, i] = b} =
      (if Even b then 1 else 2) * n ^ 2 := by
  obtain ⟨i, j, hij, huniv⟩ := card_eq_two.1 (card_univ.trans hι)
  have hk (k : ι) : k = i ∨ k = j := by simpa [huniv] using mem_univ k
  set V : ℕ → Finset (Finset (ZMod n)) := fun a ↦ {I | #I = a ∧ #∂[I] = 1} with hV
  set P : Finset (ZMod n) × Finset (ZMod n) → Finset (ι → ZMod n) :=
    fun q ↦ Fintype.piFinset fun k ↦ if k = i then q.1 else q.2 with hP
  set D : Finset (Finset (ZMod n) × Finset (ZMod n)) :=
    ({b / 2, b - b / 2} : Finset ℕ).biUnion fun a ↦ V a ×ˢ V (b - a) with hD
  have hside {a : ℕ} := pos_of_eq_half (a := a) hb
  have hPcard (q : Finset (ZMod n) × Finset (ZMod n)) : #(P q) = #q.1 * #q.2 := by
    rw [hP, Fintype.card_piFinset, huniv, prod_pair hij, ite_eq_left rfl, ite_eq_right hij.symm]
  have hDmem (q : Finset (ZMod n) × Finset (ZMod n)) : q ∈ D ↔
      (#q.1 = b / 2 ∨ #q.1 = b - b / 2) ∧ #q.2 = b - #q.1 ∧ #∂[q.1] = 1 ∧ #∂[q.2] = 1 := by
    simp only [hD, hV, mem_biUnion, mem_insert, mem_singleton, mem_product, mem_filter,
      mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, ⟨rfl, h1⟩, h2, h3⟩
      exact ⟨ha, h2, h1, h3⟩
    · rintro ⟨ha, h2, h1, h3⟩
      exact ⟨_, ha, ⟨rfl, h1⟩, h2, h3⟩
  have himage : ({T : Finset (ι → ZMod n) | #T = b ^ 2 / 4 ∧ ∑ i, #∂[T, i] = b} : Finset _) =
      D.image P := by
    ext T
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨-, hT, hp⟩
      obtain ⟨A, hTA, h1, h2, h3, h4⟩ := exists_eq_piFinset hb (hT ▸ hn) hij huniv hT hp
      refine ⟨(A i, A j), (hDmem _).2 ⟨h1, h2, h3, h4⟩, ?_⟩
      rw [hTA, hP]
      refine congrArg _ (funext fun k ↦ ?_)
      rcases hk k with rfl | rfl
      · exact ite_eq_left rfl
      · exact ite_eq_right hij.symm
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨h1, h2, h3, h4⟩ := (hDmem q).1 hq
      obtain ⟨ha, hc, harea⟩ := hside h1
      refine ⟨mem_univ _, by rw [hPcard, h2, harea], ?_⟩
      rw [huniv, sum_pair hij, hP,
        card_exit_piFinset hij huniv, card_exit_piFinset hij.symm (by rw [huniv, pair_comm])]
      simp only [ite_eq_left, ite_eq_right hij.symm, h3, h4, one_mul, h2]
      omega
  have hinj : Set.InjOn P D := fun q hq r hr h ↦ by
    have hne (q) (hq : q ∈ D) : q.1.Nonempty ∧ q.2.Nonempty := by
      obtain ⟨h1, h2, -⟩ := (hDmem q).1 hq
      exact ⟨card_pos.1 (hside h1).1, card_pos.1 (h2 ▸ (hside h1).2.1)⟩
    exact eq_of_piFinset_ite_eq hij hk (hne q hq) (hne r hr) h
  rw [himage, card_image_of_injOn hinj]
  exact card_biUnion_intervals hb hn

end ZMod
