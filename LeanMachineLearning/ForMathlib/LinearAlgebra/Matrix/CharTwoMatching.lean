/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Matching sums and determinants in characteristic two

A perfect matching of a finite set `S` is written as an involution of the ambient type whose
non-fixed points are exactly `S`. For weights with values in a commutative ring of characteristic
two we prove:

* `Matrix.det_eq_sum_matchings`: the determinant of a symmetric matrix with zero diagonal is the
  sum over the perfect matchings, the squared Pfaffian written without signs;
* `Equiv.Perm.sum_matchings_prod_add`: the matching sum of `a + b` splits over the subsets
  matched by `a`;
* `Equiv.Perm.natCast_card_matchings_fibers`: the number of matchings within the fibers of a map
  is odd exactly when all fibers are even.

## References

* Li, Li, Qi and Sun, *Differential transcendence and non-holonomicity of the three-dimensional
  Ising model*, arXiv:2612.02396, proof of Proposition 4.2.
-/

public section

open Finset Equiv

variable {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ] [CommRing R]

-- the perfect matchings of `S`
local macro "𝔐[" S:term "]" : term =>
  `(Finset.filter (fun σ : Equiv.Perm _ ↦ (∀ h, σ (σ h) = h) ∧ ∀ h, σ h = h ↔ h ∉ $S)
    Finset.univ)

namespace Equiv.Perm

/-- A matching maps its support to itself. -/
private lemma mem_apply_iff {σ : Perm ι} {S : Finset ι} (h : σ ∈ 𝔐[S]) (x : ι) :
    σ x ∈ S ↔ x ∈ S := by
  rw [mem_filter] at h
  have h1 := h.2.2 x
  have h2 := h.2.2 (σ x)
  rw [h.2.1 x] at h2
  rw [← not_iff_not, ← h1, ← h2, eq_comm]

/-- Restricting an involution to a stable set of its support gives a matching. -/
private lemma exists_restrict {σ : Perm ι} (hσ : Function.Involutive σ) {A : Finset ι}
    (hA : ∀ x, σ x ∈ A ↔ x ∈ A) (hfix : ∀ x ∈ A, σ x ≠ x) :
    ∃ τ ∈ 𝔐[A], ∀ x, τ x = if x ∈ A then σ x else x := by
  have hinv : Function.Involutive fun x ↦ if x ∈ A then σ x else x := fun x ↦ by
    by_cases hx : x ∈ A
    · simp [hx, hA, hσ x]
    · simp [hx]
  refine ⟨hinv.toPerm _, ?_, fun x ↦ rfl⟩
  refine mem_filter.2 ⟨mem_univ _, hinv, fun x ↦ ?_⟩
  change (if x ∈ A then σ x else x) = x ↔ x ∉ A
  by_cases hx : x ∈ A <;> simp [hx, hfix]

/-- Removing the pair of `h` from a matching. -/
private lemma swap_mul_mem {σ : Perm ι} {S : Finset ι} (hσ : σ ∈ 𝔐[S]) {h : ι} (hh : h ∈ S) :
    swap h (σ h) * σ ∈ 𝔐[(S.erase h).erase (σ h)] := by
  have hmem := hσ
  rw [mem_filter] at hmem
  have hσσ : ∀ x, σ (σ x) = x := hmem.2.1
  have hne : σ h ≠ h := fun e ↦ (hmem.2.2 h).1 e hh
  have key (x : ι) : (swap h (σ h) * σ) x = if x = h ∨ x = σ h then x else σ x := by
    rw [mul_apply]
    split_ifs with hx
    · rcases hx with rfl | rfl
      · exact swap_apply_right _ _
      · rw [hσσ]
        exact swap_apply_left _ _
    · push Not at hx
      refine swap_apply_of_ne_of_ne (fun e ↦ hx.2 ?_) fun e ↦ hx.1 (σ.injective e)
      rw [← hσσ x, e]
  refine mem_filter.2 ⟨mem_univ _, fun x ↦ ?_, fun x ↦ ?_⟩
  · by_cases hx : x = h ∨ x = σ h
    · rw [key x, ite_eq_left hx, key x, ite_eq_left hx]
    · have hx' : ¬(σ x = h ∨ σ x = σ h) := by
        push Not at hx ⊢
        exact ⟨fun e ↦ hx.2 (by rw [← hσσ x, e]), fun e ↦ hx.1 (σ.injective e)⟩
      rw [key x, ite_eq_right hx, key, ite_eq_right hx', hσσ]
  · rw [key]
    split_ifs with hx
    · rcases hx with rfl | rfl <;> simp
    · push Not at hx
      rw [hmem.2.2]
      simp [hx.1, hx.2]

/-- The matchings of `S` which pair `h` with `k` are the matchings of the rest. -/
private lemma card_matchings_filter_apply {S : Finset ι} {h k : ι} (hh : h ∈ S) (hk : k ∈ S)
    (hne : k ≠ h) (p : ι → κ) (hp : p k = p h) :
    #{σ ∈ 𝔐[S] | (∀ x, p (σ x) = p x) ∧ σ h = k} =
      #{σ ∈ 𝔐[(S.erase h).erase k] | ∀ x, p (σ x) = p x} := by
  have hpswap (x : ι) : p (swap h k x) = p x := by
    rcases eq_or_ne x h with rfl | hxh
    · rw [swap_apply_left, hp]
    rcases eq_or_ne x k with rfl | hxk
    · rw [swap_apply_right, hp]
    rw [swap_apply_of_ne_of_ne hxh hxk]
  refine card_bij' (fun σ _ ↦ swap h k * σ) (fun τ _ ↦ swap h k * τ) (fun σ hσ ↦ ?_)
    (fun τ hτ ↦ ?_) (fun σ _ ↦ swap_mul_self_mul _ _ _) fun τ _ ↦ swap_mul_self_mul _ _ _
  · rw [mem_filter] at hσ ⊢
    obtain ⟨hm, hpσ, rfl⟩ := hσ
    exact ⟨swap_mul_mem hm hh, fun x ↦ (hpswap _).trans (hpσ x)⟩
  · rw [mem_filter] at hτ
    have hτm := hτ.1
    rw [mem_filter] at hτm
    have hτh : τ h = h := (hτm.2.2 h).2 (by simp)
    have hτk : τ k = k := (hτm.2.2 k).2 (by simp)
    have key (x : ι) : (swap h k * τ) x = if x = h then k else if x = k then h else τ x := by
      rw [mul_apply]
      split_ifs with h1 h2
      · rw [h1, hτh, swap_apply_left]
      · rw [h2, hτk, swap_apply_right]
      · exact swap_apply_of_ne_of_ne (fun e ↦ h1 (τ.injective (e.trans hτh.symm)))
          fun e ↦ h2 (τ.injective (e.trans hτk.symm))
    have hinv : Function.Involutive (swap h k * τ) := fun x ↦ by
      rcases eq_or_ne x h with rfl | h1
      · rw [key x, ite_eq_left rfl, key, ite_eq_right hne, ite_eq_left rfl]
      rcases eq_or_ne x k with rfl | h2
      · rw [key x, ite_eq_right h1, ite_eq_left rfl, key, ite_eq_left rfl]
      have h3 : τ x ≠ h := fun e ↦ h1 (τ.injective (e.trans hτh.symm))
      have h4 : τ x ≠ k := fun e ↦ h2 (τ.injective (e.trans hτk.symm))
      rw [key x, ite_eq_right h1, ite_eq_right h2, key, ite_eq_right h3, ite_eq_right h4, hτm.2.1]
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hinv, fun x ↦ ?_⟩,
      fun x ↦ (hpswap _).trans (hτ.2 x), by rw [key, ite_eq_left rfl]⟩
    rw [key]
    split_ifs with h1 h2
    · simp [h1, hh, hne]
    · simp [h2, hk, hne.symm]
    · rw [hτm.2.2]
      simp [h1, h2]

/-- The empty set has one matching. -/
private lemma matchings_fibers_empty (p : ι → κ) :
    {σ ∈ 𝔐[(∅ : Finset ι)] | ∀ x, p (σ x) = p x} = {1} := by
  ext σ
  simp only [notMem_empty, not_false_eq_true, iff_true, mem_filter, mem_univ, true_and,
    mem_singleton]
  refine ⟨fun hσ ↦ Perm.ext hσ.1.2, ?_⟩
  rintro rfl
  simp

/-- The matchings within fibers are sorted by the partner of a point of their support. -/
private lemma card_matchings_eq_sum {S : Finset ι} {h : ι} (hh : h ∈ S) (p : ι → κ) :
    #{σ ∈ 𝔐[S] | ∀ x, p (σ x) = p x} =
      ∑ k ∈ S.erase h with p k = p h, #{σ ∈ 𝔐[S] | (∀ x, p (σ x) = p x) ∧ σ h = k} := by
  rw [card_eq_sum_card_fiberwise (f := fun σ ↦ σ h) (t := {k ∈ S.erase h | p k = p h})
    fun σ hσ ↦ ?_]
  · simp only [filter_filter, and_assoc]
  · rw [mem_coe, mem_filter] at hσ
    have hm := hσ.1
    refine mem_filter.2 ⟨mem_erase.2 ⟨fun e ↦ ?_, (mem_apply_iff hm h).2 hh⟩, hσ.2 h⟩
    rw [mem_filter] at hm
    exact (hm.2.2 h).1 e hh

open Classical in
/-- **Parity of the number of matchings within fibers.** In characteristic two, the number of
perfect matchings of `S` which preserve `p` is `1` if every fiber of `p` meets `S` in an even
number of points, and `0` otherwise. -/
theorem natCast_card_matchings_fibers [CharP R 2] (p : ι → κ) (S : Finset ι) :
    (#{σ ∈ 𝔐[S] | ∀ x, p (σ x) = p x} : R) =
      if ∀ v, Even #{x ∈ S | p x = v} then 1 else 0 := by
  induction S using Finset.strongInduction with | _ S ih =>
  rcases S.eq_empty_or_nonempty with rfl | ⟨h, hh⟩
  · rw [matchings_fibers_empty p]
    simp
  set F := {k ∈ S.erase h | p k = p h} with hF
  have hsplit : #{σ ∈ 𝔐[S] | ∀ x, p (σ x) = p x} =
      ∑ k ∈ F, #{σ ∈ 𝔐[S] | (∀ x, p (σ x) = p x) ∧ σ h = k} :=
    card_matchings_eq_sum hh p
  have hpair (k : ι) (hk : k ∈ F) :
      (#{σ ∈ 𝔐[S] | (∀ x, p (σ x) = p x) ∧ σ h = k} : R) =
        if ∀ v, Even #{x ∈ (S.erase h).erase k | p x = v} then 1 else 0 := by
    rw [hF, mem_filter, mem_erase] at hk
    rw [card_matchings_filter_apply hh hk.1.2 hk.1.1 p hk.2]
    exact ih _ ((erase_subset _ _).trans_ssubset (erase_ssubset hh))
  have hcount (k : ι) (hk : k ∈ F) (v : κ) :
      #{x ∈ S | p x = v} = #{x ∈ (S.erase h).erase k | p x = v} + if p h = v then 2 else 0 := by
    rw [hF, mem_filter] at hk
    rw [filter_erase, filter_erase]
    split_ifs with hv
    · have h1 : h ∈ {x ∈ S | p x = v} := mem_filter.2 ⟨hh, hv⟩
      have h2 : k ∈ {x ∈ S | p x = v}.erase h :=
        mem_erase.2 ⟨(mem_erase.1 hk.1).1, mem_filter.2 ⟨(mem_erase.1 hk.1).2, hk.2.trans hv⟩⟩
      have := card_erase_add_one h1
      have := card_erase_add_one h2
      omega
    · have h1 : h ∉ {x ∈ S | p x = v} := fun e ↦ hv (mem_filter.1 e).2
      have h2 : k ∉ {x ∈ S | p x = v} := fun e ↦ hv (hk.2.symm.trans (mem_filter.1 e).2)
      rw [erase_eq_of_notMem h1, erase_eq_of_notMem h2, add_zero]
  have hconst (k : ι) (hk : k ∈ F) :
      (∀ v, Even #{x ∈ (S.erase h).erase k | p x = v}) ↔ ∀ v, Even #{x ∈ S | p x = v} := by
    refine forall_congr' fun v ↦ ?_
    rw [hcount k hk v]
    split_ifs <;> simp [parity_simps]
  rw [hsplit, Nat.cast_sum, sum_congr rfl fun k hk ↦ (hpair k hk).trans
    (if_congr (hconst k hk) rfl rfl), sum_const, nsmul_eq_mul]
  split_ifs with heven
  · have hodd : Odd #F := by
      have h1 : h ∈ {x ∈ S | p x = p h} := mem_filter.2 ⟨hh, rfl⟩
      have h2 : F = {x ∈ S | p x = p h}.erase h := by rw [hF, filter_erase]
      have h3 := card_erase_add_one h1
      rw [← h2] at h3
      have h4 := heven (p h)
      rw [← h3, Nat.even_add_one, Nat.not_even_iff_odd] at h4
      exact h4
    rw [mul_one, CharTwo.natCast_eq_mod, Nat.odd_iff.1 hodd, Nat.cast_one]
  · rw [mul_zero]

/-- A product over the support of a matching of a function constant on the pairs is the square of
the product over the pairs. -/
lemma prod_eq_prod_filter_lt_sq {M : Type*} [CommMonoid M] [LinearOrder ι] {σ : Perm ι}
    {S : Finset ι} (hσ : σ ∈ 𝔐[S]) (f : ι → M) (hf : ∀ x, f (σ x) = f x) :
    ∏ x ∈ S, f x = (∏ x ∈ S with x < σ x, f x) ^ 2 := by
  have hm := hσ
  rw [mem_filter] at hm
  rw [sq, ← prod_filter_mul_prod_filter_not S fun x ↦ x < σ x]
  congr 1
  refine prod_bij' (fun x _ ↦ σ x) (fun x _ ↦ σ x) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    (fun x _ ↦ hm.2.1 x) (fun x _ ↦ hm.2.1 x) fun x _ ↦ (hf x).symm
  · rw [mem_filter] at hx ⊢
    refine ⟨(mem_apply_iff hσ x).2 hx.1, ?_⟩
    rw [hm.2.1]
    exact lt_of_le_of_ne (not_lt.1 hx.2) fun e ↦ (hm.2.2 x).1 e hx.1
  · rw [mem_filter] at hx ⊢
    refine ⟨(mem_apply_iff hσ x).2 hx.1, ?_⟩
    rw [hm.2.1]
    exact not_lt.2 hx.2.le

omit [Fintype ι] in
/-- The first points of the pairs are recovered from the union of the pairs. -/
private lemma filter_lt_union_image [LinearOrder ι] {σ : Perm ι} (hσσ : ∀ x, σ (σ x) = x)
    {T : Finset ι} (hT : ∀ x ∈ T, x < σ x) : {x ∈ T ∪ T.image σ | x < σ x} = T := by
  ext x
  simp only [mem_filter, mem_union, mem_image]
  refine ⟨?_, fun hx ↦ ⟨Or.inl hx, hT x hx⟩⟩
  rintro ⟨hx | ⟨y, hy, rfl⟩, hlt⟩
  · exact hx
  · rw [hσσ] at hlt
    exact absurd hlt (hT y hy).asymm

omit [Fintype ι] in
/-- A stable set without fixed points is the union of its pairs. -/
private lemma filter_lt_union_image_filter [LinearOrder ι] {σ : Perm ι}
    (hσσ : ∀ x, σ (σ x) = x) {A : Finset ι} (hA : ∀ x, σ x ∈ A ↔ x ∈ A)
    (hfix : ∀ x ∈ A, σ x ≠ x) : {x ∈ A | x < σ x} ∪ {x ∈ A | x < σ x}.image σ = A := by
  ext x
  simp only [mem_union, mem_filter, mem_image]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro (hx | ⟨y, hy, rfl⟩)
    · exact hx.1
    · exact (hA y).2 hy.1
  · rcases lt_or_gt_of_ne (hfix x hx) with h | h
    · exact Or.inr ⟨σ x, ⟨(hA x).2 hx, by rwa [hσσ]⟩, hσσ x⟩
    · exact Or.inl ⟨hx, h⟩

/-- Expanding the product over the pairs of a matching gives a sum over stable subsets. -/
private lemma prod_filter_lt_add [LinearOrder ι] {M : Type*} [CommSemiring M] {σ : Perm ι}
    {S : Finset ι} (hσ : σ ∈ 𝔐[S]) (a b : ι → ι → M) :
    ∏ x ∈ S with x < σ x, (a x (σ x) + b x (σ x)) =
      ∑ A ∈ {A ∈ S.powerset | ∀ x, σ x ∈ A ↔ x ∈ A},
        (∏ x ∈ A with x < σ x, a x (σ x)) * ∏ x ∈ S \ A with x < σ x, b x (σ x) := by
  have hm := hσ
  rw [mem_filter] at hm
  have hσσ : ∀ x, σ (σ x) = x := hm.2.1
  rw [prod_add]
  have hA {T : Finset ι} (hT : T ⊆ {x ∈ S | x < σ x}) : {x ∈ T ∪ T.image σ | x < σ x} = T :=
    filter_lt_union_image hσσ fun x hx ↦ (mem_filter.1 (hT hx)).2
  have hB {A : Finset ι} (hA : ∀ x, σ x ∈ A ↔ x ∈ A) (hAS : A ⊆ S) :
      {x ∈ A | x < σ x} ∪ {x ∈ A | x < σ x}.image σ = A :=
    filter_lt_union_image_filter hσσ hA fun x hx e ↦ (hm.2.2 x).1 e (hAS hx)
  have hsdiff (T : Finset ι) (hT : T ⊆ {x ∈ S | x < σ x}) :
      {x ∈ S | x < σ x} \ T = {x ∈ S \ (T ∪ T.image σ) | x < σ x} := by
    ext x
    simp only [mem_sdiff, mem_filter]
    refine ⟨fun ⟨hx, hxT⟩ ↦ ⟨⟨hx.1, fun h ↦ hxT ?_⟩, hx.2⟩, fun ⟨hx, hlt⟩ ↦
      ⟨⟨hx.1, hlt⟩, fun h ↦ hx.2 (mem_union_left _ h)⟩⟩
    rw [← hA hT]
    exact mem_filter.2 ⟨h, hx.2⟩
  refine sum_bij' (fun T _ ↦ T ∪ T.image σ) (fun A _ ↦ {x ∈ A | x < σ x}) (fun T hT ↦ ?_)
    (fun A hA' ↦ ?_) (fun T hT ↦ hA (mem_powerset.1 hT))
    (fun A hA' ↦ hB (mem_filter.1 hA').2 (mem_powerset.1 (mem_filter.1 hA').1)) fun T hT ↦ ?_
  · rw [mem_powerset] at hT
    have hTS : T ⊆ S := hT.trans (filter_subset _ _)
    refine mem_filter.2 ⟨mem_powerset.2 (union_subset hTS (image_subset_iff.2 fun x hx ↦
      (mem_apply_iff hσ x).2 (hTS hx))), fun x ↦ ?_⟩
    simp only [mem_union, mem_image]
    constructor
    · rintro (h | ⟨y, hy, e⟩)
      · exact Or.inr ⟨σ x, h, hσσ x⟩
      · exact Or.inl (σ.injective e ▸ hy)
    · rintro (h | ⟨y, hy, rfl⟩)
      · exact Or.inr ⟨x, h, rfl⟩
      · exact Or.inl (by rwa [hσσ])
  · rw [mem_powerset]
    exact filter_subset_filter _ (mem_powerset.1 (mem_filter.1 hA').1)
  · rw [mem_powerset] at hT
    rw [hA hT, hsdiff T hT]

/-- A matching of `S` with a stable subset `A` splits into a matching of `A` and one of the
rest. -/
private lemma exists_split_matching {S A : Finset ι} {σ : Perm ι} (hσ : σ ∈ 𝔐[S]) (hAS : A ⊆ S)
    (hA : ∀ x, σ x ∈ A ↔ x ∈ A) :
    ∃ τ : Perm ι × Perm ι, τ ∈ 𝔐[A] ×ˢ 𝔐[S \ A] ∧ (∀ y ∈ A, τ.1 y = σ y) ∧
      (∀ y ∈ S \ A, τ.2 y = σ y) ∧ τ.1 * τ.2 = σ := by
  have hm := hσ
  rw [mem_filter] at hm
  obtain ⟨-, hσσ, hfix⟩ := hm
  have hfix' (y : ι) (hy : y ∈ S) : σ y ≠ y := fun e ↦ (hfix y).1 e hy
  obtain ⟨τ₁, h₁, e₁⟩ := exists_restrict hσσ hA fun y hy ↦ hfix' y (hAS hy)
  have hA' (y : ι) : σ y ∈ S \ A ↔ y ∈ S \ A := by
    rw [mem_sdiff, mem_sdiff, mem_apply_iff hσ, hA]
  obtain ⟨τ₂, h₂, e₂⟩ := exists_restrict hσσ hA' fun y hy ↦ hfix' y (mem_sdiff.1 hy).1
  refine ⟨(τ₁, τ₂), mem_product.2 ⟨h₁, h₂⟩, fun y hy ↦ by rw [e₁, ite_eq_left hy],
    fun y hy ↦ by rw [e₂, ite_eq_left hy], Perm.ext fun y ↦ ?_⟩
  rw [mul_apply, e₂]
  by_cases hy : y ∈ S \ A
  · rw [ite_eq_left hy, e₁, ite_eq_right (mem_sdiff.1 ((hA' y).2 hy)).2]
  · rw [ite_eq_right hy, e₁]
    split_ifs with h
    · rfl
    · exact ((hfix y).2 fun hyS ↦ hy (mem_sdiff.2 ⟨hyS, h⟩)).symm

/-- The product of matchings of disjoint sets acts by either factor. -/
private lemma mul_matching_apply {S A : Finset ι} {σ τ : Perm ι} (hσ : σ ∈ 𝔐[A])
    (hτ : τ ∈ 𝔐[S \ A]) (z : ι) : (σ * τ) z = if z ∈ A then σ z else τ z := by
  have h₁ := mem_filter.1 hσ
  have h₂ := mem_filter.1 hτ
  rw [mul_apply]
  split_ifs with hz
  · rw [(h₂.2.2 z).2 fun h ↦ (mem_sdiff.1 h).2 hz]
  · refine (h₁.2.2 _).2 fun h ↦ hz ?_
    by_cases hzS : z ∈ S \ A
    · exact absurd h (mem_sdiff.1 ((mem_apply_iff hτ z).2 hzS)).2
    · rwa [(h₂.2.2 z).2 hzS] at h

/-- The product of matchings of `A` and of the rest is a matching for which `A` is stable. -/
private lemma mul_matching_mem {S A : Finset ι} {σ τ : Perm ι} (hAS : A ⊆ S) (hσ : σ ∈ 𝔐[A])
    (hτ : τ ∈ 𝔐[S \ A]) : σ * τ ∈ 𝔐[S] ∧ ∀ z, (σ * τ) z ∈ A ↔ z ∈ A := by
  have h₁ := mem_filter.1 hσ
  have h₂ := mem_filter.1 hτ
  have hj := mul_matching_apply hσ hτ
  have hstable (z : ι) : (σ * τ) z ∈ A ↔ z ∈ A := by
    rw [hj]
    split_ifs with hz
    · simp [hz, mem_apply_iff hσ]
    · by_cases hzS : z ∈ S \ A
      · simp [hz, (mem_sdiff.1 ((mem_apply_iff hτ z).2 hzS)).2]
      · rw [(h₂.2.2 z).2 hzS]
  refine ⟨mem_filter.2 ⟨mem_univ _, fun z ↦ ?_, fun z ↦ ?_⟩, hstable⟩
  · by_cases hz : z ∈ A
    · rw [hj z, ite_eq_left hz, hj, ite_eq_left ((mem_apply_iff hσ z).2 hz), h₁.2.1]
    · have h : τ z ∉ A := by
        have := (hstable z).not.2 hz
        rwa [hj, ite_eq_right hz] at this
      rw [hj z, ite_eq_right hz, hj, ite_eq_right h, h₂.2.1]
  · rw [hj]
    split_ifs with hz
    · rw [h₁.2.2]
      simp [hz, hAS hz]
    · rw [h₂.2.2]
      simp [hz]

/-- A matching of `S` with a stable subset `A` is a matching of `A` and one of the rest. -/
private lemma sum_matchings_sigma {M : Type*} [CommSemiring M] (S : Finset ι)
    (f g : Finset ι → Perm ι → M) (hf : ∀ A σ τ, (∀ x ∈ A, σ x = τ x) → f A σ = f A τ)
    (hg : ∀ A σ τ, (∀ x ∈ A, σ x = τ x) → g A σ = g A τ) :
    ∑ x ∈ 𝔐[S].sigma fun σ ↦ {A ∈ S.powerset | ∀ x, σ x ∈ A ↔ x ∈ A},
        f x.2 x.1 * g (S \ x.2) x.1 =
      ∑ y ∈ S.powerset.sigma fun A ↦ 𝔐[A] ×ˢ 𝔐[S \ A], f y.1 y.2.1 * g (S \ y.1) y.2.2 := by
  have hsplit (x : Σ _ : Perm ι, Finset ι)
      (hx : x ∈ 𝔐[S].sigma fun σ ↦ {A ∈ S.powerset | ∀ x, σ x ∈ A ↔ x ∈ A}) :
      ∃ τ : Perm ι × Perm ι, τ ∈ 𝔐[x.2] ×ˢ 𝔐[S \ x.2] ∧
        (∀ y ∈ x.2, τ.1 y = x.1 y) ∧ (∀ y ∈ S \ x.2, τ.2 y = x.1 y) ∧ τ.1 * τ.2 = x.1 := by
    rw [mem_sigma] at hx
    have h := mem_filter.1 hx.2
    exact exists_split_matching hx.1 (mem_powerset.1 h.1) h.2
  choose τ hτ h₁ h₂ hmul using hsplit
  have hjoin (y : Σ _ : Finset ι, Perm ι × Perm ι)
      (hy : y ∈ S.powerset.sigma fun A ↦ 𝔐[A] ×ˢ 𝔐[S \ A]) (z : ι) :
      (y.2.1 * y.2.2) z = if z ∈ y.1 then y.2.1 z else y.2.2 z := by
    rw [mem_sigma, mem_product] at hy
    exact mul_matching_apply hy.2.1 hy.2.2 z
  have hmem (y : Σ _ : Finset ι, Perm ι × Perm ι)
      (hy : y ∈ S.powerset.sigma fun A ↦ 𝔐[A] ×ˢ 𝔐[S \ A]) :
      (⟨y.2.1 * y.2.2, y.1⟩ : Σ _ : Perm ι, Finset ι) ∈
        𝔐[S].sigma fun σ ↦ {A ∈ S.powerset | ∀ x, σ x ∈ A ↔ x ∈ A} := by
    rw [mem_sigma, mem_product, mem_powerset] at hy
    have h := mul_matching_mem hy.1 hy.2.1 hy.2.2
    exact mem_sigma.2 ⟨h.1, mem_filter.2 ⟨mem_powerset.2 hy.1, h.2⟩⟩
  refine sum_bij' (fun x hx ↦ ⟨x.2, τ x hx⟩) (fun y _ ↦ ⟨y.2.1 * y.2.2, y.1⟩)
    (fun x hx ↦ ?_) hmem (fun x hx ↦ ?_) (fun y hy ↦ ?_) fun x hx ↦ ?_
  · refine mem_sigma.2 ⟨?_, hτ x hx⟩
    exact (mem_filter.1 (mem_sigma.1 hx).2).1
  · exact Sigma.ext (hmul x hx) HEq.rfl
  · have h := hmem y hy
    have hj := hjoin y hy
    have hy' := mem_product.1 (mem_sigma.1 hy).2
    refine Sigma.ext rfl (heq_of_eq (Prod.ext (Perm.ext fun z ↦ ?_) (Perm.ext fun z ↦ ?_)))
    · by_cases hz : z ∈ y.1
      · rw [h₁ _ h z hz, hj, ite_eq_left hz]
      · rw [((mem_filter.1 (mem_product.1 (hτ _ h)).1).2.2 z).2 hz,
          ((mem_filter.1 hy'.1).2.2 z).2 hz]
    · by_cases hz : z ∈ S \ y.1
      · rw [h₂ _ h z hz, hj, ite_eq_right (mem_sdiff.1 hz).2]
      · rw [((mem_filter.1 (mem_product.1 (hτ _ h)).2).2.2 z).2 hz,
          ((mem_filter.1 hy'.2).2.2 z).2 hz]
  · change f x.2 x.1 * g (S \ x.2) x.1 = f x.2 (τ x hx).1 * g (S \ x.2) (τ x hx).2
    rw [hf _ _ _ (h₁ x hx), hg _ _ _ (h₂ x hx)]

/-- **The splitting formula for matching sums.** The sum over the matchings of `S` of the products
of `a x (σ x) + b x (σ x)` over the pairs is the sum over the subsets `A` of `S` of the product of
the matching sum of `a` on `A` and that of `b` on the rest. -/
theorem sum_matchings_prod_add [LinearOrder ι] {M : Type*} [CommSemiring M] (a b : ι → ι → M)
    (S : Finset ι) :
    ∑ σ ∈ 𝔐[S], ∏ x ∈ S with x < σ x, (a x (σ x) + b x (σ x)) =
      ∑ A ∈ S.powerset, (∑ σ ∈ 𝔐[A], ∏ x ∈ A with x < σ x, a x (σ x)) *
        ∑ σ ∈ 𝔐[S \ A], ∏ x ∈ S \ A with x < σ x, b x (σ x) := by
  have hstable (σ : Perm ι) (hσ : σ ∈ 𝔐[S]) :
      ∏ x ∈ S with x < σ x, (a x (σ x) + b x (σ x)) =
        ∑ A ∈ {A ∈ S.powerset | ∀ x, σ x ∈ A ↔ x ∈ A},
          (∏ x ∈ A with x < σ x, a x (σ x)) * ∏ x ∈ S \ A with x < σ x, b x (σ x) :=
    prod_filter_lt_add hσ a b
  rw [sum_congr rfl hstable]
  simp_rw [sum_mul_sum, ← sum_product']
  rw [sum_sigma', sum_sigma']
  refine sum_matchings_sigma S (fun A σ ↦ ∏ x ∈ A with x < σ x, a x (σ x))
    (fun A σ ↦ ∏ x ∈ A with x < σ x, b x (σ x)) (fun A σ τ h ↦ ?_) fun A σ τ h ↦ ?_ <;>
  · exact prod_congr (filter_congr fun x hx ↦ by rw [h x hx]) fun x hx ↦ by
      rw [h x (mem_filter.1 hx).1]

end Equiv.Perm

namespace Matrix

/-- Matrices over a ring of characteristic two have `M - N = M + N`, also over an empty index
type, where the matrix ring itself has no characteristic. -/
theorem sub_eq_add_of_charTwo {m n S : Type*} [Ring S] [CharP S 2] (M N : Matrix m n S) :
    M - N = M + N :=
  Matrix.ext fun _ _ ↦ CharTwo.sub_eq_add _ _

/-- **The determinant of a symmetric matrix with zero diagonal in characteristic two** is the sum
over the perfect matchings of the index type. -/
theorem det_eq_sum_matchings [CharP R 2] (M : Matrix ι ι R) (hM : M.IsSymm)
    (hdiag : ∀ x, M x x = 0) :
    M.det = ∑ σ ∈ 𝔐[univ], ∏ x, M (σ x) x := by
  have h1 : M.det = ∑ σ : Perm ι, ∏ x, M (σ x) x := by
    rw [det_apply']
    refine sum_congr rfl fun σ _ ↦ ?_
    rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h, CharTwo.neg_eq]
  have hinv (σ : Perm ι) : ∏ x, M (σ⁻¹ x) x = ∏ x, M (σ x) x := by
    refine Fintype.prod_equiv σ⁻¹ _ _ fun x ↦ ?_
    rw [← hM.apply]
    simp
  have h2 : ∑ σ : Perm ι with ¬∀ x, σ (σ x) = x, ∏ x, M (σ x) x = 0 := by
    refine sum_involution (fun σ _ ↦ σ⁻¹) (fun σ _ ↦ by rw [hinv, CharTwo.add_self_eq_zero])
      (fun σ hσ _ e ↦ (mem_filter.1 hσ).2 fun x ↦ ?_) (fun σ hσ ↦ ?_) fun σ _ ↦ inv_inv σ
    · conv_lhs => arg 1; rw [← e]
      simp
    · rw [mem_filter] at hσ ⊢
      refine ⟨mem_univ _, fun h ↦ hσ.2 fun x ↦ ?_⟩
      have := h (σ (σ x))
      simp only [Perm.inv_def, symm_apply_apply] at this
      rw [← this]
  rw [h1, ← sum_filter_add_sum_filter_not univ fun σ : Perm ι ↦ ∀ x, σ (σ x) = x, h2,
    add_zero]
  refine (sum_subset (fun σ hσ ↦ ?_) fun σ hσ hn ↦ ?_).symm
  · rw [mem_filter] at hσ ⊢
    exact ⟨hσ.1, hσ.2.1⟩
  · rw [mem_filter] at hσ hn
    obtain ⟨x, hx⟩ : ∃ x, σ x = x := by
      by_contra! h
      exact hn ⟨mem_univ _, hσ.2, fun x ↦ by simp [h x]⟩
    exact prod_eq_zero (mem_univ x) (by rw [hx, hdiag])

end Matrix
