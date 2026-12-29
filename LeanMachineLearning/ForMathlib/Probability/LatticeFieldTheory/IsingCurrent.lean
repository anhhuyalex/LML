/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.OddDegreeReachable
import LeanMachineLearning.ForMathlib.Data.Finset.EraseParity
import LeanMachineLearning.ForMathlib.Probability.Gibbs.RandomCurrent
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Sources and connectivity of Ising random currents

The Ising model on a finite set `V` of sites with pair interactions and fields is an instance of the
random current representation: add a *ghost* site `none` to `V`, so that a field at `x` is the
interaction of the edge `s(some x, none)`. The character of an edge is the product of the spins at
its ends, the ghost spin being `1`.

The source of a current is then described by the parities of the degrees, and a current `N` has a
sub-current with sources `{u, v}` if and only if `u` and `v` are connected by edges `e` with
`N e ≠ 0`.

## Main results

* `Ising.prod_spinCharacter_pow_eq_iff`: the source of a current and the parity of its degrees.
* `Ising.exists_le_prod_spinCharacter_eq_iff_reachable`: sub-currents and connectivity.

## References

* M. Aizenman, *Geometric analysis of `φ⁴` fields and Ising models*, Comm. Math. Phys. 86 (1982),
  1–48.
* H. Duminil-Copin, V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
  percolation and the Ising model*, Comm. Math. Phys. 343 (2016), 725–745, Section 2.3.
-/

public section

open Finset SimpleGraph

namespace Ising

variable {V : Type*} [Finite V] [DecidableEq V]

/-- The spin at a site of `V` or at the ghost site, as a character of the configurations. -/
local notation "χ₁ " x:max =>
  Option.elim x (1 : (V → ℤˣ) →* ℤˣ) (Pi.evalMonoidHom fun _ : V ↦ ℤˣ)

/-- The degree of the site `x` in the current `k` on the edges `F`. -/
local notation "deg[" k ", " x "]" =>
  (Finset.sum (Finset.filter (fun e ↦ Membership.mem (Subtype.val e) x) Finset.univ) k)

variable {F : Finset (Sym2 (Option V))}

omit [Finite V] in
/-- Flipping the spin at `x` multiplies the character of a non-diagonal edge by `-1` exactly when
the edge contains `x`. -/
private lemma lift_spinCharacter_mulSingle {e : Sym2 (Option V)} (he : ¬e.IsDiag) (x : V) :
    Sym2.lift ⟨fun a b ↦ (χ₁ a) * χ₁ b, fun _ _ ↦ mul_comm _ _⟩ e (Pi.mulSingle x (-1)) =
      if some x ∈ e then -1 else 1 := by
  have h1 (a : Option V) : (χ₁ a) (Pi.mulSingle x (-1)) = if a = some x then -1 else 1 := by
    cases a with
    | none => simp
    | some y => simp [Pi.mulSingle_apply]
  induction e using Sym2.ind with
  | _ a b =>
    rw [Sym2.mk_isDiag_iff] at he
    rw [Sym2.lift_mk]
    dsimp only
    rw [mul_apply, h1, h1]
    simp only [Sym2.mem_iff, eq_comm (a := some x)]
    by_cases ha : a = some x
    · have hb : b ≠ some x := fun hb ↦ he (ha.trans hb.symm)
      simp [ha, hb]
    · simp [ha]

/-- The sum of the degrees is even. -/
private lemma even_sum_degree (hF : ∀ e ∈ F, ¬e.IsDiag) (k : F → ℕ) :
    Even (∑ᶠ x : Option V, deg[k, x]) := by
  have := Fintype.ofFinite V
  rw [finsum_eq_sum_of_fintype]
  simp_rw [sum_filter]
  rw [sum_comm]
  refine even_sum _ fun e _ ↦ ?_
  rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]
  have : ({x | x ∈ (e.val : Sym2 (Option V))} : Finset (Option V)) = e.val.toFinset := by
    ext x
    simp
  rw [this, Sym2.card_toFinset_of_not_isDiag _ (hF _ e.property)]
  exact (even_two).mul_right _

/-- **The source of a current** is `{u, v}` if and only if `u` and `v` are the sites of odd
degree. -/
theorem prod_spinCharacter_pow_eq_iff (hF : ∀ e ∈ F, ¬e.IsDiag) (k : F → ℕ) {u v : Option V}
    (huv : u ≠ v) :
    ∏ e, Sym2.lift ⟨fun a b ↦ (χ₁ a) * χ₁ b, fun _ _ ↦ mul_comm _ _⟩ e.val ^ k e =
        (χ₁ u) * χ₁ v ↔
      ∀ x, Odd (deg[k, x]) ↔ x = u ∨ x = v := by
  have := Fintype.ofFinite V
  set A : Finset (Option V) := {x | Odd (deg[k, x])} with hA
  have hsrc (x : V) :
      (∏ e, Sym2.lift ⟨fun a b ↦ (χ₁ a) * χ₁ b, fun _ _ ↦ mul_comm _ _⟩ e.val ^ k e)
        (Pi.mulSingle x (-1)) = (-1) ^ deg[k, some x] := by
    rw [prod_apply, ← prod_pow_eq_pow_sum, prod_filter]
    refine prod_congr rfl fun e _ ↦ ?_
    rw [pow_apply, lift_spinCharacter_mulSingle (hF _ e.property)]
    split_ifs <;> simp
  have htgt (x : V) : ((χ₁ u) * χ₁ v) (Pi.mulSingle x (-1)) =
      if some x = u ∨ some x = v then -1 else 1 := by
    have := lift_spinCharacter_mulSingle (e := s(u, v)) (by simpa using huv) x
    simpa [Sym2.mem_iff] using this
  have hsign (n : ℕ) (P : Prop) [Decidable P] :
      (-1 : ℤˣ) ^ n = (if P then -1 else 1) ↔ (Odd n ↔ P) := by
    rcases n.even_or_odd with h | h
    · rw [h.neg_one_pow]
      simp [Nat.not_odd_iff_even.2 h, show (1 : ℤˣ) ≠ -1 by decide]
    · rw [h.neg_one_pow]
      simp [h, show (-1 : ℤˣ) ≠ 1 by decide]
  constructor
  swap
  · refine fun h ↦ MonoidHom.functions_ext _ _ _ fun x z ↦ ?_
    rcases Int.units_eq_one_or z with rfl | rfl
    · simp
    rw [hsrc, htgt, hsign]
    exact h _
  intro h
  have hsome (x : V) : Odd (deg[k, some x]) ↔ some x = u ∨ some x = v := by
    rw [← hsign, ← hsrc, h, htgt]
  have hcard : Even #A := (even_sum_iff_even_card_odd _).1
    (finsum_eq_sum_of_fintype (M := ℕ) (fun x : Option V ↦ deg[k, x]) ▸ even_sum_degree hF k)
  have huvcard : #({u, v} : Finset (Option V)) = 2 := card_pair huv
  suffices A = {u, v} by
    intro x
    have hx := Finset.ext_iff.1 this x
    rwa [hA, mem_filter_univ, mem_insert, mem_singleton] at hx
  have hsame : A.erase none = ({u, v} : Finset (Option V)).erase none := by
    ext (_ | x)
    · simp
    · rw [mem_erase, mem_erase, hA, mem_filter_univ, mem_insert, mem_singleton, hsome]
  exact eq_of_erase_eq_of_even_card_iff hsame (iff_of_true hcard (huvcard ▸ even_two))

/-- **Sub-currents and connectivity**: a current `N` has a sub-current with sources `{u, v}` if and
only if `u` and `v` are connected by the edges on which `N` is positive. -/
theorem exists_le_prod_spinCharacter_eq_iff_reachable (hF : ∀ e ∈ F, ¬e.IsDiag) (N : F → ℕ)
    {u v : Option V} (huv : u ≠ v) :
    (∃ k ≤ N, ∏ e, Sym2.lift ⟨fun a b ↦ (χ₁ a) * χ₁ b, fun _ _ ↦ mul_comm _ _⟩ e.val ^ k e =
        (χ₁ u) * χ₁ v) ↔
      (fromEdgeSet (((univ.filter fun e : F ↦ N e ≠ 0).image Subtype.val : Finset _) :
        Set (Sym2 (Option V)))).Reachable u v := by
  set S : Finset (Sym2 (Option V)) := (univ.filter fun e : F ↦ N e ≠ 0).image Subtype.val with hS
  have hSF : ∀ e ∈ S, ¬e.IsDiag := fun e he ↦ by
    obtain ⟨f, -, rfl⟩ := mem_image.1 he
    exact hF _ f.property
  have hdeg (k : F → ℕ) (s : Finset F) (hk : ∀ e, Odd (k e) ↔ e ∈ s) (x : Option V) :
      Odd (deg[k, x]) ↔ Odd #{e ∈ s.image Subtype.val | x ∈ e} := by
    rw [filter_image, card_image_of_injective _ Subtype.val_injective,
      odd_sum_iff_odd_card_odd, filter_filter]
    refine iff_of_eq (congrArg (fun t ↦ Odd (card t)) (Finset.ext fun e ↦ ?_))
    simp only [mem_filter, mem_univ, true_and, hk, and_comm]
  rw [← exists_subset_odd_card_filter_iff_reachable hSF huv]
  simp_rw [prod_spinCharacter_pow_eq_iff hF _ huv]
  constructor
  · rintro ⟨k, hk, hodd⟩
    refine ⟨({e | Odd (k e)} : Finset F).image Subtype.val, image_subset_image fun e he ↦ ?_,
      fun x ↦ (hdeg k _ (fun e ↦ by simp) x).symm.trans (hodd x)⟩
    rw [mem_filter_univ] at he ⊢
    exact (he.pos.trans_le (hk e)).ne'
  · rintro ⟨s, hsS, hodd⟩
    set t : Finset F := {e | e.val ∈ s} with ht
    have himg : t.image Subtype.val = s := by
      ext e
      simp only [ht, mem_image, mem_filter_univ]
      refine ⟨fun ⟨f, hf, hfe⟩ ↦ hfe ▸ hf, fun he ↦ ?_⟩
      obtain ⟨f, -, rfl⟩ := mem_image.1 (hsS he)
      exact ⟨f, he, rfl⟩
    have hk (e : F) : Odd (if e ∈ t then 1 else 0 : ℕ) ↔ e ∈ t := by
      split_ifs with h <;> simp [h]
    refine ⟨fun e ↦ if e ∈ t then 1 else 0, fun e ↦ ?_, fun x ↦ ?_⟩
    · dsimp only
      split_ifs with he
      swap
      · exact Nat.zero_le _
      rw [ht, mem_filter_univ] at he
      obtain ⟨f, hf, hfe⟩ := mem_image.1 (hsS he)
      rw [Subtype.val_injective hfe, mem_filter_univ] at hf
      exact Nat.one_le_iff_ne_zero.2 hf
    rw [hdeg _ t hk, himg]
    exact hodd x

end Ising
