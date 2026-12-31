/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Order.Partition.PairingCardinality
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Aesop
public import LeanMachineLearning.ForMathlib.Order.Partition.Pairing

/-!
# Weighted Wick sums as finite pairing algebra

These definitions, recursions, and relabelling identities are purely algebraic. The kernel takes
values in a field; the recursion needs `2 ≠ 0`, because a block weight averages the two
orientations. The Gaussian moment theorems that use them are in
`ForMathlib/Probability/Distributions/Gaussian/Moments/WickFormula.lean`.
-/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace Finpartition

variable {ι K : Type*} [DecidableEq ι] [Field K]

/-- The canonical weight of an unordered two-element block for a covariance kernel.  Averaging the
two orientations avoids choosing an order on the index type. -/
def pairWeight (C : ι → ι → K) (B : Finset ι) : K :=
  (∑ i ∈ B, ∑ j ∈ B.erase i, C i j) / 2

/-- The defining formula of `pairWeight`, for rewriting. -/
theorem pairWeight_def (C : ι → ι → K) (B : Finset ι) :
    pairWeight C B =
      (∑ i ∈ B, ∑ j ∈ B.erase i, C i j) / 2 := rfl

/-- The Wick sum of a covariance kernel over all pairings of `s`. -/
def wick (C : ι → ι → K) (s : Finset ι) : K :=
  pairingSum (pairWeight C) s

/-- The defining formula of `wick`, for rewriting. -/
theorem wick_def (C : ι → ι → K) (s : Finset ι) :
    wick C s =
      pairingSum (pairWeight C) s := rfl

/-- A Wick sum on an odd-cardinality set vanishes.

Informal proof: `Pairing.isEmpty_of_odd_card` says the indexing type of the sum is
empty, so the finite sum is zero. -/
theorem wick_eq_zero_of_odd_card (C : ι → ι → K) (s : Finset ι) (hs : Odd s.card) :
    wick C s = 0 := by
  have h : IsEmpty (Pairing s) := Pairing.isEmpty_of_odd_card hs
  simp only [wick_def, pairingSum_def]
  apply Fintype.sum_empty

/-- The canonical block weight of a two-element set is the covariance of its elements.

The two orientations have the same weight because `C` is symmetric. -/
theorem pairWeight_pair [NeZero (2 : K)] (C : ι → ι → K) (hC : ∀ i j, C i j = C j i) {a b : ι}
    (hab : a ≠ b) : pairWeight C {a, b} = C a b := by
  have h {c d : ι} (hcd : c ≠ d) : ({c, d} : Finset ι).erase c = {d} :=
    Finset.erase_insert (by simpa using hcd)
  simp only [pairWeight_def, Finset.sum_pair hab, h hab, Finset.sum_singleton]
  rw [Finset.pair_comm, h hab.symm, Finset.sum_singleton, hC b a]
  exact (congrArg (· / 2) (two_mul _).symm).trans (mul_div_cancel_left₀ _ two_ne_zero)

/-- The blocks of a pairing of a `2m`-element set can be written as `m` labelled pairs of distinct
elements: for every symmetric kernel `C`, the product of `C` over the labelled pairs is the product
of the block weights `pairWeight C`. -/
theorem exists_labels_prod_pairWeight [NeZero (2 : K)] {s : Finset ι} {m : ℕ} (P : Pairing s)
    (hs : s.card = 2 * m) :
    ∃ u v : Fin m → ι, (∀ j, u j ≠ v j) ∧ ∀ C : ι → ι → K, (∀ i j, C i j = C j i) →
      ∏ j : Fin m, C (u j) (v j) = P.val.blockProduct (pairWeight C) := by
  have hparts : P.val.parts.card = m := P.card_parts_of_card_eq hs
  let e : Fin m ≃ P.val.parts := Fintype.equivOfCardEq (by simp [hparts])
  choose u v huv hB using fun j : Fin m =>
    Finset.card_eq_two.mp (P.property (e j).val (e j).property)
  refine ⟨u, v, huv, fun C hC => ?_⟩
  calc
    _ = ∏ j : Fin m, pairWeight C (e j).val := by
      apply Finset.prod_congr rfl
      intro j _
      rw [hB, pairWeight_pair C hC (huv j)]
    _ = _ := P.prod_equiv_eq_blockProduct e (pairWeight C)

/-- Two pairings of a `2m`-element set, read together, are a family of `m + m` labelled pairs of
distinct elements: for every symmetric kernel `C`, the product of `C` over the labelled pairs is
the product of the block products of the two pairings. This lets a statement about one family of
rectangles serve for any pair of pairings. -/
theorem exists_labels_prod_pairWeight_mul [NeZero (2 : K)] {s : Finset ι} {m : ℕ} (P P' : Pairing s)
    (hs : s.card = 2 * m) :
    ∃ u v : Fin (m + m) → ι, (∀ j, u j ≠ v j) ∧ ∀ C : ι → ι → K, (∀ i j, C i j = C j i) →
      ∏ j : Fin (m + m), C (u j) (v j) =
        P.val.blockProduct (pairWeight C) * P'.val.blockProduct (pairWeight C) := by
  obtain ⟨u₁, v₁, h₁, e₁⟩ := exists_labels_prod_pairWeight (K := K) P hs
  obtain ⟨u₂, v₂, h₂, e₂⟩ := exists_labels_prod_pairWeight (K := K) P' hs
  refine ⟨Fin.append u₁ u₂, Fin.append v₁ v₂, fun j => ?_, fun C hC => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left, Fin.append_left]
      exact h₁ i
    · rw [Fin.append_right, Fin.append_right]
      exact h₂ i
  · rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [e₁ C hC, e₂ C hC]

/-- Pairing recurrence obtained by choosing the partner of a distinguished element.

Informal proof:
For a non-empty set `s` containing a distinguished element `a`, any perfect matching (pairing)
of `s` must pair `a` with a unique partner `b ∈ s \ {a}`. Thus, the set of pairings of `s` is
partitioned by the choice of `b`. For a fixed `b`, the remaining pairings are exactly the pairings
of `s \ {a, b}`. Since the weight of a pairing is the product of covariances and the covariance
`C(a, b)` is symmetric (by `hC`), we can factor out `C a b` and sum over all choices of `b`.
This yields the recurrence relation.
This is the standard recursive proof of Isserlis' theorem.
(Source: Wick's Theorem, nLab) -/
theorem wick_erase [NeZero (2 : K)] (C : ι → ι → K) (hC : ∀ i j, C i j = C j i)
    (s : Finset ι) {a : ι} (ha : a ∈ s) :
    wick C s = ∑ b ∈ s.erase a, C a b * wick C ((s.erase a).erase b) := by
  simp only [wick_def]
  rw [pairingSum_erase (pairWeight C) s ha]
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.mem_erase] at hb
  have h_pair := pairWeight_pair C hC hb.1.symm
  rw [h_pair]

/-- The Wick sum on the empty set is the empty product, hence one. -/
theorem wick_empty (C : ι → ι → K) : wick C (∅ : Finset ι) = 1 :=
  pairingSum_empty _

/-- The Wick sum on two distinct positions is their covariance. -/
theorem wick_pair [NeZero (2 : K)] (C : ι → ι → K) (hC : ∀ i j, C i j = C j i)
    {a b : ι} (hab : a ≠ b) : wick C ({a, b} : Finset ι) = C a b := by
  rw [wick_erase C hC ({a, b} : Finset ι) (Finset.mem_insert_self a {b})]
  simp [hab, wick_empty]

/-- The fourth-order Wick sum is the sum of its three pairings. -/
theorem wick_four [NeZero (2 : K)] (C : ι → ι → K) (hC : ∀ i j, C i j = C j i)
    {a b c d : ι} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    wick C ({a, b, c, d} : Finset ι) =
      C a b * C c d + C a c * C b d + C a d * C b c := by
  have hea : ({a, b, c, d} : Finset ι).erase a = {b, c, d} := by
    ext x
    simp [eq_comm, hab, hac, had]
  have heb : ({b, c, d} : Finset ι).erase b = {c, d} := by
    ext x
    simp [eq_comm, hbc, hbd]
  have hec : ({b, c, d} : Finset ι).erase c = {b, d} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have hed : ({b, c, d} : Finset ι).erase d = {b, c} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    aesop
  rw [wick_erase C hC ({a, b, c, d} : Finset ι) (Finset.mem_insert_self a _), hea]
  rw [Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_insert (by simp [hcd]),
    Finset.sum_singleton]
  rw [heb, hec, hed]
  rw [wick_pair C hC hcd, wick_pair C hC hbd, wick_pair C hC hbc]
  ring

/-! ### Transporting Wick sums along injective maps -/

/-- The weight of the image of a block under an injective relabelling is the weight of the block for
the pulled-back kernel. -/
theorem pairWeight_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) (C : β → β → K) (B : Finset α) :
    pairWeight C (B.map e) = pairWeight (fun a b : α ↦ C (e a) (e b)) B := by
  simp only [pairWeight_def, Finset.sum_map, ← Finset.map_erase]

/-- Transport a Wick sum and its covariance kernel along an injective map. -/
theorem wick_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) (C : β → β → K) (s : Finset α) :
    wick (fun a b : α ↦ C (e a) (e b)) s = wick C (s.map e) := by
  simp only [wick_def, pairingSum_map, pairWeight_map]

/-- Wick sums over finite universal sets are invariant under an equivalence of positions. -/
theorem wick_univ_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (C : β → β → K) :
    wick (fun a b : α ↦ C (e a) (e b)) (Finset.univ : Finset α) =
      wick C (Finset.univ : Finset β) := by
  rw [← Finset.map_univ_equiv e]
  exact wick_map e.toEmbedding C _

/-- The block weight is linear in the kernel: scaling a kernel by a constant scales every block
weight. -/
theorem pairWeight_const_mul (c : K) (C : ι → ι → K) :
    pairWeight (fun a b => c * C a b) = fun B => c * pairWeight C B := by
  funext B
  simp only [pairWeight_def]
  simp only [← Finset.mul_sum]
  ring

/-- The block product of a constant multiple of a block weight is the constant to the number
of blocks times the block product. -/
theorem blockProduct_const_mul {R : Type*} [CommMonoid R] {s : Finset ι} (P : Finpartition s)
    (c : R) (f : Finset ι → R) :
    P.blockProduct (fun B => c * f B) = c ^ P.parts.card * P.blockProduct f := by
  simp only [blockProduct_def]
  rw [Finset.prod_mul_distrib, Finset.prod_const]

/-- The cumulant transform of a Wick sum vanishes in every order other than two: the Wick sum is the
partition transform of the block weight that is zero off the two-element blocks
(`partitionTransform_ite_card_eq_two`), and Möbius inversion recovers this weight. -/
theorem cumulantTransform_wick_eq_zero (C : ι → ι → K) {s : Finset ι} (hs : s.card ≠ 2) :
    cumulantTransform (wick C) s = 0 := by
  have h : partitionTransform (fun B ↦ if B.card = 2 then pairWeight C B else 0) = wick C :=
    funext (partitionTransform_ite_card_eq_two (pairWeight C))
  rw [← h, cumulantTransform_partitionTransform _ (by simp), ite_eq_right hs]

end Finpartition
