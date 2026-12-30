/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Combinatorics.ClusterDecomposition
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Cluster coefficients of a translation invariant Ising model are independent of the volume

Let `V` be a finite abelian group with generators `g i`, and give the bond `(x, x + g i)` the weight
`a i` when the set of occupied sites cuts it. If no nonzero `n : ι → ℤ` with `|n i| ≤ 2 m`
satisfies `∑ n i • g i = 0`, the `m`-th coefficient of the logarithmic derivative of the partition
polynomial, divided by the number of sites, is an explicit sum over subsets of the cube of side
`2 m - 1` in `ℤ^ι`. In particular it does not depend on `V`.

## Main results

* `Ising.coeff_logDeriv_cayley_eq`: the formula.
* `Ising.abs_coeff_logDeriv_sub_card_mul_le`: on any region, the coefficient is the volume times
  the same sum, up to a surface term.
-/

public section

open Finset PowerSeries

namespace Ising

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The cube `[-m, m]^ι`. -/
local notation "B " m:max => Fintype.piFinset fun _ : ι ↦ Icc (-((m : ℕ) : ℤ)) ((m : ℕ) : ℤ)

/-- The partition polynomial of the sites `W` with the set weight `w`. -/
local notation "E[" w ", " W "]" =>
  ∑ S ∈ Finset.powerset W, PowerSeries.monomial (Finset.card S) (w S)

/-- The `m`-th coefficient of the logarithmic derivative of the partition polynomial. -/
local notation "H[" w ", " m ", " W "]" =>
  coeff m (X * d⁄dX (E[w, W] : ℝ⟦X⟧) * (E[w, W] : ℝ⟦X⟧)⁻¹)

/-- The Möbius transform of a set function. -/
local notation "μ̂[" f ", " U "]" =>
  ∑ T ∈ Finset.powerset U, ((-1 : ℤ) ^ Finset.card (U \ T)) • f T

/-- The cut weight on the sites `ℤ^ι`, with the bonds based in the cube of side `2 m + 1`. -/
local notation "w∞[" a ", " m ", " S "]" => ∏ i, ∏ x ∈ B m,
  ite (x ∈ S ↔ x + Pi.single i 1 ∈ S) (1 : ℝ) (a i)

section Group

variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V] (g : ι → V) (a : ι → ℝ)

/-- The cut weight on the Cayley graph of `V`. -/
local notation "wV[" S "]" => ∏ i, ∏ x : V, ite (x ∈ S ↔ x + g i ∈ S) (1 : ℝ) (a i)

omit [DecidableEq ι] in
private lemma partition_constantCoeff (W : Finset V) :
    constantCoeff E[(fun S ↦ wV[S]), W] = 1 := by
  rw [map_sum, sum_eq_single ∅]
  · simp [← coeff_zero_eq_constantCoeff_apply]
  · intro S _ hS
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_monomial, ite_eq_right]
    simpa [eq_comm] using hS
  · simp

omit [DecidableEq ι] in
/-- The defining identity of the logarithmic derivative. -/
private lemma partition_mul_logDeriv (W : Finset V) :
    X * d⁄dX E[(fun S ↦ wV[S]), W] = E[(fun S ↦ wV[S]), W] *
      (X * d⁄dX E[(fun S ↦ wV[S]), W] * (E[(fun S ↦ wV[S]), W])⁻¹) := by
  rw [mul_left_comm, PowerSeries.mul_inv_cancel, mul_one]
  rw [partition_constantCoeff]
  exact one_ne_zero

omit [DecidableEq ι] in
/-- Translating a set does not change its cut weight. -/
private lemma cut_translate (y : V) (S : Finset V) : wV[S.image (· + y)] = wV[S] := by
  refine prod_congr rfl fun i _ ↦ ?_
  refine (Equiv.prod_comp (Equiv.addRight y) _).symm.trans (prod_congr rfl fun x _ ↦ ?_)
  have h (z : V) : z + y ∈ S.image (· + y) ↔ z ∈ S :=
    (add_left_injective y).mem_finset_image
  simp only [Equiv.coe_addRight, add_right_comm x y (g i), h]

omit [DecidableEq ι] in
/-- The weight factorizes over two sets without bonds between them. -/
private lemma cut_union {A C : Finset V} (hAC : Disjoint A C)
    (h : ∀ y ∈ A, ∀ z ∈ C, ∀ i, z ≠ y + g i ∧ y ≠ z + g i) {S T : Finset V} (hS : S ⊆ A)
    (hT : T ⊆ C) : wV[S ∪ T] = wV[S] * wV[T] := by
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun x _ ↦ ?_
  have hdis : ∀ z, z ∈ S → z ∉ T := fun z hz hz' ↦
    disjoint_left.1 hAC (hS hz) (hT hz')
  have h1 : x ∈ S → x + g i ∉ T := fun hx hx' ↦ (h x (hS hx) _ (hT hx') i).1 rfl
  have h2 : x + g i ∈ S → x ∉ T := fun hx hx' ↦ (h _ (hS hx) x (hT hx') i).2 rfl
  have h3 := hdis x
  have h4 := hdis (x + g i)
  simp only [mem_union]
  by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T <;> by_cases hyS : x + g i ∈ S <;>
    by_cases hyT : x + g i ∈ T <;> simp_all

omit [DecidableEq ι] [DecidableEq V] [Fintype V] in
/-- A walk of length `k` in the Cayley graph moves by a vector of size at most `k`. -/
private lemma exists_vector_of_walk {G : SimpleGraph V}
    (hG : ∀ y z, G.Adj y z → ∃ i, z = y + g i ∨ y = z + g i) {y z : V} (p : G.Walk y z) :
    ∃ n : ι → ℤ, (∀ i, |n i| ≤ p.length) ∧ z = y + ∑ i, n i • g i := by
  classical
  induction p with
  | nil => exact ⟨0, by simp, by simp⟩
  | @cons u v w huv p ih =>
    obtain ⟨n, hn, hw⟩ := ih
    obtain ⟨j, hj⟩ := hG _ _ huv
    obtain ⟨e, he, hv⟩ : ∃ e : ℤ, |e| ≤ 1 ∧ v = u + e • g j := by
      rcases hj with hj | hj
      · exact ⟨1, by simp, by simp [hj]⟩
      · exact ⟨-1, by simp, by rw [hj]; simp⟩
    have hsingle : ∑ i, (Pi.single j e : ι → ℤ) i • g i = e • g j := by
      rw [sum_eq_single j (fun i _ hi ↦ by simp [hi]) (by simp), Pi.single_eq_same]
    refine ⟨Pi.single j e + n, fun i ↦ ?_, ?_⟩
    · have h1 : |(Pi.single j e : ι → ℤ) i| ≤ 1 := by
        rcases eq_or_ne i j with rfl | hi
        · simpa using he
        · simp [hi]
      rw [Pi.add_apply, SimpleGraph.Walk.length_cons, Nat.cast_succ, add_comm (p.length : ℤ)]
      exact (abs_add_le _ _).trans (add_le_add h1 (hn i))
    · simp only [Pi.add_apply, add_smul, sum_add_distrib, hsingle]
      rw [hw, hv, add_assoc]

omit [Fintype V] in
/-- A set of at most `m` sites through the origin which leaves the image of the cube of radius
`m - 1` splits into two pieces without bonds between them. -/
private lemma exists_split {m : ℕ} {U : Finset V} (h0 : (0 : V) ∈ U) (hU : #U ≤ m)
    (hsub : ¬U ⊆ (B (m - 1)).image fun n ↦ ∑ i, n i • g i) :
    ∃ A C : Finset V, U = A ∪ C ∧ Disjoint A C ∧ A.Nonempty ∧ C.Nonempty ∧
      ∀ y ∈ A, ∀ z ∈ C, ∀ i, z ≠ y + g i ∧ y ≠ z + g i := by
  classical
  set G : SimpleGraph V := SimpleGraph.fromRel fun y z ↦ y ∈ U ∧ z ∈ U ∧ ∃ i, z = y + g i with hG
  have hadj (y z : V) (h : G.Adj y z) : ∃ i, z = y + g i ∨ y = z + g i := by
    rcases h.2 with ⟨-, -, i, hi⟩ | ⟨-, -, i, hi⟩
    exacts [⟨i, .inl hi⟩, ⟨i, .inr hi⟩]
  have hmem {y z : V} (p : G.Walk y z) (hy : y ∈ U) : ∀ x ∈ p.support, x ∈ U := by
    induction p with
    | nil => simpa using hy
    | cons huv p ih =>
      have hv := huv.2.elim (fun h ↦ h.2.1) fun h ↦ h.1
      simpa [hy] using ih hv
  refine ⟨U.filter (G.Reachable 0), U.filter fun y ↦ ¬G.Reachable 0 y,
    (filter_union_filter_not_eq _ U).symm, disjoint_filter_filter_not U U _,
    ⟨0, mem_filter.2 ⟨h0, .refl _⟩⟩, ?_, fun y hy z hz i ↦ ?_⟩
  · by_contra hC
    refine hsub fun y hy ↦ ?_
    have hr : G.Reachable 0 y := by
      by_contra hr
      exact hC ⟨y, mem_filter.2 ⟨hy, hr⟩⟩
    obtain ⟨p, hp⟩ := hr.exists_isPath
    have hlen : p.length < m := by
      have h1 : p.support.toFinset ⊆ U := fun x hx ↦ hmem p h0 x (List.mem_toFinset.1 hx)
      have h2 := card_le_card h1
      rw [List.toFinset_card_of_nodup hp.support_nodup, p.length_support] at h2
      lia
    obtain ⟨n, hn, hny⟩ := exists_vector_of_walk g hadj p
    refine mem_image.2 ⟨n, Fintype.mem_piFinset.2 fun i ↦ mem_Icc.2 (abs_le.1 ?_), ?_⟩
    · exact (hn i).trans (by lia)
    · rw [hny, zero_add]
  · obtain ⟨hyU, hyr⟩ := mem_filter.1 hy
    obtain ⟨hzU, hzr⟩ := mem_filter.1 hz
    have hne : y ≠ z := fun h ↦ hzr (h ▸ hyr)
    exact ⟨fun h ↦ hzr (hyr.trans (SimpleGraph.Adj.reachable ⟨hne, .inl ⟨hyU, hzU, i, h⟩⟩)),
      fun h ↦ hzr (hyr.trans (SimpleGraph.Adj.reachable ⟨hne, .inr ⟨hzU, hyU, i, h⟩⟩))⟩

/-- Only connected sets contribute, so a set through the origin with nonzero Möbius transform
lies in the image of the cube. -/
private lemma moebius_logDeriv_eq_zero {m : ℕ} {U : Finset V} (h0 : (0 : V) ∈ U)
    (hsub : ¬U ⊆ (B (m - 1)).image fun n ↦ ∑ i, n i • g i) :
    μ̂[fun W ↦ H[(fun S ↦ wV[S]), m, W], U] = 0 := by
  have hw0 : (fun S : Finset V ↦ wV[S]) ∅ = 1 := by simp
  rcases lt_or_ge m #U with hU | hU
  · exact moebius_coeff_eq_zero_of_lt_card hw0 (partition_mul_logDeriv g a) hU
  obtain ⟨A, C, rfl, hAC, hA, hC, h⟩ := exists_split g h0 hU hsub
  refine moebius_eq_zero_of_union hAC hA hC fun S hS T hT ↦ ?_
  rw [← map_add]
  exact congrArg (coeff m) (coeff_logDeriv_union hw0 (partition_mul_logDeriv g a)
    (hAC.mono hS hT) fun S' hS' T' hT' ↦
      cut_union g a hAC h (hS'.trans hS) (hT'.trans hT))

omit [DecidableEq ι] in
/-- The Möbius transform of the coefficient is translation invariant. -/
private lemma moebius_logDeriv_translate {m : ℕ} (y : V) (U : Finset V) :
    μ̂[fun W ↦ H[(fun S ↦ wV[S]), m, W], U.image (· + y)] =
      μ̂[fun W ↦ H[(fun S ↦ wV[S]), m, W], U] := by
  refine moebius_image (add_left_injective y).injOn fun S _ ↦ ?_
  have h : E[(fun S ↦ wV[S]), S.image (· + y)] = E[(fun S ↦ wV[S]), S] :=
    partition_image (add_left_injective y).injOn fun T _ ↦ cut_translate g a y T
  rw [h]

omit [DecidableEq ι] in
/-- The coefficient on the whole group is the number of sites times the sum of the Möbius
transforms of the sets through the origin, each divided by its size. -/
private lemma logDeriv_univ_eq_card_mul {m : ℕ} :
    H[(fun S ↦ wV[S]), m, univ] = (Fintype.card V : ℝ) *
      ∑ U with (0 : V) ∈ U, (μ̂[fun W ↦ H[(fun S ↦ wV[S]), m, W], U] : ℝ) / #U := by
  set f : Finset V → ℝ := fun U ↦ μ̂[fun W ↦ H[(fun S ↦ wV[S]), m, W], U] with hf
  have hf0 : f ∅ = 0 := by simp [hf, PowerSeries.coeff_mul]
  have htrans (y : V) (U : Finset V) : f (U.image (· + y)) = f U :=
    moebius_logDeriv_translate g a y U
  have hsplit (U : Finset V) : f U = ∑ x ∈ U, f U / #U := by
    rcases U.eq_empty_or_nonempty with rfl | hU
    · simp [hf0]
    · have : (#U : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hU.card_pos.ne'
      rw [sum_const, nsmul_eq_mul]
      field_simp
  have hshift (x : V) : ∑ U with x ∈ U, f U / #U = ∑ U with (0 : V) ∈ U, f U / #U := by
    have himg (y : V) (U : Finset V) : (U.image (· + y)).image (· + -y) = U := by
      have h : (· + -y) ∘ (· + y) = (id : V → V) := funext fun z ↦ by simp
      rw [image_image, h, image_id]
    refine (sum_nbij' (fun U ↦ U.image (· + x)) (fun U ↦ U.image (· + -x)) (fun U hU ↦ ?_)
      (fun U hU ↦ ?_) (fun U _ ↦ himg x U) (fun U _ ↦ by simpa using himg (-x) U)
      fun U _ ↦ ?_).symm
    · simp only [mem_filter, mem_univ, true_and] at hU ⊢
      exact mem_image.2 ⟨0, hU, zero_add x⟩
    · simp only [mem_filter, mem_univ, true_and] at hU ⊢
      exact mem_image.2 ⟨x, hU, add_neg_cancel x⟩
    · rw [htrans, card_image_of_injective _ (add_left_injective x)]
  calc H[(fun S ↦ wV[S]), m, univ] = ∑ U ∈ (univ : Finset V).powerset, f U :=
        eq_sum_moebius (fun W ↦ H[(fun S ↦ wV[S]), m, W]) univ
    _ = ∑ U : Finset V, ∑ x ∈ U, f U / #U := by
        rw [powerset_univ]
        exact sum_congr rfl fun U _ ↦ hsplit U
    _ = ∑ x : V, ∑ U with x ∈ U, f U / #U := sum_comm' fun U x ↦ by simp
    _ = _ := by rw [sum_congr rfl fun x _ ↦ hshift x, sum_const, card_univ, nsmul_eq_mul]

omit [DecidableEq ι] [Fintype V] [DecidableEq V] in
/-- Without short relations, nearby vectors are told apart by the elements they give. -/
private lemma eq_of_sum_smul_eq {m : ℕ}
    (hg : ∀ n : ι → ℤ, (∀ i, |n i| ≤ 2 * m) → ∑ i, n i • g i = 0 → n = 0) {n n' : ι → ℤ}
    (h : ∀ i, |n i - n' i| ≤ 2 * m) (hn : ∑ i, n i • g i = ∑ i, n' i • g i) : n = n' := by
  refine sub_eq_zero.1 (hg _ h ?_)
  simp only [Pi.sub_apply, sub_smul, sum_sub_distrib]
  exact sub_eq_zero.2 hn

/-- The cut weight of the image of a set in the cube of radius `m - 1` is that of the set. -/
theorem cut_image {m : ℕ} (hm : 0 < m)
    (hg : ∀ n : ι → ℤ, (∀ i, |n i| ≤ 2 * m) → ∑ i, n i • g i = 0 → n = 0)
    {S : Finset (ι → ℤ)} (hS : S ⊆ B (m - 1)) :
    wV[S.image fun n ↦ ∑ i, n i • g i] = w∞[a, m, S] := by
  set π : (ι → ℤ) → V := fun n ↦ ∑ i, n i • g i with hπ
  have hbound {r : ℕ} {n : ι → ℤ} (hn : n ∈ B r) (i : ι) : -(r : ℤ) ≤ n i ∧ n i ≤ r :=
    mem_Icc.1 (Fintype.mem_piFinset.1 hn i)
  have hsingle (i j : ι) : 0 ≤ (Pi.single i 1 : ι → ℤ) j ∧ (Pi.single i 1 : ι → ℤ) j ≤ 1 := by
    rcases eq_or_ne j i with rfl | h <;> simp [*]
  have hadd (n : ι → ℤ) (i : ι) : π (n + Pi.single i 1) = π n + g i := by
    simp only [hπ, Pi.add_apply, add_smul, sum_add_distrib]
    congr 1
    rw [sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp), Pi.single_eq_same, one_smul]
  have hmem {n : ι → ℤ} (hn : ∀ i, -(m : ℤ) ≤ n i ∧ n i ≤ m + 1) : π n ∈ S.image π ↔ n ∈ S := by
    refine ⟨fun h ↦ ?_, mem_image_of_mem π⟩
    obtain ⟨s, hs, hsn⟩ := mem_image.1 h
    rwa [← eq_of_sum_smul_eq g hg (fun i ↦ abs_le.2 ?_) hsn]
    have h1 := hbound (hS hs) i
    have h2 := hn i
    lia
  have hinjB : Set.InjOn π (B m : Finset (ι → ℤ)) := fun n hn n' hn' h ↦
    eq_of_sum_smul_eq g hg (fun i ↦ abs_le.2 (by
      have h1 := hbound hn i
      have h2 := hbound hn' i
      lia)) h
  refine prod_congr rfl fun i _ ↦ (prod_of_injOn π hinjB (by simp) (fun y _ hy ↦ ?_)
    fun n hn ↦ ?_).symm
  · rw [ite_eq_left]
    have h1 : y ∉ S.image π := fun h ↦ by
      obtain ⟨s, hs, rfl⟩ := mem_image.1 h
      refine hy ⟨s, Fintype.mem_piFinset.2 fun j ↦ mem_Icc.2 ?_, rfl⟩
      have := hbound (hS hs) j
      lia
    have h2 : y + g i ∉ S.image π := fun h ↦ by
      obtain ⟨s, hs, hsy⟩ := mem_image.1 h
      refine hy ⟨s - Pi.single i 1, Fintype.mem_piFinset.2 fun j ↦ mem_Icc.2 ?_, ?_⟩
      · have h3 := hbound (hS hs) j
        have h4 := hsingle i j
        rw [Pi.sub_apply]
        lia
      · refine add_right_cancel (b := g i) ?_
        rw [← hadd, sub_add_cancel, hsy]
    simp only [h1, h2]
  · have h1 := hbound hn
    have h2 : π n ∈ S.image π ↔ n ∈ S := hmem fun j ↦ ⟨(h1 j).1, by linarith [(h1 j).2]⟩
    have h3 : π n + g i ∈ S.image π ↔ n + Pi.single i 1 ∈ S := by
      rw [← hadd]
      refine hmem fun j ↦ ?_
      have h4 := h1 j
      have h5 := hsingle i j
      rw [Pi.add_apply]
      lia
    simp only [h2, h3]

omit [Fintype V] [DecidableEq V] in
/-- Without short relations the cube of radius `m - 1` embeds in the group. -/
private lemma injOn_cube {m : ℕ}
    (hg : ∀ n : ι → ℤ, (∀ i, |n i| ≤ 2 * m) → ∑ i, n i • g i = 0 → n = 0) :
    Set.InjOn (fun n : ι → ℤ ↦ ∑ i, n i • g i) (B (m - 1) : Finset (ι → ℤ)) :=
  fun n hn n' hn' h ↦ by
    refine eq_of_sum_smul_eq g hg (fun i ↦ abs_le.2 ?_) h
    have h1 := mem_Icc.1 (Fintype.mem_piFinset.1 hn i)
    have h2 := mem_Icc.1 (Fintype.mem_piFinset.1 hn' i)
    lia

/-- The Möbius transform of the coefficient on a small set of the group is that on the lattice. -/
private lemma moebius_logDeriv_image_cube {m : ℕ} (hm : 0 < m)
    (hg : ∀ n : ι → ℤ, (∀ i, |n i| ≤ 2 * m) → ∑ i, n i • g i = 0 → n = 0)
    {U : Finset (ι → ℤ)} (hU : U ⊆ B (m - 1)) :
    μ̂[fun W ↦ H[(fun S ↦ wV[S]), m, W], U.image fun n ↦ ∑ i, n i • g i] =
      μ̂[fun W ↦ H[(fun S ↦ w∞[a, m, S]), m, W], U] := by
  have hinj := injOn_cube g hg
  refine moebius_image (hinj.mono (coe_subset.2 hU)) fun S hS ↦ ?_
  have h : E[(fun S ↦ wV[S]), S.image fun n ↦ ∑ i, n i • g i] =
      E[(fun S ↦ w∞[a, m, S]), S] :=
    partition_image (hinj.mono (coe_subset.2 (hS.trans hU))) fun T hT ↦
      cut_image g a hm hg (hT.trans (hS.trans hU))
  rw [h]

/-- **The cluster coefficients are independent of the volume.** If no nonzero `n` with
`|n i| ≤ 2 m` satisfies `∑ n i • g i = 0`, the `m`-th coefficient of the logarithmic derivative of
the partition polynomial is the number of sites times a sum over the subsets of the cube of radius
`m - 1` in `ℤ^ι`, which involves neither `V` nor `g`. -/
theorem coeff_logDeriv_cayley_eq {m : ℕ} (hm : 0 < m)
    (hg : ∀ n : ι → ℤ, (∀ i, |n i| ≤ 2 * m) → ∑ i, n i • g i = 0 → n = 0) :
    H[(fun S ↦ wV[S]), m, univ] = (Fintype.card V : ℝ) * ∑ U ∈ (B (m - 1)).powerset with 0 ∈ U,
      (μ̂[fun W ↦ H[(fun S ↦ w∞[a, m, S]), m, W], U] : ℝ) / #U := by
  set π : (ι → ℤ) → V := fun n ↦ ∑ i, n i • g i with hπ
  have hinj : Set.InjOn π (B (m - 1) : Finset (ι → ℤ)) := injOn_cube g hg
  have h0B : (0 : ι → ℤ) ∈ B (m - 1) := Fintype.mem_piFinset.2 fun _ ↦ mem_Icc.2 (by simp)
  have h0 {U : Finset (ι → ℤ)} (hU : U ⊆ B (m - 1)) : (0 : V) ∈ U.image π ↔ 0 ∈ U := by
    refine ⟨fun h ↦ ?_, fun h ↦ mem_image.2 ⟨0, h, by simp [hπ]⟩⟩
    obtain ⟨n, hn, hn0⟩ := mem_image.1 h
    rwa [← hinj (hU hn) h0B (hn0.trans (by simp [hπ]))]
  have htransport {U : Finset (ι → ℤ)} (hU : U ⊆ B (m - 1)) :
      μ̂[fun W ↦ H[(fun S ↦ wV[S]), m, W], U.image π] =
      μ̂[fun W ↦ H[(fun S ↦ w∞[a, m, S]), m, W], U] :=
    moebius_logDeriv_image_cube g a hm hg hU
  rw [logDeriv_univ_eq_card_mul g a]
  congr 1
  have himg : ((B (m - 1)).image π).powerset = (B (m - 1)).powerset.image (Finset.image π) :=
    powerset_image
  rw [← sum_subset (s₁ := {U ∈ ((B (m - 1)).image π).powerset | (0 : V) ∈ U}), himg,
    filter_image, sum_image]
  · refine sum_congr (filter_congr fun U hU ↦ h0 (mem_powerset.1 hU)) fun U hU ↦ ?_
    have hU' := mem_powerset.1 (mem_filter.1 hU).1
    rw [htransport hU', card_image_of_injOn (hinj.mono (coe_subset.2 hU'))]
  · intro U hU T hT h
    simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hU hT
    exact coe_injective ((hinj.image_eq_image_iff (coe_subset.2 hU.1)
      (coe_subset.2 hT.1)).1 (by simpa only [← coe_image, coe_inj] using h))
  · exact fun U hU ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 hU).2⟩
  · intro U hU hU'
    have h0U := (mem_filter.1 hU).2
    rw [moebius_logDeriv_eq_zero g a h0U fun h ↦ hU'
      (mem_filter.2 ⟨mem_powerset.2 h, h0U⟩), zero_div]

/-- A set through `x` whose Möbius transform does not vanish is the translate of a subset of the
cube. -/
private lemma exists_image_cube_eq {m : ℕ} (x : V) {T : Finset V} (hxT : x ∈ T)
    (hne : (μ̂[fun W ↦ H[(fun S ↦ wV[S]), m, W], T] : ℝ) ≠ 0) :
    ∃ U ⊆ B (m - 1), (U.image fun n ↦ x + ∑ i, n i • g i) = T := by
  set π : (ι → ℤ) → V := fun n ↦ ∑ i, n i • g i with hπ
  set T₀ := T.image (· + -x) with hT₀
  have hback : T₀.image (· + x) = T := by
    have h : (· + x) ∘ (· + -x) = (id : V → V) := funext fun z ↦ by simp
    rw [hT₀, image_image, h, image_id]
  have h0T : (0 : V) ∈ T₀ := mem_image.2 ⟨x, hxT, add_neg_cancel x⟩
  have hcube : T₀ ⊆ (B (m - 1)).image π := by
    by_contra h
    refine hne ?_
    rw [← hback, moebius_logDeriv_translate, moebius_logDeriv_eq_zero g a h0T h]
  set U := {n ∈ B (m - 1) | π n ∈ T₀} with hUdef
  have hUT : U.image π = T₀ := by
    refine Subset.antisymm (fun y hy ↦ ?_) fun y hy ↦ ?_
    · obtain ⟨n, hn, rfl⟩ := mem_image.1 hy
      exact (mem_filter.1 hn).2
    · obtain ⟨n, hn, rfl⟩ := mem_image.1 (hcube hy)
      exact mem_image_of_mem π (mem_filter.2 ⟨hn, hy⟩)
  refine ⟨U, filter_subset _ _, ?_⟩
  have h : (U.image fun n ↦ x + π n) = (U.image π).image (· + x) := by
    rw [image_image]
    exact image_congr fun n _ ↦ add_comm _ _
  rw [h, hUT, hback]

/-- The terms of the Möbius expansion through `x` which lie in `W` are those of the lattice whose
translate lies in `W`. -/
private lemma sum_moebius_through_eq {m : ℕ} (hm : 0 < m)
    (hg : ∀ n : ι → ℤ, (∀ i, |n i| ≤ 2 * m) → ∑ i, n i • g i = 0 → n = 0)
    (W : Finset V) (x : V) :
    ∑ U ∈ W.powerset with x ∈ U, (μ̂[fun W ↦ H[(fun S ↦ wV[S]), m, W], U] : ℝ) / #U =
      ∑ U ∈ (B (m - 1)).powerset with 0 ∈ U ∧ (U.image fun n ↦ x + ∑ i, n i • g i) ⊆ W,
        (μ̂[fun W ↦ H[(fun S ↦ w∞[a, m, S]), m, W], U] : ℝ) / #U := by
  set π : (ι → ℤ) → V := fun n ↦ ∑ i, n i • g i with hπ
  set τ : (ι → ℤ) → V := fun n ↦ x + π n with hτ
  have hinj : Set.InjOn τ (B (m - 1) : Finset (ι → ℤ)) := fun n hn n' hn' h ↦
    injOn_cube g hg hn hn' (add_left_cancel h)
  have h0B : (0 : ι → ℤ) ∈ B (m - 1) := Fintype.mem_piFinset.2 fun _ ↦ mem_Icc.2 (by simp)
  have hτ0 : τ 0 = x := by simp [hτ, hπ]
  have himage (U : Finset (ι → ℤ)) : U.image τ = (U.image π).image (· + x) := by
    rw [image_image]
    exact image_congr fun n _ ↦ add_comm _ _
  have h0 {U : Finset (ι → ℤ)} (hU : U ⊆ B (m - 1)) : x ∈ U.image τ ↔ 0 ∈ U := by
    refine ⟨fun h ↦ ?_, fun h ↦ mem_image.2 ⟨0, h, hτ0⟩⟩
    obtain ⟨n, hn, hnx⟩ := mem_image.1 h
    rwa [← hinj (hU hn) h0B (hnx.trans hτ0.symm)]
  have hval {U : Finset (ι → ℤ)} (hU : U ⊆ B (m - 1)) :
      (μ̂[fun W ↦ H[(fun S ↦ wV[S]), m, W], U.image τ] : ℝ) / #(U.image τ) =
        (μ̂[fun W ↦ H[(fun S ↦ w∞[a, m, S]), m, W], U] : ℝ) / #U := by
    rw [card_image_of_injOn (hinj.mono (coe_subset.2 hU)), himage,
      moebius_logDeriv_translate, moebius_logDeriv_image_cube g a hm hg hU]
  have hsub : {U ∈ (B (m - 1)).powerset | 0 ∈ U ∧ U.image τ ⊆ W}.image (Finset.image τ) ⊆
      {U ∈ W.powerset | x ∈ U} := fun T hT ↦ by
    obtain ⟨U, hU, rfl⟩ := mem_image.1 hT
    obtain ⟨hU, h, hW⟩ := mem_filter.1 hU
    exact mem_filter.2 ⟨mem_powerset.2 hW, (h0 (mem_powerset.1 hU)).2 h⟩
  rw [← sum_subset hsub, sum_image]
  · exact sum_congr rfl fun U hU ↦ hval (mem_powerset.1 (mem_filter.1 hU).1)
  · intro U hU T hT h
    simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hU hT
    exact coe_injective ((hinj.image_eq_image_iff (coe_subset.2 hU.1)
      (coe_subset.2 hT.1)).1 (by simpa only [← coe_image, coe_inj] using h))
  · intro T hT hT'
    obtain ⟨hTW, hxT⟩ := mem_filter.1 hT
    by_contra hne
    obtain ⟨U, hU, hUτ⟩ := exists_image_cube_eq g a (m := m) x hxT fun h ↦
      hne (by rw [h, zero_div])
    refine hT' (mem_image.2 ⟨U, mem_filter.2 ⟨mem_powerset.2 hU, ?_, ?_⟩, hUτ⟩)
    · exact (h0 hU).1 (hUτ ▸ hxT)
    · exact hUτ ▸ mem_powerset.1 hTW

/-- **The coefficients on a region are volume terms up to a surface term.** For a region `W` of
the group, the `m`-th coefficient of the logarithmic derivative is `#W` times the cluster
coefficient, up to an error proportional to the number of sites of `W` within distance `m - 1` of
the complement. The constant involves only the lattice. -/
theorem abs_coeff_logDeriv_sub_card_mul_le {m : ℕ} (hm : 0 < m)
    (hg : ∀ n : ι → ℤ, (∀ i, |n i| ≤ 2 * m) → ∑ i, n i • g i = 0 → n = 0) (W : Finset V) :
    |H[(fun S ↦ wV[S]), m, W] - #W * ∑ U ∈ (B (m - 1)).powerset with 0 ∈ U,
        (μ̂[fun W ↦ H[(fun S ↦ w∞[a, m, S]), m, W], U] : ℝ) / #U| ≤
      2 * #{x ∈ W | ¬((B (m - 1)).image fun n ↦ x + ∑ i, n i • g i) ⊆ W} *
        ∑ U ∈ (B (m - 1)).powerset with 0 ∈ U,
          |(μ̂[fun W ↦ H[(fun S ↦ w∞[a, m, S]), m, W], U] : ℝ) / #U| := by
  set f : Finset V → ℝ := fun U ↦ μ̂[fun W ↦ H[(fun S ↦ wV[S]), m, W], U] with hf
  set c : Finset (ι → ℤ) → ℝ :=
    fun U ↦ (μ̂[fun W ↦ H[(fun S ↦ w∞[a, m, S]), m, W], U] : ℝ) / #U with hc
  set C := ∑ U ∈ (B (m - 1)).powerset with 0 ∈ U, c U with hC
  set D := ∑ U ∈ (B (m - 1)).powerset with 0 ∈ U, |c U| with hD
  set Φ : V → ℝ := fun x ↦ ∑ U ∈ W.powerset with x ∈ U, f U / #U with hΦ
  have hf0 : f ∅ = 0 := by simp [hf, PowerSeries.coeff_mul]
  have hsum : H[(fun S ↦ wV[S]), m, W] = ∑ x ∈ W, Φ x := by
    have hsplit (U : Finset V) : f U = ∑ x ∈ U, f U / #U := by
      rcases U.eq_empty_or_nonempty with rfl | hU
      · simp [hf0]
      · have : (#U : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hU.card_pos.ne'
        rw [sum_const, nsmul_eq_mul]
        field_simp
    refine (eq_sum_moebius (fun W ↦ H[(fun S ↦ wV[S]), m, W]) W).trans ?_
    refine (sum_congr rfl fun U _ ↦ hsplit U).trans (sum_comm' fun U x ↦ ?_)
    simp only [mem_powerset, mem_filter]
    exact ⟨fun h ↦ ⟨⟨h.1, h.2⟩, h.1 h.2⟩, fun h ↦ ⟨h.1.1, h.1.2⟩⟩
  have hΦc (x : V) : Φ x = ∑ U ∈ (B (m - 1)).powerset with
      0 ∈ U ∧ (U.image fun n ↦ x + ∑ i, n i • g i) ⊆ W, c U :=
    sum_moebius_through_eq g a hm hg W x
  have hCD : |C| ≤ D := abs_sum_le_sum_abs _ _
  have hΦD (x : V) : |Φ x| ≤ D := by
    rw [hΦc]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum_of_subset_of_nonneg (fun U hU ↦ ?_)
      fun _ _ _ ↦ abs_nonneg _)
    exact mem_filter.2 ⟨(mem_filter.1 hU).1, (mem_filter.1 hU).2.1⟩
  have hint (x : V) (hx : ((B (m - 1)).image fun n ↦ x + ∑ i, n i • g i) ⊆ W) : Φ x = C := by
    rw [hΦc]
    refine sum_congr (filter_congr fun U hU ↦ and_iff_left ?_) fun _ _ ↦ rfl
    exact (image_subset_image (mem_powerset.1 hU)).trans hx
  set P := {x ∈ W | ¬((B (m - 1)).image fun n ↦ x + ∑ i, n i • g i) ⊆ W} with hP
  have hdiff : H[(fun S ↦ wV[S]), m, W] - #W * C = ∑ x ∈ P, (Φ x - C) := by
    rw [hsum, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib, hP, sum_filter_of_ne]
    exact fun x _ hne h ↦ hne (by rw [hint x h, sub_self])
  rw [hdiff]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul P _ (2 * D) fun x _ ↦ ?_).trans_eq ?_)
  · exact (abs_sub _ _).trans (by linarith [hΦD x])
  · rw [nsmul_eq_mul]
    ring

end Group

end Ising
