/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.IndependencePolynomial
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.ConnectedSubsetsCard
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The polymer gas of a system of parity checks

Let `Q` be a family of checks, finite subsets of `α`, and call `F ⊆ α` closed if `#(q ∩ F)` is even
for every check `q`: the codewords of the binary linear code of `Q`. Link two points which share a
check. Then a closed set splits into its connected components, each closed, no two of which touch,
and every such family arises once. So the weight enumerator `∑ F closed, ∏ e ∈ F, z e` is the
independence polynomial of the connected closed sets. With the edges of a lattice as points and its
plaquettes as checks, this is the contour representation of the low temperature Ising model.

Dobrushin's criterion then gives a polydisc free of zeros whose radius depends only on the degree
of the link graph, and not on the number of points. The statements are standard in this generality
in the theory of cluster expansions; we took them from no particular source.

## Main results

* `Finset.sum_prod_even_eq_sum_prod_isIndepSet`: the polymer representation.
* `Finset.norm_sum_prod_even_bounds`: for `‖z e‖ ≤ t` with `16 (Δ + 1)² t ≤ 1`, the enumerator has
  norm between `exp (-8 t N)` and `exp (4 t N)` for `N` the number of unforbidden points, so it does
  not vanish.
-/

public section

namespace Finset

variable {α : Type*} [Fintype α] [DecidableEq α] (Q : Finset (Finset α))

/-- Two points are linked if they lie on a common check. -/
local notation "H" => SimpleGraph.fromRel fun e e' : α ↦
  ∃ q, q ∈ Q ∧ e ∈ q ∧ e' ∈ q

open scoped Classical in
/-- The polymers of the checks `Q`: the nonempty closed sets which are connected for the links of
`Q`. -/
noncomputable def parityPolymers (Q : Finset (Finset α)) : Finset (Finset α) :=
  univ.filter fun γ ↦ γ.Nonempty ∧ (∀ q ∈ Q, Even #(q ∩ γ)) ∧
    ∀ T ⊂ γ, T.Nonempty → ∃ u ∈ T, ∃ w ∈ γ \ T,
      (SimpleGraph.fromRel fun e e' : α ↦ ∃ q ∈ Q, e ∈ q ∧ e' ∈ q).Adj u w

lemma mem_parityPolymers {Q : Finset (Finset α)} {γ : Finset α} :
    γ ∈ parityPolymers Q ↔ γ.Nonempty ∧ (∀ q ∈ Q, Even #(q ∩ γ)) ∧
      ∀ T ⊂ γ, T.Nonempty → ∃ u ∈ T, ∃ w ∈ γ \ T,
        (SimpleGraph.fromRel fun e e' : α ↦ ∃ q ∈ Q, e ∈ q ∧ e' ∈ q).Adj u w := by
  simp [parityPolymers]

local notation "𝔓" => parityPolymers Q

/-- Two polymers are incompatible if they are different and share or link a point. -/
local notation "𝔾" => SimpleGraph.fromRel fun γ δ : Finset α ↦
  ∃ e, e ∈ γ ∧ ∃ e', e' ∈ δ ∧ (e = e' ∨ SimpleGraph.Adj H e e')

open scoped Classical in
/-- The component of `e` in `F` for the links of `G`. -/
private noncomputable def componentIn (G : SimpleGraph α) (F : Finset α) (e : α) : Finset α :=
  F.filter ((SimpleGraph.fromRel fun a b ↦ a ∈ F ∧ b ∈ F ∧ G.Adj a b).Reachable e)

local notation "comp[" F ", " e "]" => componentIn H F e

variable {Q}

omit [Fintype α] [DecidableEq α] in
private lemma link_of_mem {q : Finset α} (hq : q ∈ Q) {a b : α} (ha : a ∈ q) (hb : b ∈ q)
    (hab : a ≠ b) : SimpleGraph.Adj H a b :=
  (SimpleGraph.fromRel_adj _ _ _).2 ⟨hab, .inl ⟨q, hq, ha, hb⟩⟩

omit [Fintype α] [DecidableEq α] in
/-- A component is closed under links inside `F`. -/
private lemma mem_comp_of_adj {F : Finset α} {e a b : α} (ha : a ∈ comp[F, e]) (hb : b ∈ F)
    (hab : SimpleGraph.Adj H a b) : b ∈ comp[F, e] := by
  classical
  obtain ⟨haF, hr⟩ := mem_filter.1 ha
  refine mem_filter.2 ⟨hb, hr.trans (SimpleGraph.Adj.reachable ?_)⟩
  exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨hab.ne, .inl ⟨haF, hb, hab⟩⟩

omit [Fintype α] [DecidableEq α] in
/-- A set closed under the links of `F` which contains `e` contains the component of `e`. -/
private lemma comp_subset {F S : Finset α} {e : α} (he : e ∈ S)
    (hS : ∀ a ∈ S, ∀ b ∈ F, SimpleGraph.Adj H a b → b ∈ S) : comp[F, e] ⊆ S := by
  classical
  intro f hf
  have hr := (mem_filter.1 hf).2
  clear hf
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact he
  | tail _ h ih =>
    obtain ⟨-, h | h⟩ := (SimpleGraph.fromRel_adj _ _ _).1 h
    · exact hS _ ih _ h.2.1 h.2.2
    · exact hS _ ih _ h.1 h.2.2.symm

omit [Fintype α] [DecidableEq α] in
private lemma mem_comp_self {F : Finset α} {e : α} (he : e ∈ F) : e ∈ comp[F, e] := by
  classical
  exact mem_filter.2 ⟨he, SimpleGraph.Reachable.refl _⟩

omit [Fintype α] in
/-- Components are connected. -/
private lemma conn_comp {F : Finset α} {e : α} (he : e ∈ F) : ∀ T ⊂ comp[F, e], T.Nonempty →
    ∃ u ∈ T, ∃ w ∈ comp[F, e] \ T, SimpleGraph.Adj H u w := by
  classical
  intro T hT hne
  by_contra! h
  by_cases heT : e ∈ T
  · refine hT.not_subset (comp_subset heT fun a ha b hb hab ↦ ?_)
    have hb' := mem_comp_of_adj (hT.subset ha) hb hab
    exact by_contra fun hbT ↦ h a ha b (mem_sdiff.2 ⟨hb', hbT⟩) hab
  · have hsub : comp[F, e] ⊆ comp[F, e] \ T := by
      refine comp_subset (mem_sdiff.2 ⟨mem_comp_self he, heT⟩) fun a ha b hb hab ↦ ?_
      obtain ⟨ha, haT⟩ := mem_sdiff.1 ha
      refine mem_sdiff.2 ⟨mem_comp_of_adj ha hb hab, fun hbT ↦ ?_⟩
      exact h b hbT a (mem_sdiff.2 ⟨ha, haT⟩) hab.symm
    obtain ⟨u, hu⟩ := hne
    exact (mem_sdiff.1 (hsub (hT.subset hu))).2 hu

omit [Fintype α] in
/-- Components of closed sets are closed. -/
private lemma closed_comp {F : Finset α} (hF : ∀ q ∈ Q, Even #(q ∩ F))
    (e : α) : ∀ q ∈ Q, Even #(q ∩ comp[F, e]) := by
  classical
  intro q hq
  rcases (q ∩ comp[F, e]).eq_empty_or_nonempty with h | ⟨a, ha⟩
  · rw [h, card_empty]
    exact Even.zero
  suffices q ∩ comp[F, e] = q ∩ F by rw [this]; exact hF q hq
  refine (inter_subset_inter_left (filter_subset _ _)).antisymm fun b hb ↦ ?_
  obtain ⟨haq, hac⟩ := mem_inter.1 ha
  obtain ⟨hbq, hbF⟩ := mem_inter.1 hb
  refine mem_inter.2 ⟨hbq, ?_⟩
  rcases eq_or_ne a b with rfl | hab
  · exact hac
  · exact mem_comp_of_adj hac hbF (link_of_mem hq haq hbq hab)

omit [Fintype α] [DecidableEq α] in
/-- Two components which touch are equal. -/
private lemma comp_eq_of_touch {F : Finset α} {e f a b : α} (ha : a ∈ comp[F, e])
    (hb : b ∈ comp[F, f]) (hab : a = b ∨ SimpleGraph.Adj H a b) : comp[F, e] = comp[F, f] := by
  classical
  have hb' : b ∈ comp[F, e] := by
    rcases hab with rfl | hab
    · exact ha
    · exact mem_comp_of_adj ha (mem_filter.1 hb).1 hab
  have h1 := (mem_filter.1 hb').2
  have h2 := (mem_filter.1 hb).2
  exact filter_congr fun x _ ↦
    ⟨fun h ↦ h2.trans (h1.symm.trans h), fun h ↦ h1.trans (h2.symm.trans h)⟩

omit [Fintype α] [DecidableEq α] in
/-- Distinct members of an independent family of polymers do not touch. -/
private lemma eq_of_isIndepSet {S : Finset (Finset α)}
    (hS : SimpleGraph.IsIndepSet 𝔾 (SetLike.coe S))
    {γ δ : Finset α} (hγ : γ ∈ S) (hδ : δ ∈ S) {a b : α} (ha : a ∈ γ) (hb : b ∈ δ)
    (hab : a = b ∨ SimpleGraph.Adj H a b) : γ = δ := by
  by_contra h
  exact hS hγ hδ h ((SimpleGraph.fromRel_adj _ _ _).2 ⟨h, .inl ⟨a, ha, b, hb, hab⟩⟩)

/-- The union of an independent family of polymers is closed, and has the members as its
components. -/
private lemma closed_biUnion_and_image_comp {S : Finset (Finset α)} (hS : S ⊆ 𝔓)
    (hind : SimpleGraph.IsIndepSet 𝔾 (SetLike.coe S)) :
    (∀ q ∈ Q, Even #(q ∩ S.biUnion id)) ∧
      (S.biUnion id).image (fun e ↦ comp[S.biUnion id, e]) = S := by
  classical
  have hP {γ} (hγ : γ ∈ S) := mem_parityPolymers.1 (hS hγ)
  have hsub {γ} (hγ : γ ∈ S) : γ ⊆ S.biUnion id := subset_biUnion_of_mem id hγ
  have hcomp {γ} (hγ : γ ∈ S) {e : α} (he : e ∈ γ) : comp[S.biUnion id, e] = γ := by
    refine (comp_subset he fun a ha b hb hab ↦ ?_).antisymm fun x hx ↦ by_contra fun hx' ↦ ?_
    · obtain ⟨δ, hδ, hbδ⟩ := mem_biUnion.1 hb
      rwa [eq_of_isIndepSet hind hγ hδ ha hbδ (.inr hab)]
    · set T := γ.filter (· ∈ comp[S.biUnion id, e]) with hT
      have heT : e ∈ T := mem_filter.2 ⟨he, mem_comp_self (hsub hγ he)⟩
      have hTγ : T ⊂ γ := (filter_subset _ _).ssubset_of_not_subset fun h ↦
        hx' (mem_filter.1 (h hx)).2
      obtain ⟨u, hu, w, hw, huw⟩ := (hP hγ).2.2 T hTγ ⟨e, heT⟩
      obtain ⟨hwγ, hwT⟩ := mem_sdiff.1 hw
      exact hwT (mem_filter.2 ⟨hwγ, mem_comp_of_adj (mem_filter.1 hu).2 (hsub hγ hwγ) huw⟩)
  refine ⟨fun q hq ↦ ?_, Finset.ext fun γ ↦ ?_⟩
  · rcases (q ∩ S.biUnion id).eq_empty_or_nonempty with h | ⟨a, ha⟩
    · rw [h, card_empty]
      exact Even.zero
    obtain ⟨haq, haS⟩ := mem_inter.1 ha
    obtain ⟨γ, hγ, haγ⟩ := mem_biUnion.1 haS
    suffices q ∩ S.biUnion id = q ∩ γ by rw [this]; exact (hP hγ).2.1 q hq
    refine Finset.Subset.antisymm (fun b hb ↦ ?_) (inter_subset_inter_left (hsub hγ))
    obtain ⟨hbq, hbS⟩ := mem_inter.1 hb
    obtain ⟨δ, hδ, hbδ⟩ := mem_biUnion.1 hbS
    refine mem_inter.2 ⟨hbq, ?_⟩
    have hab : a = b ∨ SimpleGraph.Adj H a b :=
      (eq_or_ne a b).imp_right (link_of_mem hq haq hbq)
    rwa [eq_of_isIndepSet hind hγ hδ haγ hbδ hab]
  · rw [mem_image]
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨δ, hδ, heδ⟩ := mem_biUnion.1 he
      rwa [hcomp hδ heδ]
    · intro hγ
      obtain ⟨e, he⟩ := (hP hγ).1
      exact ⟨e, hsub hγ he, hcomp hγ he⟩

open scoped Classical in
/-- **The polymer representation of a system of parity checks.** The sum over the closed sets of
the products of the weights is the independence polynomial of the connected closed sets, two of
them being incompatible if they share or link a point. -/
theorem sum_prod_even_eq_sum_prod_isIndepSet {R : Type*} [CommSemiring R] (z : α → R) :
    ∑ F : Finset α with ∀ q ∈ Q, Even #(q ∩ F), ∏ e ∈ F, z e =
      ∑ S ∈ (parityPolymers Q).powerset with SimpleGraph.IsIndepSet 𝔾 (SetLike.coe S),
        ∏ γ ∈ S, ∏ e ∈ γ, z e := by
  have hcomps (F : Finset α) (hF : ∀ q ∈ Q, Even #(q ∩ F)) :
      F.image (fun e ↦ comp[F, e]) ⊆ 𝔓 ∧
        SimpleGraph.IsIndepSet 𝔾 (SetLike.coe (F.image fun e ↦ comp[F, e])) ∧
        (F.image fun e ↦ comp[F, e]).biUnion id = F := by
    refine ⟨fun γ hγ ↦ ?_, fun γ hγ δ hδ hne hadj ↦ ?_, Finset.ext fun x ↦ ?_⟩
    · obtain ⟨e, he, rfl⟩ := mem_image.1 hγ
      exact mem_parityPolymers.2 ⟨⟨e, mem_comp_self he⟩, closed_comp hF e, conn_comp he⟩
    · obtain ⟨e, -, rfl⟩ := mem_image.1 hγ
      obtain ⟨f, -, rfl⟩ := mem_image.1 hδ
      obtain ⟨-, ⟨a, ha, b, hb, hab⟩ | ⟨a, ha, b, hb, hab⟩⟩ :=
        (SimpleGraph.fromRel_adj _ _ _).1 hadj
      · exact hne (comp_eq_of_touch ha hb hab)
      · exact hne (comp_eq_of_touch ha hb hab).symm
    · rw [mem_biUnion]
      refine ⟨fun ⟨γ, hγ, hx⟩ ↦ ?_, fun hx ↦ ⟨_, mem_image_of_mem _ hx, mem_comp_self hx⟩⟩
      obtain ⟨e, -, rfl⟩ := mem_image.1 hγ
      exact (mem_filter.1 hx).1
  refine sum_bij' (fun F _ ↦ F.image fun e ↦ comp[F, e]) (fun S _ ↦ S.biUnion id)
    (fun F hF ↦ ?_) (fun S hS ↦ ?_) (fun F hF ↦ ?_) (fun S hS ↦ ?_) (fun F hF ↦ ?_)
  · have h := hcomps F (mem_filter.1 hF).2
    exact mem_filter.2 ⟨mem_powerset.2 h.1, h.2.1⟩
  · obtain ⟨hS, hind⟩ := mem_filter.1 hS
    exact mem_filter.2 ⟨mem_univ _,
      (closed_biUnion_and_image_comp (mem_powerset.1 hS) hind).1⟩
  · exact (hcomps F (mem_filter.1 hF).2).2.2
  · obtain ⟨hS, hind⟩ := mem_filter.1 hS
    exact (closed_biUnion_and_image_comp (mem_powerset.1 hS) hind).2
  · have h := hcomps F (mem_filter.1 hF).2
    conv_lhs => rw [← h.2.2]
    refine prod_biUnion fun γ hγ δ hδ hne ↦ disjoint_left.2 fun a ha hb ↦ hne ?_
    exact eq_of_isIndepSet h.2.1 hγ hδ ha hb (.inl rfl)

/-- A sum of nonnegative terms, each of which is counted by some `e ∈ N`, is at most the sum over
`e ∈ N` of the terms counted by `e`. -/
private lemma sum_le_sum_sum_filter {ι κ : Type*} {A P : Finset κ} {N : Finset ι} {f : κ → ℝ}
    (R : ι → κ → Prop) [∀ e, DecidablePred (R e)] (hf : ∀ δ, 0 ≤ f δ) (hA : A ⊆ P)
    (hcov : ∀ δ ∈ A, ∃ e ∈ N, R e δ) : ∑ δ ∈ A, f δ ≤ ∑ e ∈ N, ∑ δ ∈ P with R e δ, f δ := by
  have h1 : ∑ δ ∈ A, f δ ≤ ∑ δ ∈ P, ∑ e ∈ N, if R e δ then f δ else 0 := by
    have hnn (δ : κ) : 0 ≤ ∑ e ∈ N, if R e δ then f δ else 0 :=
      sum_nonneg fun _ _ ↦ by split_ifs <;> [exact hf δ; exact le_rfl]
    refine (sum_le_sum fun δ hδ ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg hA fun δ _ _ ↦ hnn δ)
    obtain ⟨e, he, hR⟩ := hcov δ hδ
    have h := single_le_sum (s := N) (f := fun e ↦ if R e δ then f δ else 0)
      (fun _ _ ↦ by split_ifs <;> [exact hf δ; exact le_rfl]) he
    rwa [ite_eq_left hR] at h
  rw [sum_comm] at h1
  simpa only [sum_filter] using h1

/-- The polymers through a point have total weight at most `4 t` at the weights `(2 t) ^ #γ`. -/
private lemma sum_pow_card_polymers_le [DecidableRel (SimpleGraph.Adj H)] {Δ : ℕ}
    (hΔ : ∀ e, SimpleGraph.degree H e ≤ Δ) {t : ℝ} (ht0 : 0 ≤ t) (ht : 4 * t * (Δ : ℝ) ^ 2 ≤ 1)
    (e : α) : ∑ γ ∈ 𝔓 with e ∈ γ, (2 * t) ^ #γ ≤ 4 * t := by
  classical
  have hmaps : ∀ γ ∈ (parityPolymers Q).filter (e ∈ ·), #γ ∈ Icc 1 (Fintype.card α) := fun γ hγ ↦
    mem_Icc.2 ⟨card_pos.2 ⟨e, (mem_filter.1 hγ).2⟩, card_le_univ γ⟩
  have hlevel (k : ℕ) : ∑ γ ∈ (parityPolymers Q).filter (e ∈ ·) with #γ = k, (2 * t) ^ #γ ≤
      (Δ : ℝ) ^ (2 * (k - 1)) * (2 * t) ^ k := by
    rw [sum_congr rfl fun γ hγ ↦ by rw [(mem_filter.1 hγ).2], sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h := (H).card_le_pow_of_forall_preconnected hΔ e k
      (((parityPolymers Q).filter (e ∈ ·)).filter (#· = k))
      (fun γ hγ ↦ (mem_filter.1 (mem_filter.1 hγ).1).2) (fun γ hγ ↦ (mem_filter.1 hγ).2)
      fun γ hγ T hT heT ↦
        (mem_parityPolymers.1 (mem_filter.1 (mem_filter.1 hγ).1).1).2.2 T hT ⟨e, heT⟩
    exact_mod_cast h
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine (sum_le_sum fun k _ ↦ hlevel k).trans ?_
  have hshift : ∑ k ∈ Icc 1 (Fintype.card α), (Δ : ℝ) ^ (2 * (k - 1)) * (2 * t) ^ k =
      2 * t * ∑ j ∈ range (Fintype.card α), (2 * t * (Δ : ℝ) ^ 2) ^ j := by
    rw [mul_sum, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [add_tsub_cancel_left, mul_pow, pow_add, pow_one, pow_mul]
    ring
  rw [hshift]
  have hgeom : ∑ j ∈ range (Fintype.card α), (2 * t * (Δ : ℝ) ^ 2) ^ j ≤ 2 := by
    refine (sum_le_sum fun j _ ↦ pow_le_pow_left₀ (by positivity)
      (show 2 * t * (Δ : ℝ) ^ 2 ≤ 1 / 2 by linarith) j).trans ?_
    exact sum_geometric_two_le _
  nlinarith

/-- The polymers incompatible with `γ` have total weight at most `#γ / 4`. -/
private lemma sum_neighbor_pow_card_le [DecidableRel (SimpleGraph.Adj H)]
    [DecidableRel (SimpleGraph.Adj 𝔾)] {Δ : ℕ} (hΔ : ∀ e, SimpleGraph.degree H e ≤ Δ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : 16 * ((Δ : ℝ) + 1) ^ 2 * t ≤ 1) (γ : Finset α) :
    ∑ δ ∈ SimpleGraph.neighborFinset 𝔾 γ with δ ∈ 𝔓, (2 * t) ^ #δ ≤ #γ / 4 := by
  classical
  have hΔ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  set N := γ ∪ γ.biUnion fun e ↦ SimpleGraph.neighborFinset H e with hN
  have hNcard : (#N : ℝ) ≤ (Δ + 1) * #γ := by
    have h : #N ≤ #γ + #γ * Δ := by
      refine (card_union_le _ _).trans (Nat.add_le_add_left (card_biUnion_le_card_mul _ _ _
        fun e _ ↦ ?_) _)
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact hΔ e
    have h' : (#N : ℝ) ≤ #γ + #γ * Δ := by exact_mod_cast h
    linarith
  have hcover : ∑ δ ∈ SimpleGraph.neighborFinset 𝔾 γ with δ ∈ 𝔓, (2 * t) ^ #δ ≤
      ∑ e ∈ N, ∑ δ ∈ 𝔓 with e ∈ δ, (2 * t) ^ #δ := by
    refine sum_le_sum_sum_filter (fun e δ ↦ e ∈ δ) (fun _ ↦ by positivity)
      (fun δ hδ ↦ (mem_filter.1 hδ).2) fun δ hδ ↦ ?_
    obtain ⟨hadj, hδ⟩ := mem_filter.1 hδ
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.fromRel_adj] at hadj
    obtain ⟨a, haγ, b, hbδ, hab⟩ : ∃ a ∈ γ, ∃ b ∈ δ, a = b ∨ SimpleGraph.Adj H a b := by
      obtain ⟨-, h | ⟨b, hb, a, ha, h⟩⟩ := hadj
      · exact h
      · exact ⟨a, ha, b, hb, h.imp Eq.symm fun h ↦ h.symm⟩
    refine ⟨b, ?_, hbδ⟩
    rcases hab with rfl | hab
    · exact mem_union_left _ haγ
    · exact mem_union_right _ (mem_biUnion.2 ⟨a, haγ, (SimpleGraph.mem_neighborFinset _ _ _).2 hab⟩)
  have ht' : 4 * t * (Δ : ℝ) ^ 2 ≤ 1 := by nlinarith
  refine hcover.trans ((sum_le_sum fun e _ ↦ sum_pow_card_polymers_le hΔ ht0 ht' e).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  have h1 : 16 * ((Δ : ℝ) + 1) * t ≤ 1 := by nlinarith
  calc (#N : ℝ) * (4 * t) ≤ (Δ + 1) * #γ * (4 * t) := by gcongr
    _ = #γ * (16 * (Δ + 1) * t) / 4 := by ring
    _ ≤ #γ / 4 := by
      gcongr
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) h1

private lemma exp_neg_two_mul_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    Real.exp (-(2 * x)) ≤ 1 - x := by
  have h1 := Real.add_one_le_exp (2 * x)
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - x by linarith)]

private lemma exp_neg_two_mul_sum_le_prod_one_sub {ι : Type*} {r : ι → ℝ} (hr0 : ∀ i, 0 ≤ r i)
    (hr : ∀ i, r i ≤ 1 / 2) (T : Finset ι) :
    Real.exp (-(2 * ∑ i ∈ T, r i)) ≤ ∏ i ∈ T, (1 - r i) := by
  rw [mul_sum, ← sum_neg_distrib, Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun i _ ↦
    exp_neg_two_mul_le (hr0 i) (hr i)

/-- All polymers together have total weight at most `4 t` times the number of points which are not
forbidden by a one point check, at the weights `(2 t) ^ #γ`. -/
private lemma sum_pow_card_polymers_le_card [DecidableRel (SimpleGraph.Adj H)] {Δ : ℕ}
    (hΔ : ∀ e, SimpleGraph.degree H e ≤ Δ) {t : ℝ} (ht0 : 0 ≤ t) (ht : 4 * t * (Δ : ℝ) ^ 2 ≤ 1) :
    ∑ γ ∈ 𝔓, (2 * t) ^ #γ ≤ 4 * t * #{e | {e} ∉ Q} := by
  have hcover : ∑ γ ∈ 𝔓, (2 * t) ^ #γ ≤
      ∑ e ∈ {e | {e} ∉ Q}, ∑ γ ∈ 𝔓 with e ∈ γ, (2 * t) ^ #γ := by
    refine sum_le_sum_sum_filter (fun e γ ↦ e ∈ γ) (fun _ ↦ by positivity) Subset.rfl
      fun γ hγ ↦ ?_
    obtain ⟨⟨e, he⟩, heven, -⟩ := mem_parityPolymers.1 hγ
    refine ⟨e, mem_filter.2 ⟨mem_univ _, fun hq ↦ ?_⟩, he⟩
    simpa [singleton_inter_of_mem he] using heven _ hq
  refine hcover.trans ((sum_le_sum fun e _ ↦ sum_pow_card_polymers_le hΔ ht0 ht e).trans_eq ?_)
  rw [sum_const, nsmul_eq_mul]
  ring

/-- The weights of the polymers satisfy Dobrushin's condition with the radii `(2 t) ^ #γ`. -/
private lemma norm_weight_le [DecidableRel (SimpleGraph.Adj H)]
    [DecidableRel (SimpleGraph.Adj 𝔾)] {R : Type*} [NormedCommRing R] [NormOneClass R] (z : α → R)
    {Δ : ℕ} (hΔ : ∀ e, SimpleGraph.degree H e ≤ Δ) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : 16 * ((Δ : ℝ) + 1) ^ 2 * t ≤ 1) (hz : ∀ e, ‖z e‖ ≤ t) {r : Finset α → ℝ}
    (hr : ∀ γ, r γ = if γ ∈ 𝔓 then (2 * t) ^ #γ else 0) (hr0 : ∀ γ, 0 ≤ r γ)
    (hr2 : ∀ γ, r γ ≤ 1 / 2) {γ : Finset α} (h : γ ∈ 𝔓) :
    ‖∏ e ∈ γ, z e‖ ≤ r γ * ∏ δ ∈ SimpleGraph.neighborFinset 𝔾 γ, (1 - r δ) := by
  have hsum : ∑ δ ∈ SimpleGraph.neighborFinset 𝔾 γ, r δ ≤ #γ / 4 := by
    simp only [hr]
    rw [← sum_filter]
    exact sum_neighbor_pow_card_le hΔ ht0 ht γ
  have hhalf : (1 / 2 : ℝ) ^ #γ ≤ ∏ δ ∈ SimpleGraph.neighborFinset 𝔾 γ, (1 - r δ) := by
    refine le_trans ?_ (exp_neg_two_mul_sum_le_prod_one_sub hr0 hr2 _)
    have hlog : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
      have := Real.add_one_le_exp (-(1 / 2) : ℝ)
      linarith
    refine (pow_le_pow_left₀ (by norm_num) hlog _).trans ?_
    rw [← Real.exp_natCast_mul]
    exact Real.exp_le_exp.2 (by linarith)
  have hzγ : ‖∏ e ∈ γ, z e‖ ≤ t ^ #γ :=
    (norm_prod_le _ _).trans ((prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun e _ ↦ hz e).trans_eq
      (prod_const _))
  refine hzγ.trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hhalf (hr0 γ)))
  rw [hr, ite_eq_left h, ← mul_pow]
  congr 1
  ring

/-- **Uniform bounds for the weight enumerator of low density parity checks.** If every point is
linked to at most `Δ` others and `‖z e‖ ≤ t` with `16 (Δ + 1)² t ≤ 1`, then the sum over the closed
sets has norm between `exp (-8 t N)` and `exp (4 t N)`, where `N` is the number of points which no
check `{e}` forbids. In particular it does not vanish. -/
theorem norm_sum_prod_even_bounds {R : Type*} [NormedCommRing R] [NormOneClass R] (z : α → R)
    [DecidableRel (SimpleGraph.Adj H)] {Δ : ℕ} (hΔ : ∀ e, SimpleGraph.degree H e ≤ Δ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : 16 * ((Δ : ℝ) + 1) ^ 2 * t ≤ 1) (hz : ∀ e, ‖z e‖ ≤ t) :
    Real.exp (-(8 * t * #{e | {e} ∉ Q})) ≤
        ‖∑ F : Finset α with ∀ q ∈ Q, Even #(q ∩ F), ∏ e ∈ F, z e‖ ∧
      ‖∑ F : Finset α with ∀ q ∈ Q, Even #(q ∩ F), ∏ e ∈ F, z e‖ ≤
        Real.exp (4 * t * #{e | {e} ∉ Q}) := by
  classical
  set r : Finset α → ℝ := fun γ ↦ if γ ∈ 𝔓 then (2 * t) ^ #γ else 0 with hr
  set w : Finset α → R := fun γ ↦ if γ ∈ 𝔓 then ∏ e ∈ γ, z e else 0 with hw
  have ht16 : 2 * t ≤ 1 / 2 := by
    have : (1 : ℝ) ≤ ((Δ : ℝ) + 1) ^ 2 := one_le_pow₀ (by simp)
    nlinarith
  have hr0 (γ : Finset α) : 0 ≤ r γ := by
    simp only [hr]
    split_ifs <;> positivity
  have hr2 (γ : Finset α) : r γ ≤ 1 / 2 := by
    simp only [hr]
    split_ifs with h
    · have h1 : #γ ≠ 0 := card_ne_zero.2 (mem_parityPolymers.1 h).1
      exact (pow_le_of_le_one (by positivity) (by linarith) h1).trans ht16
    · norm_num
  have hr1 (γ : Finset α) : r γ < 1 := (hr2 γ).trans_lt (by norm_num)
  have hz' (γ : Finset α) : ‖w γ‖ ≤ r γ * ∏ δ ∈ SimpleGraph.neighborFinset 𝔾 γ, (1 - r δ) := by
    obtain h | h := (em (γ ∈ 𝔓)).symm
    · simp [hw, hr, h]
    rw [show w γ = ∏ e ∈ γ, z e from ite_eq_left h]
    exact norm_weight_le z hΔ ht0 ht hz (fun _ ↦ rfl) hr0 hr2 h
  have htot : ∑ γ ∈ 𝔓, r γ ≤ 4 * t * #{e | {e} ∉ Q} := by
    have ht' : 4 * t * (Δ : ℝ) ^ 2 ≤ 1 := by nlinarith [(Nat.cast_nonneg Δ : (0 : ℝ) ≤ Δ)]
    exact (sum_congr rfl fun γ hγ ↦ show r γ = (2 * t) ^ #γ from ite_eq_left hγ).trans_le
      (sum_pow_card_polymers_le_card hΔ ht0 ht')
  have hZ : (∑ F : Finset α with ∀ q ∈ Q, Even #(q ∩ F), ∏ e ∈ F, z e) =
      ∑ S ∈ (parityPolymers Q).powerset with SimpleGraph.IsIndepSet 𝔾 (SetLike.coe S),
        ∏ γ ∈ S, w γ := by
    rw [sum_prod_even_eq_sum_prod_isIndepSet z]
    refine sum_congr (by congr) fun S hS ↦ prod_congr rfl fun γ hγ ↦ ?_
    have hγ' : γ ∈ 𝔓 := mem_powerset.1 (mem_filter.1 hS).1 hγ
    simp only [hw, hγ', ite_true]
  rw [hZ]
  constructor
  · refine le_trans ?_ ((𝔾).prod_one_sub_le_norm_sum_prod_isIndepSet hr0 hr1 hz' 𝔓)
    refine le_trans (Real.exp_le_exp.2 ?_) (exp_neg_two_mul_sum_le_prod_one_sub hr0 hr2 _)
    linarith
  · refine ((𝔾).norm_sum_prod_isIndepSet_le_prod_one_add hr0 hr1 hz' 𝔓).trans ?_
    refine (prod_le_prod₀ (fun γ _ ↦ by linarith [hr0 γ]) fun γ _ ↦ ?_).trans
      ((Real.exp_sum _ _).symm.trans_le (Real.exp_le_exp.2 htot))
    linarith [Real.add_one_le_exp (r γ)]

end Finset
