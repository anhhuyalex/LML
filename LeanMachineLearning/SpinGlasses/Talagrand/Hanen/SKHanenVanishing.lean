/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenRectangular
public import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKCavityDecoupled
public import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKCavityDecoupledEndpoint
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.SKCavityDecoupledMonomials
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaMarginal
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FreshReplicas
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.CoordinateDifference
public import LeanMachineLearning.ForMathlib.Data.Finset.PairwiseDisjointPigeonhole
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Erase
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Vanishing of spin differences and cavity derivatives (Talagrand Lemmas 1.11.4, 1.11.5)

This module formalizes the vanishing mechanisms for spin-difference observables at the decoupled
endpoint of the cavity path:
* The model-free ingredients live in ForMathlib: the pigeonhole principle for disjoint index sets
  (`Finset.exists_disjoint_of_card_inter_biUnion_lt`, in
  `ForMathlib/Data/Finset/PairwiseDisjointPigeonhole.lean`) and the vanishing of coordinate
  differences under product measures (`MeasureTheory.integral_pi_sub_smul_eq_zero_of_invariant`,
  in `ForMathlib/MeasureTheory/Integral/Pi/CoordinateDifference.lean`, for any coordinate spaces and
  a vector-valued observable).
* Decoupled vanishing for spin-difference products, including extra spin-pair factors.
  The derivative version is proved in `SKHanenPathVanishing.lean`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Real

namespace SpinGlasses

/-- A product of spin differences, spins and spin pairs does not depend on the spin of a replica
which none of its factors contains. -/
theorem spin_product_update_eq {R κ μ : Type*} [DecidableEq R] (W : Finset κ)
    (pairMap : κ → R × R) (J : Finset R) (M : Finset μ) (p : μ → R × R) {i : R}
    (hW : ∀ w ∈ W, (pairMap w).1 ≠ i ∧ (pairMap w).2 ≠ i) (hJ : i ∉ J)
    (hM : i ∉ M.biUnion fun j => {(p j).1, (p j).2}) (ε : R → ℤˣ) (t : ℤˣ) :
    (∏ w ∈ W, ((Function.update ε i t (pairMap w).1 : ℝ) -
        (Function.update ε i t (pairMap w).2 : ℝ))) *
      (∏ j ∈ J, (Function.update ε i t j : ℝ)) *
      (∏ j ∈ M, ((Function.update ε i t (p j).1 : ℝ) * (Function.update ε i t (p j).2 : ℝ))) =
    (∏ w ∈ W, ((ε (pairMap w).1 : ℝ) - (ε (pairMap w).2 : ℝ))) * (∏ j ∈ J, (ε j : ℝ)) *
      (∏ j ∈ M, ((ε (p j).1 : ℝ) * (ε (p j).2 : ℝ))) := by
  congr 1
  · congr 1
    · refine Finset.prod_congr rfl fun w hw => ?_
      rw [Function.update_of_ne (hW w hw).1, Function.update_of_ne (hW w hw).2]
    · refine Finset.prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hJ)]
  · refine Finset.prod_congr rfl fun j hj => ?_
    have h (r : R) (hr : r ∈ ({(p j).1, (p j).2} : Finset R)) : r ≠ i := fun h =>
      hM (Finset.mem_biUnion.2 ⟨j, hj, h ▸ hr⟩)
    rw [Function.update_of_ne (h _ (by simp)), Function.update_of_ne (h _ (by simp))]

/-- A function which does not depend on the replicas of the pairs of `V` keeps this property when
the replicas are renamed by an injection `ι`. -/
theorem apply_update_comp_injective_eq {R S κ α γ : Type*} [DecidableEq R] [DecidableEq S]
    {ι : R → S} (hι : Function.Injective ι) (V : Finset κ) (pairMap : κ → R × R)
    (f : (R → α) → γ)
    (hf : ∀ (ε : R → α) (i : R) (t : α),
      i ∈ V.biUnion (fun v => {(pairMap v).1, (pairMap v).2}) →
      f (Function.update ε i t) = f ε) (ε : S → α) (i : S) (t : α)
    (hi : i ∈ V.biUnion (fun v => {ι (pairMap v).1, ι (pairMap v).2})) :
    f (fun r => Function.update ε i t (ι r)) = f (fun r => ε (ι r)) := by
  simp only [mem_biUnion, mem_insert, mem_singleton] at hi
  obtain ⟨v, hv, rfl | rfl⟩ := hi
  · exact (congrArg f (Function.update_comp_eq_of_injective ε hι _ t)).trans
      (hf _ _ t (mem_biUnion.2 ⟨v, hv, by simp⟩))
  · exact (congrArg f (Function.update_comp_eq_of_injective ε hι _ t)).trans
      (hf _ _ t (mem_biUnion.2 ⟨v, hv, by simp⟩))

/-- Renaming the replicas by an embedding does not change how many replicas the pairs of `V` have in
common with `J`. -/
theorem card_biUnion_pairs_inter_map {R S κ : Type*} [DecidableEq R] [DecidableEq S]
    (ι : R ↪ S) (V : Finset κ) (pairMap : κ → R × R) (J : Finset R) :
    (V.biUnion (fun v => {ι (pairMap v).1, ι (pairMap v).2}) ∩ J.map ι).card =
      (V.biUnion (fun v => {(pairMap v).1, (pairMap v).2}) ∩ J).card := by
  have h : V.biUnion (fun v => {ι (pairMap v).1, ι (pairMap v).2}) =
      (V.biUnion fun v => {(pairMap v).1, (pairMap v).2}).map ι := by
    simp only [map_eq_image, biUnion_image, image_insert, image_singleton]
  rw [h, ← map_inter, card_map]

/-- The spin average in the decoupled system: a product of spin differences has mean zero if the two
replicas of one of the pairs occur in no other factor. -/
theorem integral_spin_diff_prod_eq_zero_of_missing_pair {κ : Type*} {n : ℕ}
    (Y : ℝ) (V : Finset κ) (pairMap : κ → Fin n × Fin n)
    (hdisj : ∀ u ∈ V, ∀ v ∈ V, u ≠ v →
      (pairMap u).1 ≠ (pairMap v).1 ∧ (pairMap u).1 ≠ (pairMap v).2 ∧
      (pairMap u).2 ≠ (pairMap v).1 ∧ (pairMap u).2 ≠ (pairMap v).2)
    (J : Finset (Fin n)) {m : ℕ} (p : Fin m → Fin n × Fin n)
    (v : κ) (hv : v ∈ V)
    (hmiss : (pairMap v).1 ∉ J ∪ univ.biUnion (fun j => {(p j).1, (p j).2}) ∧
      (pairMap v).2 ∉ J ∪ univ.biUnion (fun j => {(p j).1, (p j).2}))
    (fhat : (Fin n → ℤˣ) → ℝ)
    (hfhat : ∀ (ε : Fin n → ℤˣ) (i : Fin n) (t : ℤˣ),
      i ∈ V.biUnion (fun v => {(pairMap v).1, (pairMap v).2}) →
      fhat (Function.update ε i t) = fhat ε) :
    ∫ ε : Fin n → ℤˣ, (∏ w ∈ V, ((ε (pairMap w).1 : ℝ) - (ε (pairMap w).2 : ℝ))) *
        (∏ j ∈ J, (ε j : ℝ)) * (∏ j : Fin m, ((ε (p j).1 : ℝ) * (ε (p j).2 : ℝ))) * fhat ε
      ∂(Measure.pi fun _ : Fin n => Measure.count.tilted fun s : ℤˣ => (s : ℝ) * Y) = 0 := by
  classical
  by_cases h12 : (pairMap v).1 = (pairMap v).2
  · have hprod_zero (ε : Fin n → ℤˣ) :
        ∏ w ∈ V, ((ε (pairMap w).1 : ℝ) - (ε (pairMap w).2 : ℝ)) = 0 :=
      Finset.prod_eq_zero hv (sub_eq_zero.2 (by rw [h12]))
    simp [hprod_zero]
  set G : (Fin n → ℤˣ) → ℝ := fun ε =>
    (∏ w ∈ V.erase v, ((ε (pairMap w).1 : ℝ) - (ε (pairMap w).2 : ℝ))) *
      (∏ j ∈ J, (ε j : ℝ)) * (∏ j : Fin m, ((ε (p j).1 : ℝ) * (ε (p j).2 : ℝ))) * fhat ε
  have hG (i : Fin n) (hi : i = (pairMap v).1 ∨ i = (pairMap v).2)
      (hiJ : i ∉ J ∪ univ.biUnion (fun j => {(p j).1, (p j).2})) (ε : Fin n → ℤˣ) (t : ℤˣ) :
      G (Function.update ε i t) = G ε := by
    dsimp only [G]
    obtain ⟨h1, h2⟩ := Finset.notMem_union.mp hiJ
    rw [hfhat ε i t (Finset.mem_biUnion.2 ⟨v, hv, by simpa using hi⟩),
      spin_product_update_eq (V.erase v) pairMap J univ p (fun w hw => ?_) h1 h2]
    obtain ⟨h11, h12, h21, h22⟩ :=
      hdisj w (Finset.mem_of_mem_erase hw) v hv (Finset.ne_of_mem_erase hw)
    rcases hi with rfl | rfl
    exacts [⟨h11, h21⟩, ⟨h12, h22⟩]
  have hpt (ε : Fin n → ℤˣ) :
      (∏ w ∈ V, ((ε (pairMap w).1 : ℝ) - (ε (pairMap w).2 : ℝ))) *
        (∏ j ∈ J, (ε j : ℝ)) * (∏ j : Fin m, ((ε (p j).1 : ℝ) * (ε (p j).2 : ℝ))) * fhat ε =
      ((ε (pairMap v).1 : ℝ) - (ε (pairMap v).2 : ℝ)) * G ε := by
    rw [← Finset.mul_prod_erase V _ hv]
    dsimp only [G]
    ring
  simp_rw [hpt]
  simpa only [smul_eq_mul] using integral_pi_sub_smul_eq_zero_of_invariant
    (fun _ : Fin n => Measure.count.tilted fun s : ℤˣ => (s : ℝ) * Y)
    (pairMap v).1 (pairMap v).2 h12 (fun s => (s : ℝ)) (fun s => (s : ℝ)) Integrable.of_finite
    Integrable.of_finite rfl G (hG _ (.inl rfl) hmiss.1) (hG _ (.inr rfl) hmiss.2)
    Integrable.of_finite

/-- A decoupled spin-difference product vanishes if one pair is missed by all extra spin
factors. This exact support criterion also applies at the critical derivative order,
where the numerical cardinality criterion is insufficient. -/
theorem sk_cavity_deriv_zero_vanishing_of_missing_pair {α κ : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {n : ℕ}
    (A : α → ℝ) (Y : ℝ) (V : Finset κ) (pairMap : κ → Fin n × Fin n)
    (hdisj : ∀ u ∈ V, ∀ v ∈ V, u ≠ v →
      (pairMap u).1 ≠ (pairMap v).1 ∧ (pairMap u).1 ≠ (pairMap v).2 ∧
      (pairMap u).2 ≠ (pairMap v).1 ∧ (pairMap u).2 ≠ (pairMap v).2)
    (J : Finset (Fin n)) {m : ℕ} (p : Fin m → Fin n × Fin n)
    (v : κ) (hv : v ∈ V)
    (hmiss : (pairMap v).1 ∉ J ∪ univ.biUnion (fun j => {(p j).1, (p j).2}) ∧
      (pairMap v).2 ∉ J ∪ univ.biUnion (fun j => {(p j).1, (p j).2}))
    (F : (Fin n → α) → ℝ)
    (fhat : (Fin n → ℤˣ) → ℝ)
    (hfhat : ∀ (ε : Fin n → ℤˣ) (i : Fin n) (t : ℤˣ),
      i ∈ V.biUnion (fun v => {(pairMap v).1, (pairMap v).2}) →
      fhat (Function.update ε i t) = fhat ε) :
    ∫ σ : Fin n → α × ℤˣ, F (fun r => (σ r).1) *
        (∏ w ∈ V, ((((σ (pairMap w).1).2 : ℤˣ) : ℝ) - (((σ (pairMap w).2).2 : ℤˣ) : ℝ))) *
        (∏ j ∈ J, (((σ j).2 : ℤˣ) : ℝ)) *
        (∏ j : Fin m, (((σ (p j).1).2 : ℤˣ) : ℝ) * (((σ (p j).2).2 : ℤˣ) : ℝ)) *
        fhat (fun r => (σ r).2)
      ∂(Measure.pi fun _ : Fin n => Measure.count.tilted
        fun x : α × ℤˣ => A x.1 + ((x.2 : ℤˣ) : ℝ) * Y) = 0 := by
  have key := integral_pi_count_tilted_decoupled_prod A Y F
    (fun ε => (∏ w ∈ V, (((ε (pairMap w).1 : ℤˣ) : ℝ) - ((ε (pairMap w).2 : ℤˣ) : ℝ))) *
      (∏ j ∈ J, ((ε j : ℤˣ) : ℝ)) *
      (∏ j : Fin m, (((ε (p j).1 : ℤˣ) : ℝ) * ((ε (p j).2 : ℤˣ) : ℝ))) * fhat ε)
  rw [integral_spin_diff_prod_eq_zero_of_missing_pair Y V pairMap hdisj J p v hv hmiss fhat hfhat,
    mul_zero] at key
  simpa only [← mul_assoc] using key

/-- Decoupled vanishing for products with extra spin-pair factors:
For any finite label set `V` (of any type) of replica pairs with `card V = s`, and any index
set `J` with `card (V* ∩ J) ≤ r`, if `2 * m + r < s`, then the decoupled expectation of any
product formed by `F` (depending only on the first `N` spins), `η_V`, `ε_J`, `m` pairs of
derivative spins, and `f̂` (independent of `V*`), vanishes identically. The derivative version
is proved in `SKHanenPathVanishing.lean`. -/
theorem sk_cavity_deriv_zero_vanishing {α κ : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {n : ℕ}
    (A : α → ℝ) (Y : ℝ) (V : Finset κ) (pairMap : κ → Fin n × Fin n)
    (hdisj : ∀ u ∈ V, ∀ v ∈ V, u ≠ v →
      (pairMap u).1 ≠ (pairMap v).1 ∧ (pairMap u).1 ≠ (pairMap v).2 ∧
      (pairMap u).2 ≠ (pairMap v).1 ∧ (pairMap u).2 ≠ (pairMap v).2)
    (J : Finset (Fin n)) {m r : ℕ} (p : Fin m → Fin n × Fin n)
    (hcard : (V.biUnion (fun v => {(pairMap v).1, (pairMap v).2}) ∩ J).card ≤ r)
    (hr : 2 * m + r < V.card)
    (F : (Fin n → α) → ℝ)
    (fhat : (Fin n → ℤˣ) → ℝ)
    (hfhat : ∀ (ε : Fin n → ℤˣ) (i : Fin n) (t : ℤˣ),
      i ∈ V.biUnion (fun v => {(pairMap v).1, (pairMap v).2}) →
      fhat (Function.update ε i t) = fhat ε) :
    ∫ σ : Fin n → α × ℤˣ, F (fun r => (σ r).1) *
        (∏ w ∈ V, ((((σ (pairMap w).1).2 : ℤˣ) : ℝ) - (((σ (pairMap w).2).2 : ℤˣ) : ℝ))) *
        (∏ j ∈ J, (((σ j).2 : ℤˣ) : ℝ)) *
        (∏ j : Fin m, (((σ (p j).1).2 : ℤˣ) : ℝ) * (((σ (p j).2).2 : ℤˣ) : ℝ)) *
        fhat (fun r => (σ r).2)
      ∂(Measure.pi fun _ : Fin n => Measure.count.tilted
        fun x : α × ℤˣ => A x.1 + ((x.2 : ℤˣ) : ℝ) * Y) = 0 := by
  let Jpairs : Finset (Fin n) := univ.biUnion (fun j => {(p j).1, (p j).2})
  have hcard_union := card_inter_biUnion_union_pairs_lt V
    (fun v => {(pairMap v).1, (pairMap v).2}) J p hcard hr
  obtain ⟨v, hv, hp1, hp2⟩ := exists_pair_disjoint_of_card_lt V pairMap
    (J ∪ Jpairs) hdisj hcard_union
  exact sk_cavity_deriv_zero_vanishing_of_missing_pair A Y V pairMap hdisj J p
    v hv ⟨hp1, hp2⟩ F fhat hfhat

/-- Decoupled vanishing for a spin-difference product and a product of spins. -/
theorem sk_cavity_decoupled_vanishing {α κ : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {n : ℕ}
    (A : α → ℝ) (Y : ℝ) (V : Finset κ) (pairMap : κ → Fin n × Fin n)
    (hdisj : ∀ u ∈ V, ∀ v ∈ V, u ≠ v →
      (pairMap u).1 ≠ (pairMap v).1 ∧ (pairMap u).1 ≠ (pairMap v).2 ∧
      (pairMap u).2 ≠ (pairMap v).1 ∧ (pairMap u).2 ≠ (pairMap v).2)
    (J : Finset (Fin n))
    (hcard : (V.biUnion (fun v => {(pairMap v).1, (pairMap v).2}) ∩ J).card < V.card)
    (F : (Fin n → α) → ℝ) :
    ∫ σ : Fin n → α × ℤˣ, F (fun r => (σ r).1) *
        (∏ w ∈ V, ((((σ (pairMap w).1).2 : ℤˣ) : ℝ) - (((σ (pairMap w).2).2 : ℤˣ) : ℝ))) *
        (∏ j ∈ J, (((σ j).2 : ℤˣ) : ℝ))
      ∂(Measure.pi fun _ : Fin n => Measure.count.tilted
        fun x : α × ℤˣ => A x.1 + ((x.2 : ℤˣ) : ℝ) * Y) = 0 := by
  have h := sk_cavity_deriv_zero_vanishing A Y V pairMap hdisj J
    (m := 0) (r := (V.biUnion (fun v => {(pairMap v).1, (pairMap v).2}) ∩ J).card)
    (fun j => Fin.elim0 j) (le_refl _) (by simpa using hcard) F (fun _ => 1)
    (by intros; rfl)
  simpa using h

end SpinGlasses
