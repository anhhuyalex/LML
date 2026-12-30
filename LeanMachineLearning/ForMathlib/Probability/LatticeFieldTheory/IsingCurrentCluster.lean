/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.RandomCurrentCorrelation
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingCurrent
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Probability.Moments.Variance

/-!
# Clusters of Ising random currents

The geometric facts behind the differential inequality of Duminil-Copin and Tassion, for an Ising
model on a finite set `V` of sites with a ghost site `none`.

* Flipping the spins of a cluster which avoids the ghost shows that a current has an even number of
  sources in the cluster.
* The set of sites not connected to a given site is an event to which the factorization of double
  currents applies.

## Main results

* `Ising.character_current_flip`: the source of a current is trivial on the flip of a cluster.
* `Ising.cluster_ne_zero_imp`, `Ising.cluster_congr`: the two hypotheses of the factorization
  theorem for the event that the sites not connected to `z` are `S`.

## References

* M. Aizenman, *Geometric analysis of `φ⁴` fields and Ising models*, Comm. Math. Phys. 86 (1982),
  1–48.
* H. Duminil-Copin, V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
  percolation and the Ising model*, Comm. Math. Phys. 343 (2016), 725–745, Section 2.4.
-/

public section

open Finset SimpleGraph

namespace Ising

variable {V : Type*} {F : Finset (Sym2 (Option V))}

/-- The spin at a site of `V` or at the ghost site, as a character of the configurations. -/
local notation "χ₁ " x:max =>
  Option.elim x (1 : (V → ℤˣ) →* ℤˣ) (Pi.evalMonoidHom fun _ : V ↦ ℤˣ)

/-- The character of an edge: the product of the spins at its ends. -/
local notation "χE " e:max =>
  Sym2.lift (Subtype.mk (fun a b ↦ (χ₁ a) * χ₁ b) (fun _ _ ↦ mul_comm _ _)) (Subtype.val e)

/-- The graph of the edges on which the current `N` is positive. -/
local notation "𝔾 " N:max =>
  fromEdgeSet (Set.image Subtype.val (Set.ofPred fun e : F ↦ (N : F → ℕ) e ≠ 0))

/-- The two ends of an edge carrying current are connected. -/
theorem reachable_of_current_ne_zero {N : F → ℕ} {e : F} (he : N e ≠ 0) {a b : Option V}
    (ha : a ∈ e.val) (hb : b ∈ e.val) : (𝔾 N).Reachable a b := by
  rcases eq_or_ne a b with rfl | hab
  · exact .rfl
  refine Adj.reachable ((fromEdgeSet_adj _).2 ⟨⟨e, he, ?_⟩, hab⟩)
  exact ((Sym2.mem_and_mem_iff hab).1 ⟨ha, hb⟩)

/-- The source of a current is trivial on the configuration which flips the spins of a set `C`
avoiding the ghost, if no edge carrying current leaves `C`. -/
theorem character_current_flip [Fintype F] (k : F → ℕ) (C : Set (Option V))
    [DecidablePred (· ∈ C)] (hg : none ∉ C)
    (hC : ∀ e : F, k e ≠ 0 → ∀ a ∈ e.val, ∀ b ∈ e.val, a ∈ C → b ∈ C) :
    (∏ e, (χE e) ^ k e) (fun v ↦ if some v ∈ C then -1 else 1) = 1 := by
  have h1 (a : Option V) :
      (χ₁ a) (fun v ↦ if some v ∈ C then -1 else 1) = if a ∈ C then -1 else 1 := by
    cases a with
    | none => simp [hg]
    | some v => simp
  rw [prod_apply]
  refine prod_eq_one fun e _ ↦ ?_
  rw [pow_apply]
  rcases eq_or_ne (k e) 0 with h | h
  · rw [h, pow_zero]
  have key : ∀ x : Sym2 (Option V), (∀ a ∈ x, ∀ b ∈ x, a ∈ C → b ∈ C) →
      (Sym2.lift ⟨fun a b ↦ (χ₁ a) * χ₁ b, fun _ _ ↦ mul_comm _ _⟩ x)
        (fun v ↦ if some v ∈ C then -1 else 1) = 1 := by
    intro x
    induction x using Sym2.ind with
    | _ a b =>
      intro hx
      have hab : a ∈ C ↔ b ∈ C :=
        ⟨hx a (Sym2.mem_mk_left _ _) b (Sym2.mem_mk_right _ _),
          hx b (Sym2.mem_mk_right _ _) a (Sym2.mem_mk_left _ _)⟩
      rw [Sym2.lift_mk]
      dsimp only
      rw [mul_apply, h1, h1, if_congr hab rfl rfl, Int.units_mul_self]
  rw [key e.val (hC e h), one_pow]

/-- On the event that the sites not connected to `z` are `S`, no edge leaving `S` carries
current. -/
theorem cluster_ne_zero_imp {N : F → ℕ} {z : Option V} {S : Set (Option V)}
    (hS : ∀ u, u ∈ S ↔ ¬(𝔾 N).Reachable z u) {e : F} (he : N e ≠ 0) {a b : Option V}
    (ha : a ∈ e.val) (hb : b ∈ e.val) : a ∈ S ↔ b ∈ S := by
  have h := reachable_of_current_ne_zero he ha hb
  rw [hS, hS]
  exact not_congr ⟨fun hz ↦ hz.trans h, fun hz ↦ hz.trans h.symm⟩

/-- The event that the sites not connected to `z` are `S` does not depend on the current on the
edges inside `S`. -/
theorem cluster_congr {N N' : F → ℕ} {z : Option V} {S : Set (Option V)}
    (hN : ∀ e : F, (∀ a ∈ e.val, a ∈ S) ∨ N e = N' e)
    (hS : ∀ u, u ∈ S ↔ ¬(𝔾 N).Reachable z u) (u : Option V) :
    u ∈ S ↔ ¬(𝔾 N').Reachable z u := by
  have hz : z ∉ S := fun h ↦ (hS z).1 h .rfl
  -- edges with an end outside `S` carry the same current, and no edge leaves `S`
  have hstep (M M' : F → ℕ) (hM : ∀ e : F, M e ≠ 0 → (∃ a ∈ e.val, a ∉ S) →
      M' e ≠ 0 ∧ ∀ b ∈ e.val, b ∉ S) (v : Option V) (h : (𝔾 M).Reachable z v) :
      (𝔾 M').Reachable z v ∧ v ∉ S := by
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact ⟨.rfl, hz⟩
    | @tail b c _ hbc ih =>
      obtain ⟨⟨e, he, heq⟩, hne⟩ := (fromEdgeSet_adj _).1 hbc
      have hb : b ∈ e.val := heq ▸ Sym2.mem_mk_left _ _
      have hc : c ∈ e.val := heq ▸ Sym2.mem_mk_right _ _
      obtain ⟨he', hout⟩ := hM e he ⟨b, hb, ih.2⟩
      exact ⟨ih.1.trans (Adj.reachable ((fromEdgeSet_adj _).2 ⟨⟨e, he', heq⟩, hne⟩)),
        hout c hc⟩
  have hsame (e : F) (h : ∃ a ∈ e.val, a ∉ S) : N e = N' e :=
    (hN e).resolve_left fun hall ↦ by
      obtain ⟨a, ha, haS⟩ := h
      exact haS (hall a ha)
  have hclosed (e : F) (he : N e ≠ 0) (h : ∃ a ∈ e.val, a ∉ S) : ∀ b ∈ e.val, b ∉ S := by
    obtain ⟨a, ha, haS⟩ := h
    exact fun b hb ↦ (cluster_ne_zero_imp hS he ha hb).not.1 haS
  have h1 := hstep N N' fun e he h ↦ ⟨hsame e h ▸ he, hclosed e he h⟩
  have h2 := hstep N' N fun e he h ↦
    have he' : N e ≠ 0 := hsame e h ▸ he
    ⟨he', hclosed e he' h⟩
  refine ⟨fun hu h ↦ (h2 u h).2 hu, fun hu ↦ (hS u).2 fun h ↦ hu (h1 u h).1⟩

end Ising
