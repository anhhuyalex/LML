/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The Peierls estimate on a finite graph

The ferromagnetic Ising model with coupling `β` on a finite graph `G`, with the spins of a set
`B` fixed to `+1`, gives a configuration `σ` the weight `exp (-2 β |∂σ|)`, where `∂σ` is the set
of edges with disagreeing ends. If the spin at `x` is `-1`, the region around `x` not connected to
`B` outside the minus cluster of `x` is a contour: it and its complement are connected and all its
boundary edges are disagreeing. Flipping it gains the factor `exp (-2 β |boundary|)`.

## Main results

* `SimpleGraph.sum_minus_le_sum_contour_mul`: the Peierls estimate, for every real `β`.
* `SimpleGraph.injOn_edgeBoundary_contour`: a contour is determined by its boundary.

## References

* R. Peierls, *On Ising's model of ferromagnetism*, Proc. Cambridge Philos. Soc. 32 (1936).
* R. B. Griffiths, Phys. Rev. 136 (1964), A437–A439.
* S. Friedli, Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press
  (2017), Section 3.7.2.
-/

public section

open Finset Real Relation

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

omit [Fintype V] [DecidableEq V] in
/-- A set `s` is preconnected if every subset containing `b ∈ s` and closed under adjacency
within `s` contains `s`. -/
private lemma preconnected_induce_of_forall_closed {s : Set V} {b : V} (hb : b ∈ s)
    (h : ∀ T : Set V, b ∈ T → (∀ u ∈ T, ∀ v ∈ s, G.Adj u v → v ∈ T) → s ⊆ T) :
    (G.induce s).Preconnected := by
  have key : ∀ v : s, (G.induce s).Reachable ⟨b, hb⟩ v := by
    intro v
    have := h {w | ∃ hw : w ∈ s, (G.induce s).Reachable ⟨b, hb⟩ ⟨w, hw⟩} ⟨hb, .rfl⟩
      (fun u ⟨hu, hreach⟩ w hw huw ↦ ⟨hw, hreach.trans
        (Adj.reachable (show (G.induce s).Adj ⟨u, hu⟩ ⟨w, hw⟩ from huw))⟩) v.property
    exact this.2
  exact fun u v ↦ (key u).symm.trans (key v)

omit [Fintype V] [DecidableEq V] in
/-- In a preconnected graph a set containing a vertex, closed under adjacency, contains all. -/
private lemma eq_univ_of_closed (hG : G.Preconnected) {W : Set V} {a : V} (ha : a ∈ W)
    (h : ∀ u ∈ W, ∀ v, G.Adj u v → v ∈ W) (b : V) : b ∈ W := by
  obtain ⟨p⟩ := hG a b
  induction p with
  | nil => exact ha
  | cons huv _ ih => exact ih (h _ ha _ huv)

/-- `f` is a contour around `x`: the region `{f = true}` contains `x` and misses `B`, and both it
and its complement are connected. -/
@[expose] def IsContour (B : Finset V) (x : V) (f : V → Bool) : Prop :=
  f x = true ∧ (∀ b ∈ B, f b = false) ∧ (G.induce {v | f v = true}).Preconnected ∧
    (G.induce {v | f v = false}).Preconnected

variable [DecidableRel G.Adj] (B : Finset V)

/-- The edges of `G` whose ends get different values under `f`. -/
local notation "∂ " f:max => (G.edgeFinset.filter fun e ↦ ¬Sym2.IsDiag (Sym2.map f e))

/-- The contours around `x`. -/
local notation "Γ " x:max => (univ.filter fun f : V → Bool ↦ IsContour G B x f)

/-- The configurations with plus spins on `B`. -/
local notation "Ω" =>
  (Fintype.piFinset (Finset.piecewise B (fun _ ↦ ({1} : Finset ℤˣ)) fun _ ↦ Finset.univ))

private lemma mem_boundary_configurations {σ : V → ℤˣ} : σ ∈ Ω ↔ ∀ b ∈ B, σ b = 1 := by
  refine Fintype.mem_piFinset.trans (forall_congr' fun v ↦ ?_)
  by_cases h : v ∈ B <;> simp [Finset.piecewise, h, Int.units_eq_one_or]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Let `O` be the set reached from `B` avoiding `C`, where `C` is connected from `x` by the steps
`r`. Then the complement of `O` is preconnected. -/
private lemma preconnected_compl_of_reach (hG : G.Preconnected) {C O : V → Prop} {x : V}
    {r : V → V → Prop} (hr : ∀ a c, r a c → G.Adj a c)
    (hC : ∀ v, C v → ReflTransGen r x v) (hCr : ∀ v, ReflTransGen r x v → C v)
    (hOC : ∀ v, O v → ¬C v) (hOstep : ∀ a c, O a → G.Adj a c → ¬C c → O c) :
    (G.induce {v | ¬O v}).Preconnected := by
  have hxO : ¬O x := fun h ↦ hOC x h (hCr x .refl)
  refine G.preconnected_induce_of_forall_closed (b := x) hxO fun T hxT hT v hv ↦ ?_
  have hCT (w : V) (hw : C w) : w ∈ T := by
    have := hC w hw
    clear hw
    induction this with
    | refl => exact hxT
    | tail hab h ih => exact hT _ ih _ (fun hO' ↦ hOC _ hO' (hCr _ (hab.tail h))) (hr _ _ h)
  by_contra hvT
  have hW := G.eq_univ_of_closed hG (W := {w | ¬O w ∧ w ∉ T}) ⟨hv, hvT⟩
    (fun u hu w huw ↦ by
      have huC : ¬C u := fun h ↦ hu.2 (hCT u h)
      have hwO : ¬O w := fun h ↦ hu.1 (hOstep w u h huw.symm huC)
      exact ⟨hwO, fun hwT ↦ hu.2 (hT w hwT u hu.1 huw.symm)⟩) x
  exact hW.2 hxT

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- The set reached from a preconnected set `B` by steps along edges is preconnected. -/
private lemma preconnected_reach {B : Set V} (hB : (G.induce B).Preconnected) {b₀ : V}
    (hb₀ : b₀ ∈ B) {r : V → V → Prop} (hr : ∀ a c, r a c → G.Adj a c) :
    (G.induce {v | ∃ b ∈ B, ReflTransGen r b v}).Preconnected := by
  refine G.preconnected_induce_of_forall_closed (b := b₀) ⟨b₀, hb₀, .refl⟩ fun T hbT hT v hv ↦ ?_
  have hBT (b : V) (hb : b ∈ B) : b ∈ T := by
    obtain ⟨p⟩ := hB ⟨b₀, hb₀⟩ ⟨b, hb⟩
    have key : ∀ {u w : B}, (G.induce B).Walk u w → u.val ∈ T → w.val ∈ T := by
      intro u w p
      induction p with
      | nil => exact id
      | @cons a c d hac _ ih =>
        exact fun ha ↦ ih (hT _ ha _ ⟨c.val, c.property, .refl⟩ hac)
    exact key p hbT
  obtain ⟨b, hb, h⟩ := hv
  induction h with
  | refl => exact hBT b hb
  | tail hbc h ih => exact hT _ ih _ ⟨b, hb, hbc.tail h⟩ (hr _ _ h)

open scoped Classical in
/-- **A minus spin is surrounded by a contour** all of whose boundary edges disagree. -/
private lemma exists_contour (hG : G.Preconnected) (hB : (G.induce (B : Set V)).Preconnected)
    (hne : B.Nonempty) {σ : V → ℤˣ} (hσ : ∀ b ∈ B, σ b = 1) {x : V} (hx : σ x = -1) :
    ∃ f ∈ Γ x, ∂ f ⊆ ∂ σ := by
  classical
  set C : V → Prop := ReflTransGen (fun a c ↦ G.Adj a c ∧ σ c = -1) x with hC
  set O : V → Prop := fun v ↦ ∃ b ∈ B, ReflTransGen (fun a c ↦ G.Adj a c ∧ ¬C c) b v with hO
  have hCσ (v : V) (hv : C v) : σ v = -1 := by
    induction hv with
    | refl => exact hx
    | tail _ h _ => exact h.2
  have hBC (b : V) (hb : b ∈ B) : ¬C b := fun h ↦ by
    have := (hCσ b h).symm.trans (hσ b hb)
    exact absurd this (by decide)
  have hOB (b : V) (hb : b ∈ B) : O b := ⟨b, hb, .refl⟩
  have hOstep (a c : V) (ha : O a) (hac : G.Adj a c) (hc : ¬C c) : O c := by
    obtain ⟨b, hb, h⟩ := ha
    exact ⟨b, hb, h.tail ⟨hac, hc⟩⟩
  have hOC (v : V) (hv : O v) : ¬C v := by
    obtain ⟨b, hb, h⟩ := hv
    induction h with
    | refl => exact hBC b hb
    | tail _ h _ => exact h.2
  refine ⟨fun v ↦ decide (¬O v), mem_filter.2 ⟨mem_univ _, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact decide_eq_true fun h ↦ hOC x h .refl
  · exact fun b hb ↦ decide_eq_false (not_not_intro (hOB b hb))
  · have hs : {v | decide (¬O v) = true} = {v | ¬O v} := by simp
    rw [hs]
    exact G.preconnected_compl_of_reach hG (x := x) (C := C) (r := fun a c ↦ G.Adj a c ∧ σ c = -1)
      (fun _ _ h ↦ h.1) (fun _ h ↦ h) (fun _ h ↦ h) hOC hOstep
  · have hs : {v | decide (¬O v) = false} = {v | O v} := by simp
    rw [hs]
    obtain ⟨b₀, hb₀⟩ := hne
    exact G.preconnected_reach (B := (B : Set V)) hB (b₀ := b₀) hb₀
      (r := fun a c ↦ G.Adj a c ∧ ¬C c) fun _ _ h ↦ h.1
  · intro e
    induction e using Sym2.ind with
    | _ u w =>
      simp only [mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.map_mk, Sym2.mk_isDiag_iff,
        decide_eq_decide, not_iff_not]
      refine fun ⟨huw, h⟩ ↦ ⟨huw, fun hs ↦ h ?_⟩
      have key (a c : V) (hac : G.Adj a c) (hs : σ a = σ c) (ha : ¬O a) : ¬O c := fun hc ↦ by
        by_cases haC : C a
        · exact hOC c hc (haC.tail ⟨hac, hs ▸ hCσ a haC⟩)
        · exact ha (hOstep c a hc hac.symm haC)
      exact ⟨fun hu ↦ by_contra fun hw ↦ key w u huw.symm hs.symm hw hu,
        fun hw ↦ by_contra fun hu ↦ key u w huw hs hu hw⟩

omit [DecidableEq V] in
/-- Flipping the spins inside a contour whose boundary edges disagree removes exactly those
edges from the set of disagreeing edges. -/
private lemma card_disagree_flip {σ : V → ℤˣ} {f : V → Bool} (h : ∂ f ⊆ ∂ σ) :
    (∂ (fun v ↦ if f v then -σ v else σ v)).card + (∂ f).card = (∂ σ).card := by
  classical
  have : ∂ (fun v ↦ if f v then -σ v else σ v) = ∂ σ \ ∂ f := by
    ext e
    induction e using Sym2.ind with
    | _ u w =>
      have hsub := @h s(u, w)
      simp only [mem_sdiff, mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.map_mk,
        Sym2.mk_isDiag_iff] at hsub ⊢
      have key : ∀ a b : ℤˣ, ∀ p q : Bool, (¬p = q → ¬a = b) →
          ((¬(if p then -a else a) = if q then -b else b) ↔ ¬a = b ∧ p = q) := by decide
      by_cases huw : G.Adj u w
      · have := key (σ u) (σ w) (f u) (f w) fun hf ↦ (hsub ⟨huw, hf⟩).2
        simp only [huw, true_and, not_not]
        exact this
      · simp [huw]
  rw [this]
  exact card_sdiff_add_card_eq_card h

open scoped Classical in
/-- **The Peierls estimate.** The weight of the configurations with `σ x = -1` is at most the sum
of `exp (-2 β |∂f|)` over the contours `f` around `x`, times the total weight. -/
theorem sum_minus_le_sum_contour_mul (hG : G.Preconnected)
    (hB : (G.induce (B : Set V)).Preconnected) (hne : B.Nonempty) (β : ℝ) (x : V) :
    ∑ σ ∈ Ω with σ x = -1, exp (-(2 * β) * (∂ σ).card) ≤
      (∑ f ∈ Γ x, exp (-(2 * β) * (∂ f).card)) * ∑ σ ∈ Ω, exp (-(2 * β) * (∂ σ).card) := by
  classical
  have hex (σ : V → ℤˣ) (hσ : σ ∈ (Ω).filter fun σ ↦ σ x = -1) : ∃ f ∈ Γ x, ∂ f ⊆ ∂ σ := by
    rw [mem_filter, mem_boundary_configurations] at hσ
    exact G.exists_contour B hG hB hne hσ.1 hσ.2
  choose! c hc hsub using hex
  rw [← sum_fiberwise_of_maps_to hc, sum_mul]
  refine sum_le_sum fun f hf ↦ ?_
  set Φ : (V → ℤˣ) → V → ℤˣ := fun σ v ↦ if f v then -σ v else σ v with hΦ
  have hinv : Function.Involutive Φ := fun σ ↦ by
    funext v
    simp only [hΦ]
    split_ifs <;> simp
  have hfB : ∀ b ∈ B, f b = false := (mem_filter.1 hf).2.2.1
  set T := ((Ω).filter fun σ ↦ σ x = -1).filter fun σ ↦ c σ = f
  have hmaps : T.image Φ ⊆ Ω := by
    intro τ hτ
    obtain ⟨σ, hσ, rfl⟩ := mem_image.1 hτ
    rw [mem_filter, mem_filter, mem_boundary_configurations] at hσ
    refine (mem_boundary_configurations B).2 fun b hb ↦ ?_
    simp only [hΦ, hfB b hb, Bool.false_eq_true, ite_false]
    exact hσ.1.1 b hb
  have hweight (σ) (hσ : σ ∈ T) : exp (-(2 * β) * (∂ σ).card) =
      exp (-(2 * β) * (∂ f).card) * exp (-(2 * β) * (∂ (Φ σ)).card) := by
    rw [mem_filter] at hσ
    have h := G.card_disagree_flip (hσ.2 ▸ hsub σ hσ.1)
    rw [← exp_add, ← mul_add, ← Nat.cast_add, add_comm, h]
  rw [sum_congr rfl hweight, ← mul_sum,
    ← sum_image (f := fun τ ↦ exp (-(2 * β) * (∂ τ).card)) hinv.injective.injOn]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ ↦ (exp_pos _).le) (exp_pos _).le

omit [DecidableEq V] in
/-- **A contour is determined by its boundary** in a preconnected graph. -/
theorem injOn_edgeBoundary_contour (hG : G.Preconnected) (hne : B.Nonempty) :
    Set.InjOn (fun f : V → Bool ↦ ∂ f) {f | ∀ b ∈ B, f b = false} := by
  intro f hf g hg h
  obtain ⟨b, hb⟩ := hne
  have key (u w : V) (huw : G.Adj u w) : (f u = g u) ↔ (f w = g w) := by
    have := Finset.ext_iff.1 h s(u, w)
    simp only [mem_filter, mem_edgeFinset, mem_edgeSet, huw, true_and, Sym2.map_mk,
      Sym2.mk_isDiag_iff] at this
    revert this
    cases f u <;> cases f w <;> cases g u <;> cases g w <;> simp
  funext v
  exact G.eq_univ_of_closed hG (W := {v | f v = g v}) (a := b)
    ((hf b hb).trans (hg b hb).symm) (fun u hu w huw ↦ (key u w huw).1 hu) v

end SimpleGraph
