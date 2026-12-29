/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.ParityCheckGas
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

/-- **Contour representation with plus boundary.** Let `G` and `B` be preconnected, and `Q` sets of
edges which detect the edge boundaries: every boundary meets each of them evenly, and a set of edges
doing so is a boundary. Then the edge boundaries of the configurations which are `false` on `B` are
the sets of edges meeting every `q ∈ Q` evenly and containing no edge inside `B`, the latter
condition written as one point checks. -/
theorem sum_prod_edgeBoundary_eq_sum_even {R : Type*} [CommSemiring R] (hG : G.Preconnected)
    (hne : B.Nonempty) (hB : (G.induce (B : Set V)).Preconnected) (Q : Finset (Finset (Sym2 V)))
    (heven : ∀ q ∈ Q, ∀ g : V → Bool, Even #(q ∩ ∂ g))
    (hexact : ∀ F ⊆ G.edgeFinset, (∀ q ∈ Q, Even #(q ∩ F)) → ∃ g : V → Bool, F = ∂ g)
    (z : Sym2 V → R) :
    ∑ f : V → Bool with ∀ b ∈ B, f b = false, ∏ e ∈ ∂ f, z e =
      ∑ F : Finset (Sym2 V) with ∀ q ∈ Q ∪ ({e | ¬(e ∈ G.edgeFinset ∧ ¬∀ v ∈ e, v ∈ B)} :
        Finset (Sym2 V)).image (fun e ↦ {e}), Even #(q ∩ F), ∏ e ∈ F, z e := by
  have hout (f : V → Bool) (hf : ∀ b ∈ B, f b = false) (e : Sym2 V) (he : e ∈ ∂ f) :
      e ∈ G.edgeFinset ∧ ¬∀ v ∈ e, v ∈ B := by
    refine ⟨(mem_filter.1 he).1, fun h ↦ (mem_filter.1 he).2 ?_⟩
    induction e using Sym2.ind with
    | _ u w => simp [hf u (h u (Sym2.mem_mk_left _ _)), hf w (h w (Sym2.mem_mk_right _ _))]
  refine sum_bij (fun f _ ↦ ∂ f) (fun f hf ↦ mem_filter.2 ⟨mem_univ _, fun q hq ↦ ?_⟩)
    (fun f hf g hg h ↦ G.injOn_edgeBoundary_contour B hG hne (mem_filter.1 hf).2
      (mem_filter.1 hg).2 h) (fun F hF ↦ ?_) fun _ _ ↦ rfl
  · rcases mem_union.1 hq with hq | hq
    · exact heven q hq f
    obtain ⟨e, he, rfl⟩ := mem_image.1 hq
    rw [singleton_inter_of_notMem fun h ↦ (mem_filter.1 he).2 (hout f (mem_filter.1 hf).2 e h),
      card_empty]
    exact Even.zero
  have hF' := (mem_filter.1 hF).2
  have hsub (e : Sym2 V) (he : e ∈ F) : e ∈ G.edgeFinset ∧ ¬∀ v ∈ e, v ∈ B := by
    by_contra h
    have := hF' {e} (mem_union_right _ (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, h⟩)))
    simp [singleton_inter_of_mem he] at this
  obtain ⟨g, rfl⟩ := hexact F (fun e he ↦ (hsub e he).1) fun q hq ↦ hF' q (mem_union_left _ hq)
  obtain ⟨b, hb⟩ := hne
  have hconst (v : V) (hv : v ∈ B) : g v = g b := by
    have h := (reachable_iff_reflTransGen _ _).1 (hB ⟨b, hb⟩ ⟨v, hv⟩)
    suffices ∀ w : (B : Set V), ReflTransGen (G.induce (B : Set V)).Adj ⟨b, hb⟩ w →
        g w.val = g b from this _ h
    intro w hw
    induction hw with
    | @tail u w _ huw ih =>
      refine Eq.trans ?_ ih
      by_contra hn
      refine (hsub s(u.val, w.val) (mem_filter.2 ⟨by simpa using huw, ?_⟩)).2 ?_
      · simpa using Ne.symm hn
      · simp
    | refl => rfl
  have hbdry : (∂ fun v ↦ g v ^^ g b) = ∂ g := by
    refine filter_congr fun e _ ↦ not_congr ?_
    induction e using Sym2.ind with
    | _ u w => simp
  exact ⟨fun v ↦ g v ^^ g b, mem_filter.2 ⟨mem_univ _, fun v hv ↦ by simp [hconst v hv]⟩, hbdry⟩

/-- **No zeros at low temperature, with plus boundary**, in the setting of
`sum_prod_edgeBoundary_eq_sum_even`. Suppose that every edge shares a set of `Q` with at most `Δ`
others, give the edge `e` the weight `z e` if its ends disagree, and let `‖z e‖ ≤ t` with
`16 (Δ + 1)² t ≤ 1`. Then the sum over the configurations which are `false` on `B` has norm between
`exp (-8 t |E|)` and `exp (4 t |E|)`, where `E` is the set of edges. -/
theorem norm_sum_prod_edgeBoundary_bounds {R : Type*} [NormedCommRing R] [NormOneClass R]
    (hG : G.Preconnected) (hne : B.Nonempty) (hB : (G.induce (B : Set V)).Preconnected)
    (Q : Finset (Finset (Sym2 V))) (heven : ∀ q ∈ Q, ∀ g : V → Bool, Even #(q ∩ ∂ g))
    (hexact : ∀ F ⊆ G.edgeFinset, (∀ q ∈ Q, Even #(q ∩ F)) → ∃ g : V → Bool, F = ∂ g)
    [DecidableRel (fromRel fun a b : Sym2 V ↦ ∃ q ∈ Q, a ∈ q ∧ b ∈ q).Adj] {Δ : ℕ}
    (hΔ : ∀ e, (fromRel fun a b : Sym2 V ↦ ∃ q ∈ Q, a ∈ q ∧ b ∈ q).degree e ≤ Δ)
    (z : Sym2 V → R) {t : ℝ} (ht0 : 0 ≤ t) (ht : 16 * ((Δ : ℝ) + 1) ^ 2 * t ≤ 1)
    (hz : ∀ e, ‖z e‖ ≤ t) :
    Real.exp (-(8 * t * #G.edgeFinset)) ≤
        ‖∑ f : V → Bool with ∀ b ∈ B, f b = false, ∏ e ∈ ∂ f, z e‖ ∧
      ‖∑ f : V → Bool with ∀ b ∈ B, f b = false, ∏ e ∈ ∂ f, z e‖ ≤
        Real.exp (4 * t * #G.edgeFinset) := by
  classical
  set D : Finset (Sym2 V) := {e | ¬(e ∈ G.edgeFinset ∧ ¬∀ v ∈ e, v ∈ B)} with hD
  set Q' := Q ∪ D.image fun e ↦ {e} with hQ'
  have hrel (a b : Sym2 V) (hab : a ≠ b) (h : ∃ q ∈ Q', a ∈ q ∧ b ∈ q) :
      ∃ q ∈ Q, a ∈ q ∧ b ∈ q := by
    obtain ⟨q, hq, ha, hb⟩ := h
    rcases mem_union.1 hq with hq | hq
    · exact ⟨q, hq, ha, hb⟩
    obtain ⟨c, -, rfl⟩ := mem_image.1 hq
    exact absurd ((mem_singleton.1 ha).trans (mem_singleton.1 hb).symm) hab
  have hdeg (e : Sym2 V) : (fromRel fun a b : Sym2 V ↦ ∃ q ∈ Q', a ∈ q ∧ b ∈ q).degree e ≤ Δ := by
    refine le_trans (degree_le_of_le fun a b hab ↦ ?_) (hΔ e)
    obtain ⟨hne, h | h⟩ := (fromRel_adj _ _ _).1 hab
    · exact (fromRel_adj _ _ _).2 ⟨hne, .inl (hrel a b hne h)⟩
    · exact (fromRel_adj _ _ _).2 ⟨hne, .inr (hrel b a hne.symm h)⟩
  have hN : (#{e | {e} ∉ Q'} : ℝ) ≤ #G.edgeFinset := by
    refine Nat.cast_le.2 (card_le_card fun e he ↦ by_contra fun h ↦ (mem_filter.1 he).2 ?_)
    exact mem_union_right _ (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, fun h' ↦ h h'.1⟩))
  have h := Finset.norm_sum_prod_even_bounds (Q := Q') z hdeg ht0 ht hz
  have htE := mul_le_mul_of_nonneg_left hN ht0
  have hZ : (∑ f : V → Bool with ∀ b ∈ B, f b = false, ∏ e ∈ ∂ f, z e) =
      ∑ F : Finset (Sym2 V) with ∀ q ∈ Q', Even #(q ∩ F), ∏ e ∈ F, z e :=
    (G.sum_prod_edgeBoundary_eq_sum_even B hG hne hB Q heven hexact z).trans
      (sum_congr (by congr) fun _ _ ↦ rfl)
  rw [hZ]
  exact ⟨(Real.exp_le_exp.2 (by linarith)).trans h.1,
    h.2.trans (Real.exp_le_exp.2 (by linarith))⟩

/-- With all weights zero only the configuration without disagreeing edges survives. -/
theorem sum_prod_edgeBoundary_zero {R : Type*} [CommSemiring R] (hG : G.Preconnected)
    (hne : B.Nonempty) :
    ∑ f : V → Bool with ∀ b ∈ B, f b = false, ∏ _e ∈ ∂ f, (0 : R) = 1 := by
  have hempty : (∂ fun _ : V ↦ false) = ∅ := by
    refine filter_eq_empty_iff.2 fun e _ ↦ not_not.2 ?_
    induction e using Sym2.ind with
    | _ a b => simp
  have h0 : (fun _ : V ↦ false) ∈ univ.filter fun f : V → Bool ↦ ∀ b ∈ B, f b = false :=
    mem_filter.2 ⟨mem_univ _, fun _ _ ↦ rfl⟩
  refine (sum_eq_single_of_mem _ h0 fun f hf hf0 ↦ ?_).trans (by rw [hempty, prod_empty])
  obtain ⟨e, he⟩ : (∂ f).Nonempty := by
    refine nonempty_of_ne_empty fun h ↦ hf0 ?_
    exact G.injOn_edgeBoundary_contour B hG hne (mem_filter.1 hf).2 (mem_filter.1 h0).2
      (h.trans hempty.symm)
  exact prod_eq_zero he rfl

/-- The disagreeing edges of a configuration made of copies, `false` elsewhere, are the copies of
the disagreeing edges. -/
private lemma edgeBoundary_eq_biUnion_image {J W : Type*} [Fintype J] [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (C : Finset W) (φ : J → W → V)
    (hadj : ∀ j a b, G.Adj (φ j a) (φ j b) ↔ H.Adj a b)
    (hleave : ∀ j a v, G.Adj (φ j a) v → (∀ b, φ j b ≠ v) → a ∈ C) {F : J → W → Bool}
    {g : V → Bool} (hF : ∀ j, ∀ c ∈ C, F j c = false) (hg : ∀ j a, g (φ j a) = F j a)
    (hout : ∀ v, (∀ j a, φ j a ≠ v) → g v = false) :
    ∂ g = univ.biUnion fun j ↦
      (H.edgeFinset.filter fun e ↦ ¬(e.map (F j)).IsDiag).image (Sym2.map (φ j)) := by
  classical
  have key (u v : V) (huv : G.Adj u v) (hu : g u = true) (hv : g v = false) :
      ∃ j, s(u, v) ∈
        (H.edgeFinset.filter fun e ↦ ¬(e.map (F j)).IsDiag).image (Sym2.map (φ j)) := by
    obtain ⟨j, a, rfl⟩ : ∃ j a, φ j a = u := by
      by_contra! h
      exact Bool.false_ne_true ((hout u h).symm.trans hu)
    have ha : F j a = true := (hg j a).symm.trans hu
    obtain ⟨b, rfl⟩ : ∃ b, φ j b = v := by
      by_contra! h
      exact Bool.false_ne_true ((hF j a (hleave j a v huv h)).symm.trans ha)
    refine ⟨j, mem_image.2 ⟨s(a, b), mem_filter.2 ⟨?_, ?_⟩, Sym2.map_mk ..⟩⟩
    · exact mem_edgeFinset.2 ((hadj j a b).1 huv)
    · simp [ha, (hg j b).symm.trans hv]
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_biUnion, mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.map_mk, Sym2.mk_isDiag_iff]
    constructor
    · rintro ⟨huv, hne⟩
      cases hu : g u <;> cases hv : g v <;> simp only [hu, hv, not_true] at hne
      · obtain ⟨j, hj⟩ := key v u huv.symm hv hu
        exact ⟨j, mem_univ _, Sym2.eq_swap (a := v) ▸ hj⟩
      · obtain ⟨j, hj⟩ := key u v huv hu hv
        exact ⟨j, mem_univ _, hj⟩
    · rintro ⟨j, -, he⟩
      obtain ⟨e, he, h⟩ := mem_image.1 he
      induction e using Sym2.ind with
      | _ a b =>
        obtain ⟨hab, hne⟩ := mem_filter.1 he
        rw [Sym2.map_mk, Sym2.mk_isDiag_iff] at hne
        rw [Sym2.map_mk] at h
        have hab' := (hadj j a b).2 (mem_edgeFinset.1 hab)
        rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hab', by rwa [hg, hg]⟩
        · exact ⟨hab'.symm, by rw [hg, hg]; exact Ne.symm hne⟩

omit [DecidableEq V] in
/-- The weight of a configuration made of copies, `false` elsewhere, is the product of the
weights of the copies. -/
private lemma prod_edgeBoundary_extend {R J W : Type*} [CommMonoid R] [Fintype J] [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (C : Finset W) (φ : J → W → V)
    (hφ : Function.Injective fun p : J × W ↦ φ p.1 p.2)
    (hadj : ∀ j a b, G.Adj (φ j a) (φ j b) ↔ H.Adj a b)
    (hleave : ∀ j a v, G.Adj (φ j a) v → (∀ b, φ j b ≠ v) → a ∈ C) {F : J → W → Bool}
    {g : V → Bool} (hF : ∀ j, ∀ c ∈ C, F j c = false) (hg : ∀ j a, g (φ j a) = F j a)
    (hout : ∀ v, (∀ j a, φ j a ≠ v) → g v = false) {z : Sym2 V → R} {w : Sym2 W → R}
    (hzw : ∀ j e, z (e.map (φ j)) = w e) :
    ∏ e ∈ ∂ g, z e = ∏ j, ∏ e ∈ H.edgeFinset with ¬(e.map (F j)).IsDiag, w e := by
  classical
  have hinj (j : J) : Function.Injective (φ j) := fun a b h ↦
    (Prod.ext_iff.1 (@hφ (j, a) (j, b) h)).2
  have hdisj : ((univ : Finset J) : Set J).PairwiseDisjoint fun j ↦
      (H.edgeFinset.filter fun e ↦ ¬(e.map (F j)).IsDiag).image (Sym2.map (φ j)) := by
    refine fun i _ j _ hij ↦ Finset.disjoint_left.2 fun e hi hj ↦ hij ?_
    obtain ⟨e₁, -, rfl⟩ := mem_image.1 hi
    obtain ⟨e₂, -, h⟩ := mem_image.1 hj
    induction e₁ using Sym2.ind with
    | _ a b =>
      have ha : φ i a ∈ e₂.map (φ j) := by rw [h]; exact Sym2.mem_mk_left _ _
      obtain ⟨c, -, hc⟩ := Sym2.mem_map.1 ha
      exact (Prod.ext_iff.1 (@hφ (j, c) (i, a) hc)).1.symm
  rw [G.edgeBoundary_eq_biUnion_image H C φ hadj hleave hF hg hout, prod_biUnion hdisj]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [prod_image ((Sym2.map.injective (hinj j)).injOn)]
  exact prod_congr rfl fun e _ ↦ hzw j e

/-- **Partition functions with plus boundary are supermultiplicative.** Let `J` disjoint copies of a
graph `H` with boundary `C` sit in `G`, so that a copy is left only from `C` and meets `B` only in
`C`, and let the edge weights, nonnegative on `G`, agree on the copies. Then the partition function
of `G`
with plus boundary `B` is at least the product of those of the copies. -/
theorem pow_sum_prod_edgeBoundary_le {R J W : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] [Fintype J] [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (C : Finset W) (φ : J → W → V)
    (hφ : Function.Injective fun p : J × W ↦ φ p.1 p.2)
    (hadj : ∀ j a b, G.Adj (φ j a) (φ j b) ↔ H.Adj a b)
    (hleave : ∀ j a v, G.Adj (φ j a) v → (∀ b, φ j b ≠ v) → a ∈ C)
    (hB : ∀ j a, φ j a ∈ B → a ∈ C) {z : Sym2 V → R} {w : Sym2 W → R} (hz : ∀ e, 0 ≤ z e)
    (hzw : ∀ j e, z (e.map (φ j)) = w e) :
    (∑ f : W → Bool with ∀ c ∈ C, f c = false,
        ∏ e ∈ H.edgeFinset with ¬(e.map f).IsDiag, w e) ^ Fintype.card J ≤
      ∑ g : V → Bool with ∀ b ∈ B, g b = false, ∏ e ∈ ∂ g, z e := by
  classical
  set S := univ.filter fun f : W → Bool ↦ ∀ c ∈ C, f c = false with hS
  set ext : (J → W → Bool) → V → Bool := fun F ↦
    Function.extend (fun p : J × W ↦ φ p.1 p.2) (fun p ↦ F p.1 p.2) fun _ ↦ false
  have hext (F : J → W → Bool) (j : J) (a : W) : ext F (φ j a) = F j a :=
    hφ.extend_apply _ _ (j, a)
  have hinj : Set.InjOn ext (Fintype.piFinset fun _ : J ↦ S) := fun F _ F' _ h ↦ by
    funext j a
    rw [← hext F j a, ← hext F' j a, h]
  have hmaps : (Fintype.piFinset fun _ : J ↦ S).image ext ⊆
      univ.filter fun g ↦ ∀ b ∈ B, g b = false := by
    refine image_subset_iff.2 fun F hF ↦ mem_filter.2 ⟨mem_univ _, fun b hb ↦ ?_⟩
    by_cases h : ∃ p : J × W, φ p.1 p.2 = b
    · obtain ⟨⟨j, a⟩, rfl⟩ := h
      rw [hext]
      exact (mem_filter.1 (Fintype.mem_piFinset.1 hF j)).2 a (hB j a hb)
    · exact Function.extend_apply' _ _ _ h
  rw [← card_univ, ← prod_const, prod_univ_sum]
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hmaps fun g _ _ ↦
    prod_nonneg fun e _ ↦ hz e)
  rw [sum_image hinj]
  refine sum_congr rfl fun F hF ↦ ?_
  have hF' (j : J) : ∀ c ∈ C, F j c = false := (mem_filter.1 (Fintype.mem_piFinset.1 hF j)).2
  exact (G.prod_edgeBoundary_extend H C φ hφ hadj hleave (F := F) (g := ext F) hF' (hext F)
    (fun v hv ↦ Function.extend_apply' _ _ _ fun ⟨p, hp⟩ ↦ hv p.1 p.2 hp) hzw).symm

end SimpleGraph
