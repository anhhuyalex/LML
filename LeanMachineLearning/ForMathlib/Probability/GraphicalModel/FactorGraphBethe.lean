/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.CountWithDensity
public import LeanMachineLearning.ForMathlib.Probability.GraphicalModel.FactorGraph
import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.ProdEdges

/-!
# Belief propagation and the Bethe formula on tree factor graphs

Krzakala–Zdeborová, Section 5.2. Part of the notes' derivation for a factor graph whose incidence
graph is a tree, obtained from the theory of pairwise models on trees (`PairwiseTree.lean`)
through `FactorGraph.lintegral_pairWeight_incidence`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal

namespace FactorGraph

universe u

variable {ι F Λ : Type u} [DecidableEq ι] [DecidableEq Λ] {scope : F → Finset ι}

omit [DecidableEq ι] [DecidableEq Λ] in
theorem lintegral_count_inl [Fintype Λ] (i : ι) (φ : State scope Λ (.inl i) → ℝ≥0∞) :
    ∫⁻ s : State scope Λ (.inl i), φ s ∂Measure.count = ∑ s : Λ, φ s := by
  let _ : Fintype (State scope Λ (.inl i)) := inferInstanceAs (Fintype Λ)
  exact lintegral_count_fintype φ

omit [DecidableEq Λ] in
theorem lintegral_count_inr [Fintype Λ] (a : F) (φ : State scope Λ (.inr a) → ℝ≥0∞) :
    ∫⁻ y : State scope Λ (.inr a), φ y ∂Measure.count = ∑ y : scope a → Λ, φ y :=
  lintegral_count_fintype φ

/-- Integrating a function of the local configuration `y` of a factor `a` against the agreement
weight with the state `s` of a variable `i` of its scope keeps the configurations with `y i = s`. -/
theorem lintegral_pairwiseEdgeWeight_inl_inr [Fintype Λ] {i : ι} {a : F} (h : i ∈ scope a)
    (s : Λ) (φ : State scope Λ (.inr a) → ℝ≥0∞) :
    ∫⁻ y : State scope Λ (.inr a), pairwiseEdgeWeight scope Λ (.inl i) (.inr a) s y * φ y
        ∂Measure.count = ∑ y : scope a → Λ, if y ⟨i, h⟩ = s then φ y else 0 := by
  rw [lintegral_count, tsum_fintype]
  refine sum_congr rfl fun y _ => ?_
  simp [pairwiseEdgeWeight, h]

/-- Integrating a function of the state `s` of a variable `i` of the scope of a factor `a` against
the agreement weight with the local configuration `y` evaluates it at `y i`. -/
theorem lintegral_pairwiseEdgeWeight_inr_inl [Finite Λ] {i : ι} {a : F} (h : i ∈ scope a)
    (y : scope a → Λ) (φ : State scope Λ (.inl i) → ℝ≥0∞) :
    ∫⁻ s : State scope Λ (.inl i), pairwiseEdgeWeight scope Λ (.inr a) (.inl i) y s * φ s
        ∂Measure.count = φ (y ⟨i, h⟩) := by
  have := Fintype.ofFinite Λ
  rw [lintegral_count, tsum_fintype]
  simp only [pairwiseEdgeWeight, h, dite_true, ite_mul, one_mul, zero_mul]
  exact (sum_ite_eq (s := univ) (y ⟨i, h⟩) fun x : Λ => φ x).trans
    (ite_eq_left_of_eq_true _ _ (eq_true (mem_univ _)))

/-- The total mass of a local message `q` from a factor `a` to a variable `i` of its scope, and its
marginal at `i`, in terms of the message `v` to the state of `i`. -/
private theorem lintegral_message_inr [Fintype Λ] {i : ι} {a : F} (h : i ∈ scope a)
    {q : State scope Λ (.inr a) → ℝ≥0∞} {v : Λ → ℝ≥0∞}
    (hv : ∀ s, v s = ∑ y : scope a → Λ, if y ⟨i, h⟩ = s then q y else 0) :
    ∫⁻ y, q y ∂Measure.count = ∑ s, v s ∧
      ∀ (c : ℝ≥0∞) (s : Λ), ∫⁻ y : State scope Λ (.inr a),
        pairwiseEdgeWeight scope Λ (.inl i) (.inr a) s y * (q y * c) ∂Measure.count = v s * c := by
  refine ⟨(lintegral_count_inr a _).trans ?_, fun c s => ?_⟩
  · simp only [hv]
    rw [sum_comm]
    simp
  · rw [lintegral_pairwiseEdgeWeight_inl_inr h s, hv, sum_mul]
    exact sum_congr rfl fun y _ => by rw [ite_mul, zero_mul]

omit [DecidableEq ι] [DecidableEq Λ] in
/-- An edge of the incidence graph joins a factor and a variable of its scope. To prove a statement
for every edge, prove it in the two orientations. -/
theorem incidence_adj_induction {P : ι ⊕ F → ι ⊕ F → Prop}
    (h1 : ∀ i a, i ∈ scope a → P (.inl i) (.inr a))
    (h2 : ∀ a i, i ∈ scope a → P (.inr a) (.inl i)) :
    ∀ v w, (incidence scope).Adj v w → P v w := by
  rintro (i | a) (j | b) h
  · exact absurd h not_incidence_adj_inl_inl
  · exact h1 i b (incidence_adj_inl_inr.1 h)
  · exact h2 a j (incidence_adj_inr_inl.1 h)
  · exact absurd h not_incidence_adj_inr_inr

section BeliefPropagation

variable (g : ι → Λ → ℝ≥0∞) (f : ∀ a, (scope a → Λ) → ℝ≥0∞)

/-- The belief propagation product of the pairwise model at a variable node `i` over the factors
`B`. -/
theorem bpProduct_pairwise_inl (m : ∀ v (_ : ι ⊕ F), State scope Λ v → ℝ≥0∞) (i : ι)
    (B : Finset F) (s : Λ) :
    SimpleGraph.bpProduct (pairwiseWeight scope g f) (pairwiseEdgeWeight scope Λ)
        (fun _ => Measure.count) m (.inl i) (B.map .inr) s =
      g i s * ∏ b ∈ B, ∫⁻ y : State scope Λ (.inr b),
        pairwiseEdgeWeight scope Λ (.inl i) (.inr b) s y * m (.inr b) (.inl i) y
          ∂Measure.count := by
  refine (SimpleGraph.bpProduct_apply (X := State scope Λ)).trans ?_
  rw [prod_map]
  rfl

/-- The belief propagation product of the pairwise model at a factor node `a` over the variables
`C`. -/
theorem bpProduct_pairwise_inr (m : ∀ v (_ : ι ⊕ F), State scope Λ v → ℝ≥0∞) (a : F)
    (C : Finset ι) (y : scope a → Λ) :
    SimpleGraph.bpProduct (pairwiseWeight scope g f) (pairwiseEdgeWeight scope Λ)
        (fun _ => Measure.count) m (.inr a) (C.map .inl) y =
      f a y * ∏ j ∈ C, ∫⁻ s : State scope Λ (.inl j),
        pairwiseEdgeWeight scope Λ (.inr a) (.inl j) y s * m (.inl j) (.inr a) s
          ∂Measure.count := by
  refine (SimpleGraph.bpProduct_apply (X := State scope Λ)).trans ?_
  rw [prod_map]
  rfl

variable [Fintype ι] [Fintype F] [DecidableEq F] [Fintype Λ] [Nonempty Λ]

omit [Nonempty Λ] in
/-- **The messages of the pairwise model of a factor graph.** Given the restricted partition
functions `R` and `V` satisfying the recursions, there are messages `m` of the pairwise model on the
incidence graph, a fixed point of the belief propagation update, which equal `R i a` from a
variable `i` to a factor `a`, and from `a` to `i` the local configurations weighted by `f` and the
other incoming messages. -/
theorem exists_pairwise_messages
    (R : ι → F → Λ → ℝ≥0∞) (V : F → ι → Λ → ℝ≥0∞)
    (hR : ∀ i a, i ∈ scope a → ∀ s,
      R i a s = g i s * ∏ b ∈ (univ.filter fun b => i ∈ scope b).erase a, V b i s)
    (hV : ∀ a i (h : i ∈ scope a) s, V a i s = ∑ y : scope a → Λ,
      if y ⟨i, h⟩ = s then f a y * ∏ j ∈ (univ : Finset (scope a)).erase ⟨i, h⟩, R j a (y j)
        else 0) :
    ∃ m : ∀ v (_ : ι ⊕ F), State scope Λ v → ℝ≥0∞,
      (∀ i a, i ∈ scope a → m (.inl i) (.inr a) = R i a) ∧
      (∀ a i (h : i ∈ scope a) (y : scope a → Λ), m (.inr a) (.inl i) y =
        f a y * ∏ j ∈ (univ : Finset (scope a)).erase ⟨i, h⟩, R j a (y j)) ∧
      ∀ v w, m v w = SimpleGraph.bpProduct (pairwiseWeight scope g f)
        (pairwiseEdgeWeight scope Λ) (fun _ => Measure.count) m v
          (((incidence scope).neighborFinset v).erase w) := by
  -- the messages of the pairwise model: `R` from a variable to a factor, and from a factor to
  -- a variable the local configurations weighted by `f` and the other incoming messages
  obtain ⟨m0, hm0a, hm0b⟩ : ∃ m0 : ∀ v (_ : ι ⊕ F), State scope Λ v → ℝ≥0∞,
      (∀ i a, m0 (.inl i) (.inr a) = R i a) ∧
      (∀ a i (h : i ∈ scope a) (y : scope a → Λ), m0 (.inr a) (.inl i) y =
        f a y * ∏ j ∈ (univ : Finset (scope a)).erase ⟨i, h⟩, R j a (y j)) :=
    ⟨fun v w => match v, w with
      | .inl i, .inr a => R i a
      | .inr a, .inl i => fun (y : scope a → Λ) => if h : i ∈ scope a then
          f a y * ∏ j ∈ (univ : Finset (scope a)).erase ⟨i, h⟩, R j a (y j) else 0
      | .inl _, .inl _ => fun _ => 0
      | .inr _, .inr _ => fun _ => 0, fun _ _ => rfl, fun a i h y => by simp [h]⟩
  -- they solve the equations on the edges, which gives a solution for all pairs of nodes
  suffices hsol : ∀ v w, (incidence scope).Adj v w →
      SimpleGraph.bpProduct (pairwiseWeight scope g f) (pairwiseEdgeWeight scope Λ)
        (fun _ => Measure.count) m0 v (((incidence scope).neighborFinset v).erase w) = m0 v w by
    obtain ⟨m, hmm, hm⟩ := SimpleGraph.exists_forall_eq_bpProduct hsol
    exact ⟨m, fun i a h => (hmm _ _ (incidence_adj_inl_inr.2 h)).trans (hm0a i a), fun a i h y =>
      (congrFun (hmm _ _ (incidence_adj_inr_inl.2 h)) y).trans (hm0b a i h y), hm⟩
  refine incidence_adj_induction (fun i a ha => ?_) fun a i h => ?_
  · have hN : ((incidence scope).neighborFinset (.inl i)).erase (.inr a) =
        ((univ.filter fun b => i ∈ scope b).erase a).map .inr := by
      rw [neighborFinset_incidence_inl, Finset.map_erase]
      rfl
    funext (s : Λ)
    rw [hN, bpProduct_pairwise_inl, hm0a, hR i a ha s]
    refine congrArg (g i s * ·) (prod_congr rfl fun b hb => ?_)
    have hb' : i ∈ scope b := (mem_filter.1 (mem_of_mem_erase hb)).2
    rw [lintegral_pairwiseEdgeWeight_inl_inr hb' s, hV b i hb' s]
    exact sum_congr rfl fun y _ => by rw [hm0b b i hb' y]
  · have hN : ((incidence scope).neighborFinset (.inr a)).erase (.inl i) =
        ((scope a).erase i).map .inl := by
      rw [neighborFinset_incidence_inr, Finset.map_erase]
      rfl
    funext (y : scope a → Λ)
    rw [hN, bpProduct_pairwise_inr, hm0b a i h y]
    refine congrArg (f a y * ·) ?_
    refine (prod_erase_attach (s := scope a) (fun j => ∫⁻ s : State scope Λ (.inl j),
      pairwiseEdgeWeight scope Λ (.inr a) (.inl j) y s * m0 (.inl j) (.inr a) s
        ∂Measure.count) ⟨i, h⟩).symm.trans ?_
    rw [← univ_eq_attach]
    refine prod_congr rfl fun j _ => ?_
    rw [lintegral_pairwiseEdgeWeight_inr_inl j.property y (fun s => m0 (.inl j) (.inr a) s), hm0a]

omit [DecidableEq F] [Nonempty Λ] in
/-- The vertex term of a variable `i` in the pairwise model of a factor graph, for messages whose
integrals against the agreement weight from each factor `a` are `ψ a`. -/
private theorem lintegral_bpProduct_pairwise_inl
    (η : ∀ v (_ : ι ⊕ F), State scope Λ v → ℝ≥0∞) (i : ι) (ψ : F → Λ → ℝ≥0∞)
    (hψ : ∀ a, i ∈ scope a → ∀ s : Λ, ∫⁻ y : State scope Λ (.inr a),
      pairwiseEdgeWeight scope Λ (.inl i) (.inr a) s y * η (.inr a) (.inl i) y
        ∂Measure.count = ψ a s) :
    ∫⁻ s : State scope Λ (.inl i), SimpleGraph.bpProduct (pairwiseWeight scope g f)
      (pairwiseEdgeWeight scope Λ) (fun _ => Measure.count) η (.inl i)
      ((incidence scope).neighborFinset (.inl i)) s ∂Measure.count =
      ∑ s, g i s * ∏ a ∈ univ.filter (fun a => i ∈ scope a), ψ a s := by
  rw [lintegral_count_inl (scope := scope) i]
  refine sum_congr rfl fun s _ => ?_
  rw [neighborFinset_incidence_inl, bpProduct_pairwise_inl]
  exact congrArg (g i s * ·) (prod_congr rfl fun a ha => hψ a (mem_filter.1 ha).2 s)

omit [DecidableEq F] [Nonempty Λ] in
/-- The vertex term of a factor `a` in the pairwise model of a factor graph, for messages which
equal `χ j` from each variable `j` of its scope. -/
private theorem lintegral_bpProduct_pairwise_inr
    (η : ∀ v (_ : ι ⊕ F), State scope Λ v → ℝ≥0∞) (a : F) (χ : ι → Λ → ℝ≥0∞)
    (hχ : ∀ j ∈ scope a, ∀ s : Λ, η (.inl j) (.inr a) s = χ j s) :
    ∫⁻ y : State scope Λ (.inr a), SimpleGraph.bpProduct (pairwiseWeight scope g f)
      (pairwiseEdgeWeight scope Λ) (fun _ => Measure.count) η (.inr a)
      ((incidence scope).neighborFinset (.inr a)) y ∂Measure.count =
      ∑ y : scope a → Λ, f a y * ∏ j : scope a, χ j (y j) := by
  rw [lintegral_count_inr a]
  refine sum_congr rfl fun y _ => ?_
  rw [neighborFinset_incidence_inr, bpProduct_pairwise_inr]
  refine congrArg (f a y * ·) ?_
  rw [← prod_attach (scope a), ← univ_eq_attach]
  refine prod_congr rfl fun j _ => ?_
  rw [lintegral_pairwiseEdgeWeight_inr_inl j.property y]
  exact hχ j j.property _

omit [DecidableEq F] [Fintype ι] [Fintype F] [Nonempty Λ] in
/-- The edge term of a variable `i` and a factor `a` in the pairwise model of a factor graph, in
both orientations. -/
private theorem lintegral_lintegral_incidence_edge
    (η : ∀ v (_ : ι ⊕ F), State scope Λ v → ℝ≥0∞) (i : ι) (a : F) (χ ψ : Λ → ℝ≥0∞)
    (hχ : ∀ s : Λ, η (.inl i) (.inr a) s = χ s)
    (hψ : ∀ s : Λ, ∫⁻ y : State scope Λ (.inr a),
      pairwiseEdgeWeight scope Λ (.inl i) (.inr a) s y * η (.inr a) (.inl i) y
        ∂Measure.count = ψ s) :
    ∫⁻ s : State scope Λ (.inl i), ∫⁻ y : State scope Λ (.inr a),
        η (.inl i) (.inr a) s * pairwiseEdgeWeight scope Λ (.inl i) (.inr a) s y *
          η (.inr a) (.inl i) y ∂Measure.count ∂Measure.count = ∑ s, χ s * ψ s ∧
      ∫⁻ y : State scope Λ (.inr a), ∫⁻ s : State scope Λ (.inl i),
        η (.inr a) (.inl i) y * pairwiseEdgeWeight scope Λ (.inr a) (.inl i) y s *
          η (.inl i) (.inr a) s ∂Measure.count ∂Measure.count = ∑ s, χ s * ψ s := by
  have h : ∫⁻ s : State scope Λ (.inl i), ∫⁻ y : State scope Λ (.inr a),
      η (.inl i) (.inr a) s * pairwiseEdgeWeight scope Λ (.inl i) (.inr a) s y *
        η (.inr a) (.inl i) y ∂Measure.count ∂Measure.count = ∑ s, χ s * ψ s := by
    rw [lintegral_count_inl (scope := scope) i]
    refine sum_congr rfl fun s _ => ?_
    rw [← hχ s, ← hψ s]
    exact (lintegral_congr fun y => mul_assoc _ _ _).trans
      (lintegral_const_mul _ Measurable.of_discrete)
  refine ⟨h, ?_⟩
  rw [← h, lintegral_lintegral_swap Measurable.of_discrete.aemeasurable]
  refine lintegral_congr fun s => lintegral_congr fun y => ?_
  rw [pairwiseEdgeWeight_symm (.inr a) (.inl i) y s]
  ring

/-- **The Bethe formula on a tree factor graph** (5.1), in the notation of the notes.

`R i a s` is the restricted partition function `Z^{i→a}(s)` of the subtree hanging from the
variable `i` away from the factor `a` and `V a i s` that of the subtree hanging from the factor `a`
away from `i`; they satisfy the recursions of the notes (`hR`, `hV`), and `χ`, `ψ` are their
normalizations, the messages of belief propagation. Then
`Z ∏_{i,a ∋ i} Z^{ia} = ∏_i Z^i ∏_a Z^a`, where `Z^{ia} = ∑ s, χ i a s * ψ a i s`,
`Z^i = ∑ s, g i s * ∏_{a ∋ i} ψ a i s`, `Z^a = ∑ y, f a y * ∏_{j ∈ a} χ j a (y j)` and `Z` is the
partition function of the factor graph. It is the pairwise Bethe formula
`SimpleGraph.IsTree.mul_prod_bpEdge_eq_prod_bpVertex` on the incidence graph. -/
theorem prod_edge_bethe_eq_prod_vertex_bethe (hG : (incidence scope).IsTree)
    (R : ι → F → Λ → ℝ≥0∞) (V : F → ι → Λ → ℝ≥0∞)
    (hR : ∀ i a, i ∈ scope a → ∀ s,
      R i a s = g i s * ∏ b ∈ (univ.filter fun b => i ∈ scope b).erase a, V b i s)
    (hV : ∀ a i (h : i ∈ scope a) s, V a i s = ∑ y : scope a → Λ,
      if y ⟨i, h⟩ = s then f a y * ∏ j ∈ (univ : Finset (scope a)).erase ⟨i, h⟩, R j a (y j) else 0)
    (hR0 : ∀ i a, i ∈ scope a → ∑ s, R i a s ≠ 0)
    (hV0 : ∀ a i, i ∈ scope a → ∑ s, V a i s ≠ 0)
    (χ : ι → F → Λ → ℝ≥0∞) (ψ : F → ι → Λ → ℝ≥0∞)
    (hχ : ∀ i a s, χ i a s = R i a s * (∑ s', R i a s')⁻¹)
    (hψ : ∀ a i s, ψ a i s = V a i s * (∑ s', V a i s')⁻¹) :
    (∑ x : ι → Λ, (∏ i, g i (x i)) * ∏ a, f a fun j => x j) *
        ∏ i, ∏ a ∈ univ.filter (fun a => i ∈ scope a), ∑ s, χ i a s * ψ a i s =
      (∏ i, ∑ s, g i s * ∏ a ∈ univ.filter (fun a => i ∈ scope a), ψ a i s) *
        ∏ a, ∑ y : scope a → Λ, f a y * ∏ j : scope a, χ j a (y j) := by
  obtain ⟨m, hma, hmb, hm⟩ := exists_pairwise_messages g f R V hR hV
  have hmass_a : ∀ i a, i ∈ scope a →
      ∫⁻ s, m (.inl i) (.inr a) s ∂Measure.count = ∑ s, R i a s := by
    intro i a h
    rw [hma i a h]
    exact lintegral_count_inl (scope := scope) i _
  have hmsg := fun a i (h : i ∈ scope a) =>
    lintegral_message_inr h (q := m (.inr a) (.inl i)) (v := V a i) fun s => by
      simp only [hV a i h s, hmb a i h]
  -- the normalized messages: `m (i → a) / ∑ R = χ` and the `y`-marginal of `m (a → i)` is `ψ`
  have hχη : ∀ i a, i ∈ scope a → ∀ s : Λ, m (.inl i) (.inr a) s *
      (∫⁻ t, m (.inl i) (.inr a) t ∂Measure.count)⁻¹ = χ i a s := by
    intro i a h s
    rw [hmass_a i a h, hma i a h, hχ]
  have hψη : ∀ a i, i ∈ scope a → ∀ s : Λ,
      ∫⁻ y : State scope Λ (.inr a), pairwiseEdgeWeight scope Λ (.inl i) (.inr a) s y *
        (m (.inr a) (.inl i) y * (∫⁻ t, m (.inr a) (.inl i) t ∂Measure.count)⁻¹)
          ∂Measure.count = ψ a i s := by
    intro a i h s
    rw [(hmsg a i h).1, (hmsg a i h).2, hψ]
  have hz := fun i a (h : i ∈ scope a) => lintegral_lintegral_incidence_edge
    (fun v w s => m v w s * (∫⁻ t, m v w t ∂Measure.count)⁻¹) i a (χ i a) (ψ a i)
    (hχη i a h) (hψη a i h)
  have h0 : ∀ v w, (incidence scope).Adj v w → ∫⁻ s, m v w s ∂Measure.count ≠ 0 :=
    incidence_adj_induction (fun i a h => ne_of_eq_of_ne (hmass_a i a h) (hR0 i a h))
      fun a i h => ne_of_eq_of_ne (hmsg a i h).1 (hV0 a i h)
  have hvi := fun i => lintegral_bpProduct_pairwise_inl g f
    (fun v w s => m v w s * (∫⁻ t, m v w t ∂Measure.count)⁻¹) i (fun a => ψ a i)
    fun a h => hψη a i h
  have hva := fun a => lintegral_bpProduct_pairwise_inr g f
    (fun v w s => m v w s * (∫⁻ t, m v w t ∂Measure.count)⁻¹) a (fun j => χ j a)
    fun j h => hχη j a h
  obtain ⟨E, hE⟩ : ∃ E : ι ⊕ F → ι ⊕ F → ℝ≥0∞, E = fun v w => match v, w with
      | .inl i, .inr a => ∑ s, χ i a s * ψ a i s
      | _, _ => 1 := ⟨_, rfl⟩
  have hbethe := hG.mul_prod_bpEdge_eq_prod_bpVertex (ψ := pairwiseWeight scope g f)
    (Ψ := pairwiseEdgeWeight scope Λ) (μ := fun _ => Measure.count) (m := m)
    (z := Sym2.lift ⟨fun v w => E v w * E w v, fun _ _ => mul_comm _ _⟩)
    (fun _ => Measurable.of_discrete) (fun _ _ => Measurable.of_discrete)
    pairwiseEdgeWeight_symm hm h0 (incidence_adj_induction
      (fun i a h => by simpa only [Sym2.lift_mk, hE, mul_one] using (hz i a h).1.symm)
      fun a i h => by simpa only [Sym2.lift_mk, hE, one_mul] using (hz i a h).2.symm)
  rw [lintegral_pairWeight_incidence g f,
    ← (incidence scope).prod_prod_neighborFinset_eq_prod_edgeFinset E, Fintype.prod_sum_type,
    Fintype.prod_sum_type] at hbethe
  simp only [hvi, hva] at hbethe
  simp only [neighborFinset_incidence_inl, neighborFinset_incidence_inr, prod_map, hE,
    prod_const_one, mul_one] at hbethe
  exact hbethe

end BeliefPropagation

end FactorGraph
