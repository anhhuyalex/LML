/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.CountWithDensity
public import LeanMachineLearning.ForMathlib.Probability.GraphicalModel.FactorGraph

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
  change pairwiseWeight scope g f (.inl i) s * _ = _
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
  change pairwiseWeight scope g f (.inr a) y * _ = _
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
  obtain ⟨m, hm_def⟩ : ∃ m : ∀ v (_ : ι ⊕ F), State scope Λ v → ℝ≥0∞, m = fun v w s =>
      SimpleGraph.bpProduct (pairwiseWeight scope g f) (pairwiseEdgeWeight scope Λ)
        (fun _ => Measure.count) m0 v (((incidence scope).neighborFinset v).erase w) s :=
    ⟨_, rfl⟩
  have hma : ∀ i a, i ∈ scope a → m (.inl i) (.inr a) = R i a := by
    intro i a ha
    have hN : ((incidence scope).neighborFinset (.inl i)).erase (.inr a) =
        ((univ.filter fun b => i ∈ scope b).erase a).map .inr := by
      rw [neighborFinset_incidence_inl, Finset.map_erase]
      rfl
    funext (s : Λ)
    rw [hm_def]
    dsimp only
    rw [hN, bpProduct_pairwise_inl, hR i a ha s]
    refine congrArg (g i s * ·) (prod_congr rfl fun b hb => ?_)
    have hb' : i ∈ scope b := (mem_filter.1 (mem_of_mem_erase hb)).2
    rw [lintegral_pairwiseEdgeWeight_inl_inr hb' s, hV b i hb' s]
    exact sum_congr rfl fun y _ => by rw [hm0b b i hb' y]
  have hmb : ∀ a i (h : i ∈ scope a), m (.inr a) (.inl i) = m0 (.inr a) (.inl i) := by
    intro a i h
    have hN : ((incidence scope).neighborFinset (.inr a)).erase (.inl i) =
        ((scope a).erase i).map .inl := by
      rw [neighborFinset_incidence_inr, Finset.map_erase]
      rfl
    funext (y : scope a → Λ)
    rw [hm_def]
    dsimp only
    rw [hN, bpProduct_pairwise_inr, hm0b a i h y]
    refine congrArg (f a y * ·) ?_
    refine (prod_erase_attach (s := scope a) (fun j => ∫⁻ s : State scope Λ (.inl j),
      pairwiseEdgeWeight scope Λ (.inr a) (.inl j) y s * m0 (.inl j) (.inr a) s
        ∂Measure.count) ⟨i, h⟩).symm.trans ?_
    rw [← univ_eq_attach]
    refine prod_congr rfl fun j _ => ?_
    rw [lintegral_pairwiseEdgeWeight_inr_inl j.2 y (fun s => m0 (.inl j) (.inr a) s), hm0a]
  have hmm : ∀ v w, (incidence scope).Adj v w → m v w = m0 v w := by
    rintro (i | a) (j | b) h
    · exact absurd h not_incidence_adj_inl_inl
    · rw [incidence_adj_inl_inr] at h
      exact (hma i b h).trans (hm0a i b).symm
    · rw [incidence_adj_inr_inl] at h
      exact hmb a j h
    · exact absurd h not_incidence_adj_inr_inr
  have hm : ∀ v w, m v w = SimpleGraph.bpProduct (pairwiseWeight scope g f)
      (pairwiseEdgeWeight scope Λ) (fun _ => Measure.count) m v
        (((incidence scope).neighborFinset v).erase w) := by
    intro v w
    have key : m v w = SimpleGraph.bpProduct (pairwiseWeight scope g f)
        (pairwiseEdgeWeight scope Λ) (fun _ => Measure.count) m0 v
          (((incidence scope).neighborFinset v).erase w) := by rw [hm_def]
    rw [key]
    refine SimpleGraph.bpProduct_congr fun k hk => ?_
    have hk' := (SimpleGraph.mem_neighborFinset _ _ _).1 (mem_of_mem_erase hk)
    exact (hmm k v hk'.symm).symm
  exact ⟨m, hma, fun a i h y => by rw [hmb a i h, hm0b a i h y], hm⟩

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
  have hmass_b : ∀ a i, i ∈ scope a →
      ∫⁻ y, m (.inr a) (.inl i) y ∂Measure.count = ∑ s, V a i s := by
    intro a i h
    refine (lintegral_count_inr a _).trans ?_
    simp only [hV a i h, hmb a i h]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_ite_eq]
    simp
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
    rw [hmass_b a i h, lintegral_pairwiseEdgeWeight_inl_inr h s, hψ, hV a i h s, sum_mul]
    refine sum_congr rfl fun y _ => ?_
    split_ifs
    · rw [hmb a i h y]
    · exact (zero_mul _).symm
  have hz1 : ∀ i a, i ∈ scope a →
      ∫⁻ s : State scope Λ (.inl i), ∫⁻ y : State scope Λ (.inr a),
        (m (.inl i) (.inr a) s * (∫⁻ t, m (.inl i) (.inr a) t ∂Measure.count)⁻¹) *
          pairwiseEdgeWeight scope Λ (.inl i) (.inr a) s y *
          (m (.inr a) (.inl i) y * (∫⁻ t, m (.inr a) (.inl i) t ∂Measure.count)⁻¹)
          ∂Measure.count ∂Measure.count = ∑ s, χ i a s * ψ a i s := by
    intro i a h
    rw [lintegral_count_inl (scope := scope) i]
    refine sum_congr rfl fun s _ => ?_
    rw [← hχη i a h s, ← hψη a i h s]
    exact (lintegral_congr fun y => mul_assoc _ _ _).trans
      (lintegral_const_mul _ Measurable.of_discrete)
  have hz2 : ∀ i a, i ∈ scope a →
      ∫⁻ y : State scope Λ (.inr a), ∫⁻ s : State scope Λ (.inl i),
        (m (.inr a) (.inl i) y * (∫⁻ t, m (.inr a) (.inl i) t ∂Measure.count)⁻¹) *
          pairwiseEdgeWeight scope Λ (.inr a) (.inl i) y s *
          (m (.inl i) (.inr a) s * (∫⁻ t, m (.inl i) (.inr a) t ∂Measure.count)⁻¹)
          ∂Measure.count ∂Measure.count = ∑ s, χ i a s * ψ a i s := by
    intro i a h
    rw [← hz1 i a h, lintegral_lintegral_swap Measurable.of_discrete.aemeasurable]
    refine lintegral_congr fun s => lintegral_congr fun y => ?_
    rw [pairwiseEdgeWeight_symm (.inr a) (.inl i) y s]
    ring
  have h0 : ∀ v w, (incidence scope).Adj v w → ∫⁻ s, m v w s ∂Measure.count ≠ 0 := by
    rintro (i | a) (j | b) h
    · exact absurd h not_incidence_adj_inl_inl
    · rw [incidence_adj_inl_inr] at h
      exact ne_of_eq_of_ne (hmass_a i b h) (hR0 i b h)
    · rw [incidence_adj_inr_inl] at h
      exact ne_of_eq_of_ne (hmass_b a j h) (hV0 a j h)
    · exact absurd h not_incidence_adj_inr_inr
  have hvi : ∀ i, ∫⁻ s : State scope Λ (.inl i), SimpleGraph.bpProduct (pairwiseWeight scope g f)
      (pairwiseEdgeWeight scope Λ) (fun _ => Measure.count)
      (fun v w s => m v w s * (∫⁻ t, m v w t ∂Measure.count)⁻¹) (.inl i)
      ((incidence scope).neighborFinset (.inl i)) s ∂Measure.count =
      ∑ s, g i s * ∏ a ∈ univ.filter (fun a => i ∈ scope a), ψ a i s := by
    intro i
    rw [lintegral_count_inl (scope := scope) i]
    refine sum_congr rfl fun s _ => ?_
    rw [neighborFinset_incidence_inl, bpProduct_pairwise_inl]
    refine congrArg (g i s * ·) (prod_congr rfl fun a ha => ?_)
    exact hψη a i (mem_filter.1 ha).2 s
  have hva : ∀ a, ∫⁻ y : State scope Λ (.inr a), SimpleGraph.bpProduct (pairwiseWeight scope g f)
      (pairwiseEdgeWeight scope Λ) (fun _ => Measure.count)
      (fun v w s => m v w s * (∫⁻ t, m v w t ∂Measure.count)⁻¹) (.inr a)
      ((incidence scope).neighborFinset (.inr a)) y ∂Measure.count =
      ∑ y : scope a → Λ, f a y * ∏ j : scope a, χ j a (y j) := by
    intro a
    rw [lintegral_count_inr a]
    refine sum_congr rfl fun y _ => ?_
    rw [neighborFinset_incidence_inr, bpProduct_pairwise_inr]
    refine congrArg (f a y * ·) ?_
    rw [← prod_attach (scope a), ← univ_eq_attach]
    refine prod_congr rfl fun j _ => ?_
    rw [lintegral_pairwiseEdgeWeight_inr_inl j.2 y]
    exact hχη j a j.2 _
  obtain ⟨E, hE⟩ : ∃ E : ι ⊕ F → ι ⊕ F → ℝ≥0∞, E = fun v w => match v, w with
      | .inl i, .inr a => ∑ s, χ i a s * ψ a i s
      | _, _ => 1 := ⟨_, rfl⟩
  have hbethe := hG.mul_prod_bpEdge_eq_prod_bpVertex (ψ := pairwiseWeight scope g f)
    (Ψ := pairwiseEdgeWeight scope Λ) (μ := fun _ => Measure.count) (m := m)
    (z := Sym2.lift ⟨fun v w => E v w * E w v, fun _ _ => mul_comm _ _⟩)
    (fun _ => Measurable.of_discrete) (fun _ _ => Measurable.of_discrete)
    pairwiseEdgeWeight_symm hm h0 (by
      rintro (i | a) (j | b) h
      · exact absurd h not_incidence_adj_inl_inl
      · rw [incidence_adj_inl_inr] at h
        simp only [Sym2.lift_mk, hE, mul_one]
        exact (hz1 i b h).symm
      · rw [incidence_adj_inr_inl] at h
        simp only [Sym2.lift_mk, hE, one_mul]
        exact (hz2 j a h).symm
      · exact absurd h not_incidence_adj_inr_inr)
  rw [lintegral_pairWeight_incidence g f,
    ← (incidence scope).prod_prod_neighborFinset_eq_prod_edgeFinset E, Fintype.prod_sum_type,
    Fintype.prod_sum_type] at hbethe
  simp only [hvi, hva] at hbethe
  simp only [neighborFinset_incidence_inl, neighborFinset_incidence_inr, prod_map, hE,
    prod_const_one, mul_one] at hbethe
  exact hbethe

end BeliefPropagation

end FactorGraph
