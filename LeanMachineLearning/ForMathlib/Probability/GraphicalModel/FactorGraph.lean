/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.ForMathlib.Probability.GraphicalModel.PairwiseTree

/-!
# Factor graphs as pairwise models on their incidence graph

A factor graph (Krzakala–Zdeborová, Section 5.1.2) has variable nodes `i : ι` with a state in a
finite alphabet `Λ`, and factor nodes `a : F` which see the variables of a set `scope a`
(the notes' `∂a`). With weights `g i : Λ → ℝ≥0∞` and `f a : (scope a → Λ) → ℝ≥0∞` the model is
`x ↦ (∏ i, g i (x i)) * ∏ a, f a (x|scope a)` on `ι → Λ`.

It is a pairwise model on the **incidence graph** `ι ⊕ F` (`i ~ a` iff `i ∈ scope a`) in the
sense of `PairwiseTree.lean`, with the state `x i` at a variable node, the whole local
configuration `y a : scope a → Λ` at a factor node, vertex weights `g`, `f` and the edge weight
`1[y a i = x i]` which makes the two agree. The partition functions are equal, and the belief
propagation of the pairwise model is the belief propagation of the factor graph.

The definitions are the data which `PairwiseTree.lean` asks for (a graph, a state space and
weights for each vertex); the factor-graph quantities themselves are written out in the
statements.

## Main definitions

* `FactorGraph.incidence scope`: the incidence graph;
* `FactorGraph.State`, `FactorGraph.pairwiseWeight`, `FactorGraph.pairwiseEdgeWeight`: the
  pairwise model on it.

## Main results

* `FactorGraph.lintegral_pairWeight_incidence`: the partition function of the pairwise model on the
  incidence graph is the partition function of the factor graph.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal

namespace FactorGraph

universe u

section Incidence

variable {ι F : Type*} {scope : F → Finset ι}

variable (scope) in
/-- The incidence graph of a factor graph: the variable `i` and the factor `a` are adjacent iff
`i ∈ scope a`. -/
def incidence : SimpleGraph (ι ⊕ F) where
  Adj u v := Sum.elim (fun i => Sum.elim (fun _ => False) (fun a => i ∈ scope a) v)
    (fun a => Sum.elim (fun i => i ∈ scope a) (fun _ => False) v) u
  symm := ⟨by rintro (i | a) (j | b) h <;> exact h⟩
  loopless := ⟨by rintro (i | a) h <;> exact h⟩

@[simp] theorem incidence_adj_inl_inr {i : ι} {a : F} :
    (incidence scope).Adj (.inl i) (.inr a) ↔ i ∈ scope a := Iff.rfl

@[simp] theorem incidence_adj_inr_inl {i : ι} {a : F} :
    (incidence scope).Adj (.inr a) (.inl i) ↔ i ∈ scope a := Iff.rfl

@[simp] theorem not_incidence_adj_inl_inl {i j : ι} : ¬(incidence scope).Adj (.inl i) (.inl j) :=
  id

@[simp] theorem not_incidence_adj_inr_inr {a b : F} : ¬(incidence scope).Adj (.inr a) (.inr b) :=
  id

instance [DecidableEq ι] : DecidableRel (incidence scope).Adj
  | .inl _, .inl _ => isFalse not_incidence_adj_inl_inl
  | .inl i, .inr a => decidable_of_iff (i ∈ scope a) incidence_adj_inl_inr.symm
  | .inr a, .inl i => decidable_of_iff (i ∈ scope a) incidence_adj_inr_inl.symm
  | .inr _, .inr _ => isFalse not_incidence_adj_inr_inr

variable [Fintype ι] [Fintype F] [DecidableEq ι]

/-- The factors adjacent to the variable `i` in the incidence graph are those containing it. -/
theorem neighborFinset_incidence_inl (i : ι) :
    (incidence scope).neighborFinset (.inl i) =
      (univ.filter fun a => i ∈ scope a).map .inr := by
  ext (j | a) <;> simp

/-- The variables adjacent to the factor `a` in the incidence graph are those of its scope. -/
theorem neighborFinset_incidence_inr (a : F) :
    (incidence scope).neighborFinset (.inr a) = (scope a).map .inl := by
  ext (j | b) <;> simp

/-- **The incidence graph has one edge for each variable in a scope**:
`|E| = ∑_a |∂a|`. -/
theorem card_edgeFinset_incidence :
    (incidence scope).edgeFinset.card = ∑ a, (scope a).card := by
  have h := (incidence scope).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at h
  simp only [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_incidence_inl,
    neighborFinset_incidence_inr, card_map] at h
  have hdc : ∑ i, (univ.filter fun a => i ∈ scope a).card = ∑ a, (scope a).card := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [← card_filter, filter_mem_eq_inter, univ_inter]
  omega

end Incidence

section Pairwise

variable {ι F Λ : Type u} [DecidableEq ι] (scope : F → Finset ι) (Λ)

/-- The state space of the pairwise model: `Λ` at a variable, the local configurations at a
factor. -/
abbrev State : ι ⊕ F → Type u := Sum.elim (fun _ => Λ) fun a => scope a → Λ

instance (v : ι ⊕ F) : MeasurableSpace (State scope Λ v) := ⊤

variable {Λ}

/-- The vertex weights of the pairwise model: `g` on the variables, `f` on the factors. -/
def pairwiseWeight (g : ι → Λ → ℝ≥0∞) (f : ∀ a, (scope a → Λ) → ℝ≥0∞) :
    ∀ v, State scope Λ v → ℝ≥0∞
  | .inl i => g i
  | .inr a => f a

variable (Λ) [DecidableEq Λ]

/-- The edge weights of the pairwise model: between the variable `i` in state `s` and the factor
`a` in the local configuration `y`, the indicator of `y i = s`; `0` between two variables or two
factors, which are not edges. -/
def pairwiseEdgeWeight : ∀ v w : ι ⊕ F, State scope Λ v → State scope Λ w → ℝ≥0∞
  | .inl i, .inr a => fun (s : Λ) (y : scope a → Λ) =>
    if h : i ∈ scope a then (if y ⟨i, h⟩ = s then 1 else 0) else 0
  | .inr a, .inl i => fun (y : scope a → Λ) (s : Λ) =>
    if h : i ∈ scope a then (if y ⟨i, h⟩ = s then 1 else 0) else 0
  | .inl _, .inl _ => fun _ _ => 0
  | .inr _, .inr _ => fun _ _ => 0

variable {scope Λ}

theorem pairwiseEdgeWeight_symm (v w : ι ⊕ F) (s : State scope Λ v) (t : State scope Λ w) :
    pairwiseEdgeWeight scope Λ v w s t = pairwiseEdgeWeight scope Λ w v t s := by
  rcases v with i | a <;> rcases w with j | b <;> rfl

section Partition

variable [Fintype ι] [Fintype F]

omit [Fintype ι] [Fintype F] in
instance [Fintype Λ] (v : ι ⊕ F) : Fintype (State scope Λ v) := by
  rcases v with i | a
  · exact inferInstanceAs (Fintype Λ)
  · exact inferInstanceAs (Fintype (scope a → Λ))

instance (v : ι ⊕ F) : DiscreteMeasurableSpace (State scope Λ v) := ⟨fun _ => trivial⟩

instance [Nonempty Λ] (v : ι ⊕ F) : Nonempty (State scope Λ v) := by
  rcases v with i | a
  · exact inferInstanceAs (Nonempty Λ)
  · exact inferInstanceAs (Nonempty (scope a → Λ))

/-- The product of the edge weights over the edges of the incidence graph is the product over the
factors of the indicator that the local configuration agrees with the variables. -/
theorem prod_edgeFinset_incidence (xi : ι → Λ) (xa : ∀ a, scope a → Λ) :
    ∏ e ∈ (incidence scope).edgeFinset, Sym2.lift ⟨fun v w =>
        pairwiseEdgeWeight scope Λ v w (Sum.rec (motive := State scope Λ) xi xa v)
          (Sum.rec (motive := State scope Λ) xi xa w), fun v w => by
          dsimp only; rw [pairwiseEdgeWeight_symm]⟩ e =
      ∏ a, if ∀ j : scope a, xa a j = xi j then 1 else 0 := by
  -- the agreement indicator, oriented from the factor to the variable
  obtain ⟨h, hh⟩ : ∃ h : ι ⊕ F → ι ⊕ F → ℝ≥0∞, h = fun v w => Sum.elim (fun _ => 1)
      (fun a => Sum.elim (fun j => if hj : j ∈ scope a then
        (if xa a ⟨j, hj⟩ = xi j then 1 else 0) else 0) (fun _ => 1) w) v := ⟨_, rfl⟩
  rw [prod_congr rfl (g := fun e => Sym2.lift ⟨fun v w => h v w * h w v,
    fun _ _ => mul_comm _ _⟩ e), ← (incidence scope).prod_prod_neighborFinset_eq_prod_edgeFinset h,
    Fintype.prod_sum_type]
  · simp only [hh, Sum.elim_inl, Sum.elim_inr, prod_const_one, neighborFinset_incidence_inr,
      prod_map, one_mul, prod_const_one]
    refine prod_congr rfl fun a _ => ?_
    rw [← prod_attach (scope a)]
    simp only [Function.Embedding.inl_apply, Sum.elim_inl]
    rw [← univ_eq_attach, prod_congr rfl
      (g := fun x : scope a => if xa a x = xi ↑x then (1 : ℝ≥0∞) else 0)
          fun x _ => by simp [x.property],
      prod_boole]
    simp
  · intro e he
    induction e with
    | _ v w =>
      have hvw : (incidence scope).Adj v w :=
        (incidence scope).mem_edgeSet.1 (SimpleGraph.mem_edgeFinset.1 he)
      rcases v with i | a <;> rcases w with j | b
      · exact absurd hvw not_incidence_adj_inl_inl
      · simp [hh, pairwiseEdgeWeight]
      · simp [hh, pairwiseEdgeWeight, mul_comm]
      · exact absurd hvw not_incidence_adj_inr_inr

variable [DecidableEq F] [Fintype Λ] (g : ι → Λ → ℝ≥0∞) (f : ∀ a, (scope a → Λ) → ℝ≥0∞)

/-- **The partition function of a factor graph is the partition function of its pairwise model on
the incidence graph**: summing out the local configurations of the factors leaves
`∑ x, (∏ i, g i (x i)) * ∏ a, f a (x|scope a)`. -/
theorem lintegral_pairWeight_incidence :
    ∫⁻ x, (incidence scope).pairWeight (pairwiseWeight scope g f) (pairwiseEdgeWeight scope Λ)
        pairwiseEdgeWeight_symm univ x ∂Measure.pi (fun _ => Measure.count) =
      ∑ x : ι → Λ, (∏ i, g i (x i)) * ∏ a, f a fun j => x j := by
  rw [Measure.pi_count, lintegral_count, tsum_fintype,
    ← (Equiv.sumPiEquivProdPi (State scope Λ)).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun (xi : ι → Λ) _ => ?_
  have hW : ∀ xa : ∀ a, scope a → Λ,
      (incidence scope).pairWeight (pairwiseWeight scope g f) (pairwiseEdgeWeight scope Λ)
        pairwiseEdgeWeight_symm univ ((Equiv.sumPiEquivProdPi (State scope Λ)).symm (xi, xa)) =
      (∏ i, g i (xi i)) *
        ∏ a, (f a (xa a) * if ∀ j : scope a, xa a j = xi j then (1 : ℝ≥0∞) else 0) := by
    intro xa
    have hx : (Equiv.sumPiEquivProdPi (State scope Λ)).symm (xi, xa) =
        Sum.rec (motive := State scope Λ) xi xa := rfl
    rw [hx, SimpleGraph.pairWeight_apply, filter_true_of_mem (by simp), prod_edgeFinset_incidence,
      Fintype.prod_sum_type, prod_mul_distrib]
    simp only [pairwiseWeight]
    exact mul_assoc _ _ _
  refine (sum_congr rfl fun xa _ => hW xa).trans ?_
  change ∑ xa : (∀ a, scope a → Λ), (∏ i, g i (xi i)) *
    ∏ a, (f a (xa a) * if ∀ j : scope a, xa a j = xi j then (1 : ℝ≥0∞) else 0) = _
  rw [← mul_sum]
  refine congrArg _ ?_
  have hprod := Finset.prod_univ_sum (fun a => (univ : Finset (scope a → Λ)))
    fun a y => f a y * if ∀ j : scope a, y j = xi j then 1 else 0
  rw [Fintype.piFinset_univ] at hprod
  rw [← hprod]
  refine prod_congr rfl fun a _ => ?_
  simp only [← funext_iff, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq']
  simp

end Partition

end Pairwise

end FactorGraph
