/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeProduct
public import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.ProdEdges
public import LeanMachineLearning.ForMathlib.Probability.GraphicalModel.Bethe
public import LeanMachineLearning.ForMathlib.Probability.GraphicalModel.LogSupermodularBethe

/-!
# The Bethe lower bound for attractive pairwise binary models

For spins in `ℤˣ` on a finite graph, with attractive (log-supermodular) pair interactions and any
fields, the Bethe functional of locally consistent pseudomarginals is at most `log Z`, and at every
positive belief propagation fixed point the Bethe partition function `∏ i, Z i / ∏ ij, z ij` is at
most `Z` (N. Ruozzi, *The Bethe partition function of log-supermodular graphical models*, 2012).

## Main results

* `SimpleGraph.sum_bethe_terms_eq_sum_log_sub`: for beliefs which reparametrize the model, the Bethe
  functional is `∑ i, log Z i - ∑ ij, log z ij`, over any finite alphabet;
* `SimpleGraph.sum_bethe_terms_le_log_sum_prod`: the Bethe lower bound;
* `SimpleGraph.prod_sum_bpProduct_le_of_attractive_of_pos`: the bound at belief propagation fixed
  points.
-/

@[expose] public section

open MeasureTheory Function Finset Real
open scoped ENNReal

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- **The Bethe functional of beliefs which reparametrize the model.**  Let the vertex beliefs `β`
and the edge beliefs `p` be locally consistent, and let
`log (ψ i s) + (deg i - 1) log (β i s) = ∑ k ∈ N i, (log (η i k s) - log (z ik)) + log (Z i)` and
`p ik s t = η i k s * Ψ i k s t * η k i t / z ik` (in logarithms).  Then the Bethe functional,
whose edge part is written as half the sum over the ordered pairs, is
`∑ i, log (Z i) - ∑ ik, log (z ik)`. -/
theorem sum_bethe_terms_eq_sum_log_sub {X : Type*} [Fintype X] (β ψ : V → X → ℝ)
    (Ψ p : V → V → X → X → ℝ) (η : V → V → X → ℝ) (Z : V → ℝ) (z : Sym2 V → ℝ)
    (hβ1 : ∀ i, ∑ s, β i s = 1)
    (hrow : ∀ i j, G.Adj i j → ∀ s, ∑ t, p i j s t = β i s)
    (hcol : ∀ i j, G.Adj i j → ∀ t, ∑ s, p i j s t = β j t)
    (hvert : ∀ i s, log (ψ i s) + (G.degree i - 1) * log (β i s) =
      ∑ k ∈ G.neighborFinset i, (log (η i k s) - log (z s(i, k))) + log (Z i))
    (hedge : ∀ i j, G.Adj i j → ∀ s t, log (p i j s t) =
      log (η i j s) + log (Ψ i j s t) + log (η j i t) - log (z s(i, j))) :
    ∑ i, ∑ s, β i s * (log (ψ i s) + (G.degree i - 1) * log (β i s)) +
        (∑ i, ∑ k ∈ G.neighborFinset i, ∑ s, ∑ t,
          p i k s t * (log (Ψ i k s t) - log (p i k s t))) / 2 =
      ∑ i, log (Z i) - (∑ i, ∑ k ∈ G.neighborFinset i, log (z s(i, k))) / 2 := by
  set g : V → V → ℝ := fun i k => ∑ s, β i s * log (η i k s) - log (z s(i, k)) with hg
  have hV (i : V) : ∑ s, β i s * (log (ψ i s) + (G.degree i - 1) * log (β i s)) =
      ∑ k ∈ G.neighborFinset i, g i k + log (Z i) := by
    simp only [hvert, mul_add, sum_add_distrib, mul_sum, ← sum_mul, hβ1, one_mul]
    rw [sum_comm]
    refine congrArg (· + _) (sum_congr rfl fun k _ => ?_)
    simp only [hg, mul_sub, sum_sub_distrib, ← sum_mul, hβ1, one_mul]
  have hE (i k : V) (h : G.Adj i k) :
      ∑ s, ∑ t, p i k s t * (log (Ψ i k s t) - log (p i k s t)) =
        -g i k - g k i - log (z s(i, k)) := by
    have hpt (s t : X) : p i k s t * (log (Ψ i k s t) - log (p i k s t)) =
        p i k s t * log (z s(i, k)) - p i k s t * log (η i k s) - p i k s t * log (η k i t) := by
      rw [hedge i k h]
      ring
    have e1 : ∑ s, ∑ t, p i k s t * log (z s(i, k)) = log (z s(i, k)) := by
      simp only [← sum_mul, hrow i k h, hβ1, one_mul]
    have e2 : ∑ s, ∑ t, p i k s t * log (η i k s) = ∑ s, β i s * log (η i k s) := by
      simp only [← sum_mul, hrow i k h]
    have e3 : ∑ s, ∑ t, p i k s t * log (η k i t) = ∑ t, β k t * log (η k i t) := by
      rw [sum_comm]
      simp only [← sum_mul, hcol i k h]
    simp only [hpt, sum_sub_distrib]
    rw [e1, e2, e3, hg]
    simp only
    rw [Sym2.eq_swap (a := k)]
    ring
  rw [sum_congr rfl fun i _ => hV i, sum_congr rfl fun i _ => sum_congr rfl fun k hk =>
    hE i k ((mem_neighborFinset ..).1 hk)]
  simp only [sum_add_distrib, sum_sub_distrib, sum_neg_distrib]
  rw [G.sum_sum_neighborFinset_comm g]
  ring

/-! The subsets of the scope of a factor are its spin configurations: `t` is the set of the sites
with spin `1`. -/

omit [Fintype V] in
private theorem sum_powerset_singleton_spin {M : Type*} [AddCommMonoid M] (i : V) (g : ℤˣ → M) :
    ∑ t ∈ ({i} : Finset V).powerset, g (if i ∈ t then 1 else -1) = ∑ s, g s := by
  rw [← insert_empty_eq, sum_powerset_insert (notMem_empty i), powerset_empty, sum_singleton,
    sum_singleton, sum_units_int, add_comm]
  simp

omit [Fintype V] in
private theorem sum_powerset_pair_spin {M : Type*} [AddCommMonoid M] {i j : V} (h : i ≠ j)
    (g : ℤˣ → ℤˣ → M) :
    ∑ t ∈ ({i, j} : Finset V).powerset, g (if i ∈ t then 1 else -1) (if j ∈ t then 1 else -1) =
      ∑ s, ∑ s', g s s' := by
  have hsub {t : Finset V} (ht : t ∈ ({j} : Finset V).powerset) : i ∉ t := fun hi =>
    h (mem_singleton.1 (mem_powerset.1 ht hi))
  rw [sum_powerset_insert (by simpa using h),
    sum_congr rfl fun t ht => by rw [ite_eq_right (hsub ht)],
    sum_powerset_singleton_spin j (g (-1)), add_comm, sum_units_int fun s => ∑ s', g s s']
  refine congrArg (· + _) ?_
  rw [← sum_powerset_singleton_spin j (g 1)]
  refine sum_congr rfl fun t _ => ?_
  simp [h.symm]

omit [Fintype V] in
/-- An attractive pair interaction is log-supermodular on the sets of `+1` spins. -/
private theorem mul_le_mul_union_inter_spin {g : ℤˣ → ℤˣ → ℝ}
    (hg : g 1 (-1) * g (-1) 1 ≤ g 1 1 * g (-1) (-1)) (i j : V) (s t : Finset V) :
    g (if i ∈ s then 1 else -1) (if j ∈ s then 1 else -1) *
        g (if i ∈ t then 1 else -1) (if j ∈ t then 1 else -1) ≤
      g (if i ∈ s ∪ t then 1 else -1) (if j ∈ s ∪ t then 1 else -1) *
        g (if i ∈ s ∩ t then 1 else -1) (if j ∈ s ∩ t then 1 else -1) := by
  simp only [mem_union, mem_inter]
  by_cases h1 : i ∈ s <;> by_cases h2 : i ∈ t <;> by_cases h3 : j ∈ s <;>
    by_cases h4 : j ∈ t <;> simp only [h1, h2, h3, h4, or_self, or_true, or_false, and_self,
      and_true, and_false, ite_true, ite_false] <;>
    first
    | exact le_rfl
    | exact (mul_comm _ _).le
    | exact hg
    | exact (mul_comm _ _).trans_le hg

omit [Fintype V] in
private theorem sum_filter_mem_powerset_singleton_spin {M : Type*} [AddCommMonoid M] (v : V)
    (g : ℤˣ → M) :
    ∑ t ∈ ({v} : Finset V).powerset with v ∈ t, g (if v ∈ t then 1 else -1) = g 1 := by
  rw [← insert_empty_eq, sum_filter, sum_powerset_insert (notMem_empty v), powerset_empty,
    sum_singleton, sum_singleton]
  simp

omit [Fintype V] in
/-- The vertex marginals of a pair belief, read on the sets of `+1` spins. -/
private theorem sum_filter_mem_powerset_pair_spin {i j v : V} (h : i ≠ j)
    (hv : v ∈ ({i, j} : Finset V)) {g : ℤˣ → ℤˣ → ℝ} {β : V → ℝ} (hrow : ∑ s, g 1 s = β i)
    (hcol : ∑ s, g s 1 = β j) :
    ∑ t ∈ ({i, j} : Finset V).powerset with v ∈ t,
        g (if i ∈ t then 1 else -1) (if j ∈ t then 1 else -1) = β v := by
  have hiff (t : Finset V) (v : V) : v ∈ t ↔ (if v ∈ t then 1 else -1 : ℤˣ) = 1 := by
    by_cases h : v ∈ t <;> simp [h, show (-1 : ℤˣ) ≠ 1 by decide]
  rw [sum_filter, sum_congr rfl fun t _ => if_congr (hiff t v) rfl rfl]
  rcases mem_insert.1 hv with rfl | hv
  · refine (sum_powerset_pair_spin h fun s s' => if s = 1 then g s s' else 0).trans ?_
    rw [sum_comm]
    simp only [Fintype.sum_ite_eq']
    exact hrow
  · obtain rfl := mem_singleton.1 hv
    refine (sum_powerset_pair_spin h fun s s' => if s' = 1 then g s s' else 0).trans ?_
    simp only [Fintype.sum_ite_eq']
    exact hcol

/-- In the factor graph with one factor at each vertex and one on each edge, the vertex `i` is in
`deg i + 1` factors. -/
private theorem card_filter_mem_vertex_edge_factors (i : V) :
    #{a : V ⊕ G.edgeFinset | i ∈ Sum.elim (fun v => ({v} : Finset V)) (fun e => e.1.toFinset) a} =
      G.degree i + 1 := by
  have h : ∑ e : G.edgeFinset, (if i ∈ e.1.toFinset then 1 else 0) = G.degree i := by
    rw [sum_coe_sort G.edgeFinset fun e => if i ∈ e.toFinset then 1 else 0, ← card_filter,
      ← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter]
    simp only [Sym2.mem_toFinset]
  rw [card_filter, Fintype.sum_sum_type, add_comm]
  refine congrArg₂ (· + ·) (by convert h; rfl) ?_
  simp

/-- The partition function of that factor graph, on the sets of `+1` spins, is the partition
function of the pairwise model. -/
private theorem sum_prod_vertex_edge_factors_eq (ψ : V → ℤˣ → ℝ) (Ψ : V → V → ℤˣ → ℤˣ → ℝ)
    (hΨs : ∀ i j s t, Ψ i j s t = Ψ j i t s) :
    ∑ s : Finset V, (∏ i, ψ i (if i ∈ s ∩ {i} then 1 else -1)) *
        ∏ e : G.edgeFinset, Sym2.lift ⟨fun i j => Ψ i j (if i ∈ s ∩ e.1.toFinset then 1 else -1)
          (if j ∈ s ∩ e.1.toFinset then 1 else -1), fun i j => hΨs i j _ _⟩ e.1 =
      ∑ x : V → ℤˣ, (∏ i, ψ i (x i)) *
        ∏ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j => Ψ i j (x i) (x j), fun i j => hΨs i j _ _⟩ e := by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  have hbij : Function.Bijective fun (s : Finset V) v => if v ∈ s then (1 : ℤˣ) else -1 := by
    refine Function.bijective_iff_has_inverse.2
      ⟨fun x => univ.filter fun i => x i = 1, fun s => ?_, fun x => ?_⟩
    · ext i
      by_cases hi : i ∈ s <;> simp [hi, hne]
    · funext i
      rcases Int.units_eq_one_or (x i) with h | h <;> simp [h, hne]
  refine Fintype.sum_bijective _ hbij _ _ fun s => ?_
  rw [← prod_coe_sort G.edgeFinset]
  refine congrArg₂ (· * ·) (prod_congr rfl fun i _ => by simp) (prod_congr rfl fun e _ => ?_)
  obtain ⟨e, he⟩ := e
  induction e with
  | _ i j => simp

/-- The term of a vertex factor, with the entropy correction of a vertex in `d + 1` factors. -/
private theorem sum_vertex_factor_terms (d : ℕ) {β ψ : ℤˣ → ℝ} (hβ : ∑ s, β s = 1) :
    ∑ s, (β s * log (ψ s) + negMulLog (β s)) + (1 - ((d + 1 : ℕ) : ℝ)) * binEntropy (β 1) =
      ∑ s, β s * (log (ψ s) + (d - 1) * log (β s)) := by
  have hent : binEntropy (β 1) = ∑ s, negMulLog (β s) := by
    rw [sum_units_int] at hβ
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, sum_units_int,
      show 1 - β 1 = β (-1) by linarith only [hβ]]
  rw [hent, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [negMulLog]
  push_cast
  ring

/-- The terms of the edge factors are half the sum over the ordered pairs of neighbours. -/
private theorem sum_edge_factor_terms (Ψ p : V → V → ℤˣ → ℤˣ → ℝ)
    (hΨs : ∀ i j s t, Ψ i j s t = Ψ j i t s) (hps : ∀ i j s t, p i j s t = p j i t s) :
    ∑ e : G.edgeFinset, ∑ t ∈ e.1.toFinset.powerset,
        (Sym2.lift ⟨fun i j => p i j (if i ∈ t then 1 else -1) (if j ∈ t then 1 else -1),
            fun i j => hps i j _ _⟩ e.1 *
          log (Sym2.lift ⟨fun i j => Ψ i j (if i ∈ t then 1 else -1) (if j ∈ t then 1 else -1),
            fun i j => hΨs i j _ _⟩ e.1) +
          negMulLog (Sym2.lift ⟨fun i j => p i j (if i ∈ t then 1 else -1)
            (if j ∈ t then 1 else -1), fun i j => hps i j _ _⟩ e.1)) =
      (∑ i, ∑ k ∈ G.neighborFinset i, ∑ s, ∑ t,
        p i k s t * (log (Ψ i k s t) - log (p i k s t))) / 2 := by
  set D : V → V → ℝ := fun i k =>
    ∑ s, ∑ t, p i k s t * (log (Ψ i k s t) - log (p i k s t)) with hD
  have hDs (i k : V) : D i k = D k i := by
    simp only [hD]
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by rw [hps i k, hΨs i k]
  have hsum := G.sum_sum_neighborFinset_sym2 (Sym2.lift ⟨D, hDs⟩)
  simp only [Sym2.lift_mk] at hsum
  rw [hsum, nsmul_eq_mul, Nat.cast_two, mul_div_cancel_left₀ _ two_ne_zero,
    ← sum_coe_sort G.edgeFinset]
  refine sum_congr rfl fun e _ => ?_
  obtain ⟨e, he⟩ := e
  induction e with
  | _ i j =>
    have h := G.mem_edgeSet.1 (mem_edgeFinset.1 he)
    simp only [Sym2.toFinset_mk_eq, Sym2.lift_mk]
    refine (sum_powerset_pair_spin h.ne fun s t =>
      p i j s t * log (Ψ i j s t) + negMulLog (p i j s t)).trans ?_
    refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    rw [negMulLog]
    ring

/-- **The Bethe lower bound for attractive pairwise binary models** (Ruozzi 2012): for positive
fields `ψ`, positive symmetric attractive interactions `Ψ` and locally consistent positive
pseudomarginals `β`, `p`, the Bethe functional is at most `log Z`.  Its edge part is written as
half the sum over the ordered pairs.

Informal proof: apply `Finset.bethe_le_log_sum_prod` to the factor graph with one factor at each
vertex and one on each edge. -/
theorem sum_bethe_terms_le_log_sum_prod (ψ β : V → ℤˣ → ℝ) (Ψ p : V → V → ℤˣ → ℤˣ → ℝ)
    (hΨs : ∀ i j s t, Ψ i j s t = Ψ j i t s) (hps : ∀ i j s t, p i j s t = p j i t s)
    (hψ : ∀ i s, 0 < ψ i s) (hΨ0 : ∀ i j, G.Adj i j → ∀ s t, 0 < Ψ i j s t)
    (hatt : ∀ i j, G.Adj i j → Ψ i j 1 (-1) * Ψ i j (-1) 1 ≤ Ψ i j 1 1 * Ψ i j (-1) (-1))
    (hβ0 : ∀ i s, 0 < β i s) (hβ1 : ∀ i, ∑ s, β i s = 1)
    (hp0 : ∀ i j, G.Adj i j → ∀ s t, 0 < p i j s t)
    (hrow : ∀ i j, G.Adj i j → ∀ s, ∑ t, p i j s t = β i s) :
    ∑ i, ∑ s, β i s * (log (ψ i s) + (G.degree i - 1) * log (β i s)) +
        (∑ i, ∑ k ∈ G.neighborFinset i, ∑ s, ∑ t,
          p i k s t * (log (Ψ i k s t) - log (p i k s t))) / 2 ≤
      log (∑ x : V → ℤˣ, (∏ i, ψ i (x i)) *
        ∏ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun i j => Ψ i j (x i) (x j), fun i j => hΨs i j _ _⟩ e) := by
  set N : V ⊕ G.edgeFinset → Finset V := Sum.elim (fun i => {i}) fun e => e.1.toFinset with hN
  set f : V ⊕ G.edgeFinset → Finset V → ℝ := Sum.elim (fun i t => ψ i (if i ∈ t then 1 else -1))
    fun e t => Sym2.lift ⟨fun i j => Ψ i j (if i ∈ t then 1 else -1) (if j ∈ t then 1 else -1),
      fun i j => hΨs i j _ _⟩ e.1 with hf
  set q : V ⊕ G.edgeFinset → Finset V → ℝ := Sum.elim (fun i t => β i (if i ∈ t then 1 else -1))
    fun e t => Sym2.lift ⟨fun i j => p i j (if i ∈ t then 1 else -1) (if j ∈ t then 1 else -1),
      fun i j => hps i j _ _⟩ e.1 with hq
  -- every edge factor is the factor of two adjacent vertices
  have hedges : ∀ P : (e : G.edgeFinset) → Prop,
      (∀ i j (h : G.Adj i j), P ⟨s(i, j), mem_edgeFinset.2 h⟩) → ∀ e, P e := fun P h e => by
    obtain ⟨e, he⟩ := e
    induction e with
    | _ i j => exact h i j (G.mem_edgeSet.1 (mem_edgeFinset.1 he))
  have hNe (i j : V) (h : G.Adj i j) : N (.inr ⟨s(i, j), mem_edgeFinset.2 h⟩) = {i, j} :=
    Sym2.toFinset_mk_eq
  have hf0 : ∀ a, ∀ t ⊆ N a, 0 < f a t := by
    rintro (i | e) t -
    · exact hψ _ _
    · induction e using hedges with
      | _ i j h => exact hΨ0 i j h _ _
  have hfsm : ∀ a, ∀ s ⊆ N a, ∀ t ⊆ N a, f a s * f a t ≤ f a (s ∪ t) * f a (s ∩ t) := by
    rintro (i | e) s hs t ht
    · rcases subset_singleton_iff.1 hs with rfl | rfl <;>
        rcases subset_singleton_iff.1 ht with rfl | rfl <;> simp [mul_comm]
    · induction e using hedges with
      | _ i j h => exact mul_le_mul_union_inter_spin (hatt i j h) i j s t
  have hq0 : ∀ a, ∀ t ⊆ N a, 0 < q a t := by
    rintro (i | e) t -
    · exact hβ0 _ _
    · induction e using hedges with
      | _ i j h => exact hp0 i j h _ _
  have hq1 : ∀ a, ∑ t ∈ (N a).powerset, q a t = 1 := by
    rintro (i | e)
    · exact (sum_powerset_singleton_spin i (β i)).trans (hβ1 i)
    · induction e using hedges with
      | _ i j h =>
        rw [hNe i j h]
        refine (sum_powerset_pair_spin h.ne (p i j)).trans ?_
        simp only [hrow i j h, hβ1]
  have hmarg : ∀ a, ∀ v ∈ N a, ∑ t ∈ (N a).powerset with v ∈ t, q a t = β v 1 := by
    rintro (i | e) v hv
    · obtain rfl : v = i := mem_singleton.1 hv
      exact sum_filter_mem_powerset_singleton_spin v (β v)
    · induction e using hedges with
      | _ i j h =>
        rw [hNe i j h] at hv ⊢
        refine sum_filter_mem_powerset_pair_spin h.ne hv (β := fun v => β v 1) (hrow i j h 1) ?_
        simp only [hps i j]
        exact hrow j i h.symm 1
  have hmem (i : V) : β i 1 ∈ Set.Ioo (0 : ℝ) 1 := by
    have h := hβ1 i
    rw [sum_units_int] at h
    exact ⟨hβ0 i 1, by linarith only [h, hβ0 i (-1)]⟩
  have key := bethe_le_log_sum_prod N f q (fun i => β i 1) hf0 hfsm hq0 hq1 hmarg hmem
  -- the vertex factors and the entropies
  have hV (i : V) : ∑ t ∈ (N (.inl i)).powerset,
        (q (.inl i) t * log (f (.inl i) t) + negMulLog (q (.inl i) t)) +
      (1 - (#{a | i ∈ N a} : ℝ)) * binEntropy (β i 1) =
      ∑ s, β i s * (log (ψ i s) + (G.degree i - 1) * log (β i s)) := by
    rw [show #{a | i ∈ N a} = G.degree i + 1 from card_filter_mem_vertex_edge_factors i,
      ← sum_vertex_factor_terms (G.degree i) (ψ := ψ i) (hβ1 i)]
    exact congrArg (· + _)
      (sum_powerset_singleton_spin i fun s => β i s * log (ψ i s) + negMulLog (β i s))
  -- the edge factors
  have hE : ∑ e : G.edgeFinset, ∑ t ∈ (N (.inr e)).powerset,
        (q (.inr e) t * log (f (.inr e) t) + negMulLog (q (.inr e) t)) =
      (∑ i, ∑ k ∈ G.neighborFinset i, ∑ s, ∑ t,
        p i k s t * (log (Ψ i k s t) - log (p i k s t))) / 2 :=
    sum_edge_factor_terms Ψ p hΨs hps
  have hLHS := congrArg₂ (· + ·) (Fintype.sum_congr _ _ hV) hE
  rw [sum_add_distrib] at hLHS
  rw [← hLHS, ← sum_prod_vertex_edge_factors_eq ψ Ψ hΨs]
  refine le_trans (le_of_eq ?_) (key.trans_eq (congrArg log (sum_congr rfl fun s _ => ?_)))
  · rw [Fintype.sum_sum_type]
    ring
  · rw [Fintype.prod_sum_type]
    rfl

section FixedPoint

variable {ψ : V → ℤˣ → ℝ≥0∞} {Ψ : V → V → ℤˣ → ℤˣ → ℝ≥0∞}
  {hΨ : ∀ i j s t, Ψ i j s t = Ψ j i t s} {η : V → V → ℤˣ → ℝ≥0∞} {c : V → V → ℝ≥0∞}

omit [DecidableEq V] in
/-- With positive finite weights and messages the beliefs are positive and finite. -/
private theorem bpProduct_neighborFinset_ne_zero_ne_top (hψ0 : ∀ i s, ψ i s ≠ 0 ∧ ψ i s ≠ ∞)
    (hΨ0 : ∀ i j, G.Adj i j → ∀ s t, Ψ i j s t ≠ 0 ∧ Ψ i j s t ≠ ∞)
    (hη0 : ∀ i j, G.Adj i j → ∀ s, η i j s ≠ 0 ∧ η i j s ≠ ∞) (i : V) (s : ℤˣ) :
    bpProduct ψ Ψ (fun _ => Measure.count) η i (G.neighborFinset i) s ≠ 0 ∧
      bpProduct ψ Ψ (fun _ => Measure.count) η i (G.neighborFinset i) s ≠ ∞ := by
  have hM : ∀ k ∈ G.neighborFinset i, ∫⁻ t, Ψ i k s t * η k i t ∂Measure.count ≠ 0 ∧
      ∫⁻ t, Ψ i k s t * η k i t ∂Measure.count ≠ ∞ := fun k hk => by
    have hik := (mem_neighborFinset ..).1 hk
    rw [lintegral_count, tsum_fintype]
    refine ⟨fun h => ?_, ENNReal.sum_ne_top.2 fun t _ =>
      ENNReal.mul_ne_top (hΨ0 i k hik s t).2 (hη0 k i hik.symm t).2⟩
    exact mul_ne_zero (hΨ0 i k hik s 1).1 (hη0 k i hik.symm 1).1
      (sum_eq_zero_iff.1 h 1 (mem_univ _))
  exact ⟨mul_ne_zero (hψ0 i s).1 (prod_ne_zero_iff.2 fun k hk => (hM k hk).1),
    ENNReal.mul_ne_top (hψ0 i s).2 (ENNReal.prod_ne_top fun k hk => (hM k hk).2)⟩

/-- **The fixed point equations of the messages leaving a vertex**, in logarithms:
`log ψ + (deg - 1) log β = ∑ k ∈ N i, (log η i k - log z ik) + log Z`. -/
private theorem log_add_degree_sub_one_mul_log_belief
    (hη : ∀ i j, G.Adj i j → ∀ s, bpProduct ψ Ψ (fun _ => Measure.count) η i
      ((G.neighborFinset i).erase j) s = c i j * η i j s)
    (hψ0 : ∀ i s, ψ i s ≠ 0 ∧ ψ i s ≠ ∞)
    (hη0 : ∀ i j, G.Adj i j → ∀ s, η i j s ≠ 0 ∧ η i j s ≠ ∞)
    {i : V} {s : ℤˣ} {Z : ℝ≥0∞} {z : Sym2 V → ℝ≥0∞} (hZ0 : Z ≠ 0) (hZt : Z ≠ ∞)
    (hz : ∀ k, G.Adj i k → z s(i, k) ≠ 0 ∧ z s(i, k) ≠ ∞ ∧ c i k * z s(i, k) = Z)
    (hb0 : bpProduct ψ Ψ (fun _ => Measure.count) η i (G.neighborFinset i) s ≠ 0)
    (hbt : bpProduct ψ Ψ (fun _ => Measure.count) η i (G.neighborFinset i) s ≠ ∞) :
    log (ψ i s).toReal + (G.degree i - 1) * log
        (bpProduct ψ Ψ (fun _ => Measure.count) η i (G.neighborFinset i) s / Z).toReal =
      ∑ k ∈ G.neighborFinset i, (log (η i k s).toReal - log (z s(i, k)).toReal) +
        log Z.toReal := by
  set b := bpProduct ψ Ψ (fun _ => Measure.count) η i (G.neighborFinset i) s with hb
  have hprod : b ^ G.degree i * ψ i s = (∏ k ∈ G.neighborFinset i, c i k * η i k s) * b := by
    have h1 : b ^ G.degree i = (∏ k ∈ G.neighborFinset i, c i k * η i k s) *
        ∏ k ∈ G.neighborFinset i, ∫⁻ t, Ψ i k s t * η k i t ∂Measure.count := by
      rw [← card_neighborFinset_eq_degree, ← prod_const, ← prod_mul_distrib]
      refine prod_congr rfl fun k hk => ?_
      have hik := (mem_neighborFinset ..).1 hk
      exact bpProduct_neighborFinset_eq_mul hik (hη i k hik s)
    rw [h1, mul_assoc, mul_comm (∏ k ∈ G.neighborFinset i, ∫⁻ t, _ ∂_)]
    rfl
  have hc : ∀ k ∈ G.neighborFinset i, (c i k).toReal ≠ 0 ∧ (η i k s).toReal ≠ 0 ∧
      log ((c i k).toReal * (η i k s).toReal) =
        (log (η i k s).toReal - log (z s(i, k)).toReal) + log Z.toReal := fun k hk => by
    have hik := (mem_neighborFinset ..).1 hk
    obtain ⟨hz0, hzt, hcz⟩ := hz k hik
    have hc0 : c i k ≠ 0 := fun h => hZ0 (by rw [← hcz, h, zero_mul])
    have hct : c i k ≠ ∞ := fun h => hZt (by rw [← hcz, h, ENNReal.top_mul hz0])
    have h1 := (ENNReal.toReal_pos hc0 hct).ne'
    have h2 := (ENNReal.toReal_pos (hη0 i k hik s).1 (hη0 i k hik s).2).ne'
    refine ⟨h1, h2, ?_⟩
    rw [← hcz, ENNReal.toReal_mul, log_mul h1 h2,
      log_mul h1 (ENNReal.toReal_pos hz0 hzt).ne']
    ring
  have hb' : b.toReal ≠ 0 := (ENNReal.toReal_pos hb0 hbt).ne'
  have hZ' : Z.toReal ≠ 0 := (ENNReal.toReal_pos hZ0 hZt).ne'
  have hcη : ∀ k ∈ G.neighborFinset i, (c i k).toReal * (η i k s).toReal ≠ 0 := fun k hk =>
    mul_ne_zero (hc k hk).1 (hc k hk).2.1
  have hlog := congrArg (fun x : ℝ≥0∞ => log x.toReal) hprod
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_prod] at hlog
  rw [log_mul (pow_ne_zero _ hb') (ENNReal.toReal_pos (hψ0 i s).1 (hψ0 i s).2).ne',
    log_mul (prod_ne_zero_iff.2 hcη) hb', log_pow, log_prod hcη,
    sum_congr rfl fun k hk => (hc k hk).2.2, sum_add_distrib, sum_const,
    card_neighborFinset_eq_degree, nsmul_eq_mul] at hlog
  rw [ENNReal.toReal_div, log_div hb' hZ']
  linear_combination hlog

/-- The partition function of positive finite weights, computed in the reals. -/
private theorem sum_pairWeight_eq_ofReal (hψ0 : ∀ i s, ψ i s ≠ ∞)
    (hΨ0 : ∀ i j, G.Adj i j → ∀ s t, Ψ i j s t ≠ ∞)
    (hΨr : ∀ i j s t, (Ψ i j s t).toReal = (Ψ j i t s).toReal) :
    ∑ x, G.pairWeight ψ Ψ hΨ univ x = ENNReal.ofReal (∑ x : V → ℤˣ,
      (∏ i, (ψ i (x i)).toReal) * ∏ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun i j => (Ψ i j (x i) (x j)).toReal, fun i j => hΨr i j _ _⟩ e) := by
  have hE (x : V → ℤˣ) : ∀ e ∈ G.edgeFinset,
      0 ≤ Sym2.lift ⟨fun i j => (Ψ i j (x i) (x j)).toReal, fun i j => hΨr i j _ _⟩ e ∧
      ENNReal.ofReal
          (Sym2.lift ⟨fun i j => (Ψ i j (x i) (x j)).toReal, fun i j => hΨr i j _ _⟩ e) =
        Sym2.lift ⟨fun i j => Ψ i j (x i) (x j), fun i j => hΨ i j _ _⟩ e := fun e he => by
    induction e with
    | _ i j =>
      have h := G.mem_edgeSet.1 (mem_edgeFinset.1 he)
      exact ⟨ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hΨ0 i j h _ _)⟩
  rw [ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg
    (prod_nonneg fun i _ => ENNReal.toReal_nonneg) (prod_nonneg fun e he => (hE x e he).1)]
  refine sum_congr rfl fun x _ => ?_
  rw [pairWeight_apply, filter_true_of_mem fun e _ => by simp,
    ENNReal.ofReal_mul (prod_nonneg fun i _ => ENNReal.toReal_nonneg),
    ENNReal.ofReal_prod_of_nonneg fun i _ => ENNReal.toReal_nonneg,
    ENNReal.ofReal_prod_of_nonneg fun e he => (hE x e he).1,
    prod_congr rfl fun e he => (hE x e he).2,
    prod_congr rfl fun i _ => ENNReal.ofReal_toReal (hψ0 i (x i))]

omit [DecidableEq V] in
/-- The inequality `∑ i, log Z i - ∑ ij, log z ij ≤ log S`, with the edge sum written over the
ordered pairs, is `∏ i, Z i ≤ S * ∏ ij, z ij`. -/
private theorem prod_le_ofReal_mul_prod_of_sum_log_le {Z : V → ℝ≥0∞} {z : Sym2 V → ℝ≥0∞}
    (hZ : ∀ i, Z i ≠ 0 ∧ Z i ≠ ∞) (hz : ∀ e ∈ G.edgeFinset, z e ≠ 0 ∧ z e ≠ ∞) {S : ℝ}
    (hS : 0 < S) (h : ∑ i, log (Z i).toReal -
      (∑ i, ∑ k ∈ G.neighborFinset i, log (z s(i, k)).toReal) / 2 ≤ log S) :
    ∏ i, Z i ≤ ENNReal.ofReal S * ∏ e ∈ G.edgeFinset, z e := by
  have hZr (i : V) : 0 < (Z i).toReal := ENNReal.toReal_pos (hZ i).1 (hZ i).2
  have hzr : ∀ e ∈ G.edgeFinset, 0 < (z e).toReal := fun e he =>
    ENNReal.toReal_pos (hz e he).1 (hz e he).2
  have hsum : (∑ i, ∑ k ∈ G.neighborFinset i, log (z s(i, k)).toReal) / 2 =
      ∑ e ∈ G.edgeFinset, log (z e).toReal := by
    rw [G.sum_sum_neighborFinset_sym2 fun e => log (z e).toReal, nsmul_eq_mul, Nat.cast_two,
      mul_div_cancel_left₀ _ two_ne_zero]
  rw [hsum, ← log_prod fun i _ => (hZr i).ne', ← log_prod fun e he => (hzr e he).ne',
    sub_le_iff_le_add, ← log_mul hS.ne' (prod_pos hzr).ne'] at h
  have hreal := (log_le_log_iff (prod_pos fun i _ => hZr i) (mul_pos hS (prod_pos hzr))).1 h
  have h' := ENNReal.ofReal_le_ofReal hreal
  rwa [ENNReal.ofReal_mul hS.le, ENNReal.ofReal_prod_of_nonneg fun i _ => (hZr i).le,
    ENNReal.ofReal_prod_of_nonneg fun e he => (hzr e he).le,
    prod_congr rfl fun i _ => ENNReal.ofReal_toReal (hZ i).2,
    prod_congr rfl fun e he => ENNReal.ofReal_toReal (hz e he).2] at h'

/-- **Belief propagation is a lower bound for attractive binary models, at every fixed point**
(Ruozzi 2012): for spins in `ℤˣ`, positive weights with
`Ψ 1 (-1) * Ψ (-1) 1 ≤ Ψ 1 1 * Ψ (-1) (-1)` and positive finite messages, the Bethe partition
function `∏ i, Z i / ∏ ij, z ij` is at most the partition function, whatever the signs of the
magnetizations. The graph is arbitrary.

Informal proof: at a fixed point the normalized beliefs reparametrize the model, so their Bethe
functional is `∑ i, log Z i - ∑ ij, log z ij` (`sum_bethe_terms_eq_sum_log_sub`); it is at most
`log Z` by `sum_bethe_terms_le_log_sum_prod`. -/
theorem prod_sum_bpProduct_le_of_attractive_of_pos
    (hη : ∀ i j, G.Adj i j → ∀ s, bpProduct ψ Ψ (fun _ => Measure.count) η i
      ((G.neighborFinset i).erase j) s = c i j * η i j s)
    (hψ0 : ∀ i s, ψ i s ≠ 0 ∧ ψ i s ≠ ∞)
    (hΨ0 : ∀ i j, G.Adj i j → ∀ s t, Ψ i j s t ≠ 0 ∧ Ψ i j s t ≠ ∞)
    (hη0 : ∀ i j, G.Adj i j → ∀ s, η i j s ≠ 0 ∧ η i j s ≠ ∞)
    (hatt : ∀ i j, G.Adj i j → Ψ i j 1 (-1) * Ψ i j (-1) 1 ≤ Ψ i j 1 1 * Ψ i j (-1) (-1))
    {Z : V → ℝ≥0∞} (hZ : ∀ i, Z i =
      ∑ s, bpProduct ψ Ψ (fun _ => Measure.count) η i (G.neighborFinset i) s)
    {z : Sym2 V → ℝ≥0∞}
    (hz : ∀ i j, G.Adj i j → z s(i, j) = ∑ s, ∑ t, η i j s * Ψ i j s t * η j i t) :
    ∏ i, Z i ≤ (∑ x, G.pairWeight ψ Ψ hΨ univ x) * ∏ e ∈ G.edgeFinset, z e := by
  have hb := bpProduct_neighborFinset_ne_zero_ne_top hψ0 hΨ0 hη0
  have h0 (i : V) : Z i ≠ 0 := fun h =>
    (hb i 1).1 (sum_eq_zero_iff.1 (hZ i ▸ h) 1 (mem_univ _))
  have htop (i : V) : Z i ≠ ∞ := hZ i ▸ ENNReal.sum_ne_top.2 fun s _ => (hb i s).2
  have hedge := fun i j h =>
    sum_bpEdge_div_eq_bpProduct_div (i := i) (j := j) hη hΨ hZ h0 htop hz h
  -- the normalized beliefs, as real numbers
  set β : V → ℤˣ → ℝ := fun i s =>
    (bpProduct ψ Ψ (fun _ => Measure.count) η i (G.neighborFinset i) s / Z i).toReal with hβ
  set p : V → V → ℤˣ → ℤˣ → ℝ :=
    fun i j s t => (η i j s * Ψ i j s t * η j i t / z s(i, j)).toReal with hp
  have hW : ∀ i j, G.Adj i j → ∀ s t, η i j s * Ψ i j s t * η j i t ≠ 0 ∧
      η i j s * Ψ i j s t * η j i t ≠ ∞ := fun i j h s t =>
    ⟨mul_ne_zero (mul_ne_zero (hη0 i j h s).1 (hΨ0 i j h s t).1) (hη0 j i h.symm t).1,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (hη0 i j h s).2 (hΨ0 i j h s t).2)
        (hη0 j i h.symm t).2⟩
  have hpt : ∀ i j, G.Adj i j → ∀ s t, η i j s * Ψ i j s t * η j i t / z s(i, j) ≠ ∞ :=
    fun i j h s t => ENNReal.div_ne_top (hW i j h s t).2 (hedge i j h).1
  have hβ1 (i : V) : ∑ s, β i s = 1 := by
    simp only [hβ]
    rw [← ENNReal.toReal_sum fun s _ => ENNReal.div_ne_top (hb i s).2 (h0 i)]
    simp only [div_eq_mul_inv]
    rw [← sum_mul, ← hZ, ENNReal.mul_inv_cancel (h0 i) (htop i), ENNReal.toReal_one]
  have hrow : ∀ i j, G.Adj i j → ∀ s, ∑ t, p i j s t = β i s := fun i j h s => by
    simp only [hp, hβ]
    rw [← ENNReal.toReal_sum fun t _ => hpt i j h s t, (hedge i j h).2.2.2.1 s]
  have hcol : ∀ i j, G.Adj i j → ∀ t, ∑ s, p i j s t = β j t := fun i j h t => by
    simp only [hp, hβ]
    rw [← ENNReal.toReal_sum fun s _ => hpt i j h s t, (hedge i j h).2.2.2.2 t]
  have hlogp : ∀ i j, G.Adj i j → ∀ s t, log (p i j s t) = log (η i j s).toReal +
      log (Ψ i j s t).toReal + log (η j i t).toReal - log (z s(i, j)).toReal := fun i j h s t => by
    have h1 := (ENNReal.toReal_pos (hη0 i j h s).1 (hη0 i j h s).2).ne'
    have h2 := (ENNReal.toReal_pos (hΨ0 i j h s t).1 (hΨ0 i j h s t).2).ne'
    have h3 := (ENNReal.toReal_pos (hη0 j i h.symm t).1 (hη0 j i h.symm t).2).ne'
    have h4 := (ENNReal.toReal_pos (hedge i j h).1 (hedge i j h).2.1).ne'
    rw [← log_mul h1 h2, ← log_mul (mul_ne_zero h1 h2) h3,
      ← log_div (mul_ne_zero (mul_ne_zero h1 h2) h3) h4]
    simp only [hp, ENNReal.toReal_div, ENNReal.toReal_mul]
  have hfree := sum_bethe_terms_eq_sum_log_sub (G := G) β (fun i s => (ψ i s).toReal)
    (fun i j s t => (Ψ i j s t).toReal) p (fun i j s => (η i j s).toReal) (fun i => (Z i).toReal)
    (fun e => (z e).toReal) hβ1 hrow hcol
    (fun i s => log_add_degree_sub_one_mul_log_belief hη hψ0 hη0 (h0 i) (htop i)
      (fun k h => ⟨(hedge i k h).1, (hedge i k h).2.1, (hedge i k h).2.2.1⟩) (hb i s).1 (hb i s).2)
    hlogp
  have hΨr (i j : V) (s t : ℤˣ) : (Ψ i j s t).toReal = (Ψ j i t s).toReal := by rw [hΨ i j]
  have hle := sum_bethe_terms_le_log_sum_prod (G := G) (fun i s => (ψ i s).toReal) β
    (fun i j s t => (Ψ i j s t).toReal) p hΨr
    (fun i j s t => by
      simp only [hp]
      rw [Sym2.eq_swap, hΨ i j]
      ring_nf)
    (fun i s => ENNReal.toReal_pos (hψ0 i s).1 (hψ0 i s).2)
    (fun i j h s t => ENNReal.toReal_pos (hΨ0 i j h s t).1 (hΨ0 i j h s t).2)
    (fun i j h => by
      rw [← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top (hΨ0 i j h _ _).2 (hΨ0 i j h _ _).2)
        (hatt i j h))
    (fun i s => ENNReal.toReal_pos (ENNReal.div_ne_zero.2 ⟨(hb i s).1, htop i⟩)
      (ENNReal.div_ne_top (hb i s).2 (h0 i)))
    hβ1
    (fun i j h s t => ENNReal.toReal_pos
      (ENNReal.div_ne_zero.2 ⟨(hW i j h s t).1, (hedge i j h).2.1⟩) (hpt i j h s t))
    hrow
  rw [hfree] at hle
  have hS : 0 < ∑ x : V → ℤˣ, (∏ i, (ψ i (x i)).toReal) * ∏ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun i j => (Ψ i j (x i) (x j)).toReal, fun i j => hΨr i j _ _⟩ e := by
    refine sum_pos (fun x _ => mul_pos (prod_pos fun i _ =>
      ENNReal.toReal_pos (hψ0 i _).1 (hψ0 i _).2) (prod_pos fun e he => ?_)) univ_nonempty
    induction e with
    | _ i j =>
      have h := G.mem_edgeSet.1 (mem_edgeFinset.1 he)
      exact ENNReal.toReal_pos (hΨ0 i j h _ _).1 (hΨ0 i j h _ _).2
  rw [sum_pairWeight_eq_ofReal (fun i s => (hψ0 i s).2) (fun i j h s t => (hΨ0 i j h s t).2) hΨr]
  refine prod_le_ofReal_mul_prod_of_sum_log_le (fun i => ⟨h0 i, htop i⟩) (fun e he => ?_) hS hle
  induction e with
  | _ i j =>
    have h := G.mem_edgeSet.1 (mem_edgeFinset.1 he)
    exact ⟨(hedge i j h).1, (hedge i j h).2.1⟩

end FixedPoint

end SimpleGraph
