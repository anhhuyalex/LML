/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
import LeanMachineLearning.ForMathlib.MeasureTheory.ConditionalExpectation.EfronStein
import LeanMachineLearning.ForMathlib.Probability.Combinatorics.BinomialRandomGraph
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
import Mathlib.Data.Nat.Choose.Cast

/-!
# Self-averaging of free entropies on binomial random graphs

By the Efron-Stein inequality, a function of the binomial random graph `G(V, p)` that changes by
at most `L` when one pair of vertices is joined has variance at most `#pairs * p (1 - p) L²`. For a
model with bounded pairwise interactions this shows that the free entropy per vertex of a sparse
random graph, `p = c / |V|`, concentrates around its mean (Krzakala--Zdeborová, (6.16)).

## Main statements

* `SimpleGraph.variance_binomialRandom_le`: the variance bound.
* `SimpleGraph.abs_log_sum_exp_sup_edge_sub_le`: joining a pair of vertices changes the free
  entropy of a model with pairwise interactions bounded by `L` by at most `L`.
* `SimpleGraph.tendsto_binomialRandom_real_free_entropy_sub`: the free entropy per vertex of
  `G(V i, p i)` is within `ε` of its mean with probability tending to one, along any filter on
  which `|V i| → ∞`, if `|V i| p i ≤ c`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval Finset Function Real Filter
open scoped SimpleGraph Topology

namespace SimpleGraph

variable {V : Type*} [Finite V] {p : I}

open scoped Classical in
/-- Resetting one coordinate of a configuration of propositions to a new value changes `Φ` by a
square at most `L²` when it changes the coordinate, and by nothing otherwise. -/
private theorem sq_sub_update_le {κ : Type*} [DecidableEq κ] {Φ : (κ → Prop) → ℝ} {L : ℝ}
    (hflip : ∀ ω i, |Φ (update ω i True) - Φ (update ω i False)| ≤ L) (ω : κ → Prop) (i : κ)
    (c : Prop) : (Φ ω - Φ (update ω i c)) ^ 2 ≤ if ω i = c then 0 else L ^ 2 := by
  have hsq : (Φ (update ω i True) - Φ (update ω i False)) ^ 2 ≤ L ^ 2 :=
    sq_le_sq' (abs_le.1 (hflip ω i)).1 (abs_le.1 (hflip ω i)).2
  split_ifs with h
  · rw [← h, update_eq_self]
    simp
  · by_cases hi : ω i
    · have hc : c = False := eq_false fun hc => h (propext (iff_of_true hi hc))
      have hω : update ω i True = ω := by rw [← eq_true hi, update_eq_self]
      rw [hc]
      rwa [hω] at hsq
    · have hc : c = True := by
        by_contra hcc
        exact h (propext (iff_of_false hi fun hc => hcc (eq_true hc)))
      have hω : update ω i False = ω := by rw [← eq_false hi, update_eq_self]
      rw [hc]
      rw [hω] at hsq
      linarith only [hsq, show (Φ ω - Φ (update ω i True)) ^ 2 =
        (Φ (update ω i True) - Φ ω) ^ 2 by ring]

omit [Finite V] in
/-- Setting the pair `{u, v}` to present rather than absent joins `u` and `v`. -/
private theorem fromEdgeSet_update_true [DecidableEq {e : Sym2 V // ¬e.IsDiag}]
    (ω : {e : Sym2 V // ¬e.IsDiag} → Prop) (u v : V) (he : ¬s(u, v).IsDiag) :
    fromEdgeSet {e | ∃ h : ¬e.IsDiag, update ω ⟨s(u, v), he⟩ True ⟨e, h⟩} =
      fromEdgeSet {e | ∃ h : ¬e.IsDiag, update ω ⟨s(u, v), he⟩ False ⟨e, h⟩} ⊔ edge u v := by
  have hne : u ≠ v := by simpa using he
  rw [edge, ← fromEdgeSet_union]
  refine congrArg fromEdgeSet (Set.ext fun e => ?_)
  rcases eq_or_ne e s(u, v) with rfl | h
  · simp [hne]
  · simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, h, or_false]
    refine exists_congr fun hd => ?_
    rw [update_of_ne fun hh => h (congrArg Subtype.val hh),
      update_of_ne fun hh => h (congrArg Subtype.val hh)]

/-- **The variance of a function of a binomial random graph** that changes by at most `L` when a
pair of vertices is joined is at most `#pairs · p (1 - p) L²`. -/
theorem variance_binomialRandom_le {F : SimpleGraph V → ℝ} {L : ℝ}
    (hF : ∀ G u v, |F (G ⊔ edge u v) - F G| ≤ L) :
    Var[F; G(V, p)] ≤ Nat.card {e : Sym2 V // ¬e.IsDiag} * (p * (1 - p)) * L ^ 2 := by
  classical
  have := Fintype.ofFinite V
  set κ := {e : Sym2 V // ¬e.IsDiag}
  set Φ : (κ → Prop) → ℝ := fun ω => F (fromEdgeSet {e | ∃ h : ¬e.IsDiag, ω ⟨e, h⟩}) with hΦ
  set μ : Measure (κ → Prop) := Measure.pi fun _ => Ber(True, False, p)
  have hlaw : G(V, p).map (fun G (e : κ) => e.val ∈ G.edgeSet) = μ := by
    rw [map_mem_edgeSet_binomialRandom (f := fun e : κ => e.val) Subtype.val_injective
      fun e => e.property, Measure.infinitePi_eq_pi]
  have hF_eq : F = Φ ∘ fun G (e : κ) => e.val ∈ G.edgeSet := by
    funext G
    refine congrArg F (Eq.symm ?_)
    ext u v
    simp only [fromEdgeSet_adj, Set.mem_ofPred_eq, Sym2.mk_isDiag_iff, mem_edgeSet]
    exact ⟨fun h => h.1.2, fun h => ⟨⟨h.ne, h⟩, h.ne⟩⟩
  have hvar : Var[F; G(V, p)] = Var[Φ; μ] := by
    rw [← hlaw, variance_map (measurable_of_finite _).aemeasurable
      (measurable_of_countable _).aemeasurable, ← hF_eq]
  -- resampling one pair of vertices
  have hflip (ω : κ → Prop) (i : κ) : |Φ (update ω i True) - Φ (update ω i False)| ≤ L := by
    obtain ⟨⟨u, v⟩, he⟩ := i
    rw [hΦ]
    simp only
    rw [fromEdgeSet_update_true ω u v he]
    exact hF _ u v
  have hΦm : Measurable Φ := measurable_of_finite _
  have hΦ2 : MemLp Φ 2 μ := .of_discrete
  rw [hvar, variance_eq_integral hΦm.aemeasurable]
  refine (integral_sq_sub_integral_le_half_sum_of_sq_sub_le (fun _ : κ => Ber(True, False, p))
    hΦm hΦ2 (D := fun _ x c => if x = c then 0 else L ^ 2)
    (fun i ω c => sq_sub_update_le hflip ω i c) fun _ => .of_finite).trans_eq ?_
  have hD : ∫ q : Prop × Prop, (if q.1 = q.2 then 0 else L ^ 2)
      ∂(Ber(True, False, p)).prod Ber(True, False, p) = 2 * (p * (1 - p)) * L ^ 2 := by
    rw [integral_prod _ .of_finite]
    simp only [integral_bernoulliMeasure]
    simp
    ring
  simp only [hD, sum_const, card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  ring

omit [Finite V] in
private theorem abs_sum_edgeFinset_sup_edge_sub_le {f : Sym2 V → ℝ} {L : ℝ}
    (G : SimpleGraph V) (u v : V) [Fintype G.edgeSet] [Fintype (G ⊔ edge u v).edgeSet]
    (hL : 0 ≤ L) (hf : ∀ e, |f e| ≤ L) :
    |(∑ e ∈ (G ⊔ edge u v).edgeFinset, f e) - ∑ e ∈ G.edgeFinset, f e| ≤ L := by
  classical
  by_cases hG : G.Adj u v ∨ u = v
  · have : G ⊔ edge u v = G := by
      refine sup_eq_left.2 fun x y hxy => ?_
      rw [edge_adj] at hxy
      obtain ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hne⟩ := hxy
      · exact hG.resolve_right hne
      · exact (hG.resolve_right hne.symm).symm
    have h : (G ⊔ edge u v).edgeFinset = G.edgeFinset := by
      ext e
      simp only [mem_edgeFinset, this]
    rw [h, sub_self, abs_zero]
    exact hL
  · rw [not_or] at hG
    have : (G ⊔ edge u v).edgeFinset = insert s(u, v) G.edgeFinset := by
      ext e
      have hnd : ¬s(u, v).IsDiag := by simpa using hG.2
      simp only [mem_edgeFinset, edgeSet_sup, edgeSet_edge, Set.mem_union, Finset.mem_insert,
        Set.mem_sdiff, Set.mem_singleton_iff, Sym2.mem_diagSet]
      rw [or_comm]
      exact or_congr_left (and_iff_left_of_imp fun h1 => h1 ▸ hnd)
    rw [this, sum_insert (by simpa using hG.1), add_sub_cancel_right]
    exact hf _

omit [Finite V] in
/-- Joining a pair of vertices changes the free entropy of a model with pairwise interactions
bounded by `L` by at most `L`. -/
theorem abs_log_sum_exp_sup_edge_sub_le {α : Type*} [Fintype α] [Nonempty α] (h₀ : α → ℝ)
    {h : Sym2 V → α → ℝ} {L : ℝ} (hh : ∀ e a, |h e a| ≤ L) (G : SimpleGraph V) (u v : V)
    [Fintype G.edgeSet] [Fintype (G ⊔ edge u v).edgeSet] :
    |log (∑ a, exp (h₀ a + ∑ e ∈ (G ⊔ edge u v).edgeFinset, h e a)) -
      log (∑ a, exp (h₀ a + ∑ e ∈ G.edgeFinset, h e a))| ≤ L := by
  have hL : 0 ≤ L := (abs_nonneg _).trans (hh s(u, v) (Classical.arbitrary α))
  have hkey (a : α) := abs_sum_edgeFinset_sup_edge_sub_le G u v hL fun e => hh e a
  have := abs_log_sum_exp_sub_le_of_forall h₀
    (fun a => ∑ e ∈ (G ⊔ edge u v).edgeFinset, h e a) (fun a => ∑ e ∈ G.edgeFinset, h e a) hkey
  simpa only [add_comm (h₀ _)] using this

omit [Finite V] in
/-- Chebyshev's inequality for a function of `G(V, p)`, `|V| p ≤ c`, that changes by at most `L/|V|`
when a pair of vertices is joined. -/
private theorem binomialRandom_real_le_of_bounded_differences [Fintype V] (p : I) {L c ε : ℝ}
    (hp : Fintype.card V * (p : ℝ) ≤ c) (hV : 1 ≤ Fintype.card V) {F : SimpleGraph V → ℝ}
    (hF : ∀ G u v, |F (G ⊔ edge u v) - F G| ≤ L / Fintype.card V) (hε : 0 < ε) :
    G(V, p).real {G | ε ≤ |F G - ∫ H, F H ∂G(V, p)|} ≤
      c * L ^ 2 / (2 * ε ^ 2) / Fintype.card V := by
  have hN0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  have hp0 := p.property.1
  have hcard : (Nat.card {e : Sym2 V // ¬e.IsDiag} : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 2 := by
    classical
    rw [Nat.card_eq_fintype_card, Sym2.card_subtype_not_diag, Nat.cast_choose_two]
    linarith only [hN0, show (Fintype.card V : ℝ) * (Fintype.card V - 1) =
      (Fintype.card V : ℝ) ^ 2 - Fintype.card V by ring]
  have hvar : Var[F; G(V, p)] ≤ c * L ^ 2 / 2 / Fintype.card V := by
    refine (variance_binomialRandom_le hF).trans ((mul_le_mul_of_nonneg_right (mul_le_mul hcard
      (mul_le_of_le_one_right hp0 (sub_le_self _ hp0))
      (mul_nonneg hp0 (sub_nonneg.2 p.property.2)) (by positivity)) (sq_nonneg _)).trans ?_)
    rw [show (Fintype.card V : ℝ) ^ 2 / 2 * p * (L / Fintype.card V) ^ 2 =
      Fintype.card V * p * L ^ 2 / 2 / Fintype.card V by field_simp]
    gcongr
  refine (ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
    (meas_ge_le_variance_div_sq (.of_discrete) hε)).trans ?_
  refine (div_le_div_of_nonneg_right hvar (sq_nonneg _)).trans_eq ?_
  field_simp

/-- **Free entropies of sparse random graphs are self-averaging** (6.16): for bounded pairwise
interactions and edge probabilities `p i ≤ c / |V i|`, the free entropy per vertex of `G(V i, p i)`
concentrates around its mean as the number of vertices tends to infinity along a filter. -/
theorem tendsto_binomialRandom_real_free_entropy_sub {ι : Type*} {l : Filter ι}
    {V : ι → Type*} [∀ i, Fintype (V i)] {α : ι → Type*} [∀ i, Fintype (α i)]
    [∀ i, Nonempty (α i)] (hV : Tendsto (fun i => Fintype.card (V i)) l atTop)
    (h₀ : ∀ i, α i → ℝ) (h : ∀ i, Sym2 (V i) → α i → ℝ) {L c : ℝ}
    (hh : ∀ i e a, |h i e a| ≤ L) (p : ι → I) (hp : ∀ i, Fintype.card (V i) * (p i : ℝ) ≤ c)
    (Φ : ∀ i, SimpleGraph (V i) → ℝ)
    (hΦ : ∀ i G [Fintype G.edgeSet],
      Φ i G = log (∑ a, exp (h₀ i a + ∑ e ∈ G.edgeFinset, h i e a)) / Fintype.card (V i))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i => G(V i, p i).real {G | ε ≤ |Φ i G - ∫ H, Φ i H ∂G(V i, p i)|}) l
      (𝓝 0) := by
  classical
  have hbound : ∀ᶠ i in l, G(V i, p i).real {G | ε ≤ |Φ i G - ∫ H, Φ i H ∂G(V i, p i)|} ≤
      c * L ^ 2 / (2 * ε ^ 2) / Fintype.card (V i) := by
    filter_upwards [hV.eventually_ge_atTop 1] with i hi
    have hN0 : (0 : ℝ) < Fintype.card (V i) := by exact_mod_cast hi
    refine binomialRandom_real_le_of_bounded_differences (p i) (hp i) hi
      (fun G u v => ?_) hε
    rw [hΦ i (G ⊔ edge u v), hΦ i G]
    simp only [← sub_div, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right
      (abs_log_sum_exp_sup_edge_sub_le (h₀ i) (hh i) G u v) hN0.le
  exact squeeze_zero' (.of_forall fun _ => measureReal_nonneg) hbound
    ((tendsto_const_div_atTop_nhds_zero_nat _).comp hV)

end SimpleGraph
