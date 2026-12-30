/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.Branch
import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.ProdEdges
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.MarginalProd
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Marginal

/-!
# Belief propagation on trees for pairwise models

A pairwise model on a finite graph `G` has a state `x i : X i` at each vertex and the weight
`∏ i, ψ i (x i) * ∏ ij ∈ E, Ψ i j (x i) (x j)` with respect to a product `∏ i, μ i` of σ-finite
measures (Krzakala–Zdeborová, Section 4.2.1; counting measures give the sums of the notes).

The **message** `i → j` is a function on `X i`, and the belief propagation update is
`m i j s = ψ i s * ∏ k ∈ N i \ {j}, ∫ Ψ i k s t * m k i t ∂μ k t`, the product `bpProduct`.

## Main results

The belief propagation equations are `m i j = bpProduct ψ Ψ μ m i (N i \ {j})`. On finite state
spaces the partition function is a sum of real numbers
(`SimpleGraph.sum_pairWeight_univ_eq_ofReal`).

On a forest (`G.IsAcyclic`):

* `SimpleGraph.IsAcyclic.lmarginal_pairWeight_branch`: after enough parallel sweeps, from any
  initialization, the message `i → j` is the partial partition function of the branch at `i`
  seen from `j`;
* `SimpleGraph.IsAcyclic.lmarginal_pairWeight_eq_message`: the same for a solution of the
  belief propagation equations, which is equation (4.4);
* `SimpleGraph.IsAcyclic.iterate_normalized_bpProduct_eq`: the normalized algorithm converges to
  its unique solution.

On a tree (`G.IsTree`):

* `SimpleGraph.IsTree.map_eval_withDensity_pairWeight`: the vertex marginal has density
  `bpProduct m i (N i)`, equation (4.5);
* `SimpleGraph.IsTree.map_prod_withDensity_pairWeight`: the marginal of an edge has density
  `m i j s * Ψ i j s t * m j i t`;
* `SimpleGraph.IsTree.mul_prod_bpEdge_eq_prod_bpVertex`: the Bethe formula `Z ∏ᵢⱼ zᵢⱼ = ∏ᵢ zᵢ`.
-/

@[expose] public section

open MeasureTheory Function Finset
open scoped ENNReal

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ i, MeasurableSpace (X i)]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (ψ : ∀ i, X i → ℝ≥0∞) (Ψ : ∀ i j, X i → X j → ℝ≥0∞)
  (hΨ : ∀ i j s t, Ψ i j s t = Ψ j i t s) (μ : ∀ i, Measure (X i))

/-- The weight of the pairwise model induced on the vertex set `B`. -/
noncomputable def pairWeight (B : Finset V) (x : ∀ i, X i) : ℝ≥0∞ :=
  (∏ v ∈ B, ψ v (x v)) * ∏ e ∈ G.edgeFinset with e ∈ B.sym2,
    Sym2.lift ⟨fun i j => Ψ i j (x i) (x j), fun i j => hΨ i j _ _⟩ e

/-- The belief propagation product at `i` over the neighbours `T`, from the messages `m`. The
belief propagation equations (4.4) read `m i j = bpProduct ψ Ψ μ m i (N i \ {j})`, and the
marginal (4.5) is the same product over all of `N i`. -/
noncomputable def bpProduct (m : ∀ i _ : V, X i → ℝ≥0∞) (i : V) (T : Finset V) (s : X i) : ℝ≥0∞ :=
  ψ i s * ∏ k ∈ T, ∫⁻ t, Ψ i k s t * m k i t ∂μ k

variable {G ψ Ψ hΨ μ}

omit [∀ i, MeasurableSpace (X i)] in
theorem pairWeight_apply (B : Finset V) (x : ∀ i, X i) :
    G.pairWeight ψ Ψ hΨ B x = (∏ v ∈ B, ψ v (x v)) * ∏ e ∈ G.edgeFinset with e ∈ B.sym2,
      Sym2.lift ⟨fun i j => Ψ i j (x i) (x j), fun i j => hΨ i j _ _⟩ e := rfl

omit [∀ i, MeasurableSpace (X i)] in
/-- The weight of the whole pairwise model is the product over all vertices and all edges. -/
theorem pairWeight_univ (x : ∀ i, X i) :
    G.pairWeight ψ Ψ hΨ univ x = (∏ v, ψ v (x v)) * ∏ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun i j => Ψ i j (x i) (x j), fun i j => hΨ i j _ _⟩ e := by
  rw [pairWeight_apply, filter_true_of_mem fun e _ => by simp]

omit [∀ i, MeasurableSpace (X i)] in
/-- On finite state spaces the partition function of finite weights is a sum of real numbers. -/
theorem sum_pairWeight_univ_eq_ofReal [∀ i, Fintype (X i)] (hψ0 : ∀ i s, ψ i s ≠ ∞)
    (hΨ0 : ∀ i j, G.Adj i j → ∀ s t, Ψ i j s t ≠ ∞) :
    ∑ x, G.pairWeight ψ Ψ hΨ univ x = ENNReal.ofReal (∑ x : ∀ i, X i,
      (∏ i, (ψ i (x i)).toReal) * ∏ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun i j => (Ψ i j (x i) (x j)).toReal,
          fun i j => congrArg ENNReal.toReal (hΨ i j _ _)⟩ e) := by
  have hE (x : ∀ i, X i) : ∀ e ∈ G.edgeFinset,
      0 ≤ Sym2.lift ⟨fun i j => (Ψ i j (x i) (x j)).toReal,
        fun i j => congrArg ENNReal.toReal (hΨ i j _ _)⟩ e ∧
      ENNReal.ofReal (Sym2.lift ⟨fun i j => (Ψ i j (x i) (x j)).toReal,
          fun i j => congrArg ENNReal.toReal (hΨ i j _ _)⟩ e) =
        Sym2.lift ⟨fun i j => Ψ i j (x i) (x j), fun i j => hΨ i j _ _⟩ e := fun e he => by
    induction e with
    | _ i j =>
      have h := G.mem_edgeSet.1 (mem_edgeFinset.1 he)
      exact ⟨ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hΨ0 i j h _ _)⟩
  rw [ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg
    (prod_nonneg fun i _ => ENNReal.toReal_nonneg) (prod_nonneg fun e he => (hE x e he).1)]
  refine sum_congr rfl fun x _ => ?_
  rw [pairWeight_univ, ENNReal.ofReal_mul (prod_nonneg fun i _ => ENNReal.toReal_nonneg),
    ENNReal.ofReal_prod_of_nonneg fun i _ => ENNReal.toReal_nonneg,
    ENNReal.ofReal_prod_of_nonneg fun e he => (hE x e he).1]
  exact congrArg₂ _ (prod_congr rfl fun i _ => (ENNReal.ofReal_toReal (hψ0 i (x i))).symm)
    (prod_congr rfl fun e he => (hE x e he).2.symm)

omit [∀ i, MeasurableSpace (X i)] in
/-- The real partition function on finite state spaces, for finite weights. -/
theorem toReal_sum_pairWeight_univ [∀ i, Fintype (X i)] (hψ0 : ∀ i s, ψ i s ≠ ∞)
    (hΨ0 : ∀ i j, G.Adj i j → ∀ s t, Ψ i j s t ≠ ∞) :
    (∑ x, G.pairWeight ψ Ψ hΨ univ x).toReal = ∑ x : ∀ i, X i,
      (∏ i, (ψ i (x i)).toReal) * ∏ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun i j => (Ψ i j (x i) (x j)).toReal,
          fun i j => congrArg ENNReal.toReal (hΨ i j _ _)⟩ e := by
  rw [sum_pairWeight_univ_eq_ofReal hψ0 hΨ0, ENNReal.toReal_ofReal]
  refine sum_nonneg fun x _ => mul_nonneg (prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
    (prod_nonneg fun e _ => ?_)
  induction e with
  | _ i j => exact ENNReal.toReal_nonneg

omit [∀ i, MeasurableSpace (X i)] in
@[simp]
theorem pairWeight_empty (x : ∀ i, X i) : G.pairWeight ψ Ψ hΨ ∅ x = 1 := by
  simp [pairWeight_apply]

omit [∀ i, MeasurableSpace (X i)] in
@[simp]
theorem pairWeight_singleton (i : V) (x : ∀ i, X i) :
    G.pairWeight ψ Ψ hΨ {i} x = ψ i (x i) := by
  rw [pairWeight_apply, prod_singleton, prod_eq_one, mul_one]
  intro e he
  rw [mem_filter, mem_edgeFinset] at he
  induction e with
  | _ a b =>
    rw [mk_mem_sym2_iff, mem_singleton, mem_singleton] at he
    obtain ⟨h, rfl, rfl⟩ := he
    exact absurd h (G.irrefl)

section bpProduct

variable {m m' : ∀ i _ : V, X i → ℝ≥0∞} {i k : V} {T : Finset V} {s : X i}

omit [Fintype V] [DecidableEq V]

theorem bpProduct_apply :
    bpProduct ψ Ψ μ m i T s = ψ i s * ∏ k ∈ T, ∫⁻ t, Ψ i k s t * m k i t ∂μ k := rfl

@[simp]
theorem bpProduct_empty : bpProduct ψ Ψ μ m i ∅ s = ψ i s := by simp [bpProduct_apply]

@[simp]
theorem bpProduct_singleton :
    bpProduct ψ Ψ μ m i {k} s = ψ i s * ∫⁻ t, Ψ i k s t * m k i t ∂μ k := by
  simp [bpProduct_apply]

theorem bpProduct_insert [DecidableEq V] (hk : k ∉ T) :
    bpProduct ψ Ψ μ m i (insert k T) s =
      bpProduct ψ Ψ μ m i T s * ∫⁻ t, Ψ i k s t * m k i t ∂μ k := by
  simp only [bpProduct_apply, prod_insert hk]
  ring

/-- The belief propagation product at `i` only uses the messages `k → i`, `k ∈ T`. -/
theorem bpProduct_congr (h : ∀ k ∈ T, m k i = m' k i) :
    bpProduct ψ Ψ μ m i T = bpProduct ψ Ψ μ m' i T := by
  funext s
  rw [bpProduct_apply, bpProduct_apply, prod_congr rfl fun k hk => by rw [h k hk]]

/-- Rescaling the messages rescales the belief propagation product. -/
theorem bpProduct_mul_const (m : ∀ i _ : V, X i → ℝ≥0∞) {c : V → V → ℝ≥0∞}
    (hc : ∀ k ∈ T, c k i ≠ ∞) (s : X i) :
    bpProduct ψ Ψ μ (fun i j s => m i j s * c i j) i T s =
      bpProduct ψ Ψ μ m i T s * ∏ k ∈ T, c k i := by
  rw [bpProduct_apply, bpProduct_apply, mul_assoc, ← prod_mul_distrib]
  refine congrArg (ψ i s * ·) (prod_congr rfl fun k hk => ?_)
  simp only [← mul_assoc]
  rw [lintegral_mul_const' _ _ (hc k hk)]

end bpProduct

/-- Messages which solve the belief propagation equations on the edges of the graph extend to a
solution for all pairs of vertices: the equation at `(i, j)` only uses messages on edges. -/
theorem exists_forall_eq_bpProduct {m₀ : ∀ i _ : V, X i → ℝ≥0∞}
    (h : ∀ i j, G.Adj i j → bpProduct ψ Ψ μ m₀ i ((G.neighborFinset i).erase j) = m₀ i j) :
    ∃ m : ∀ i _ : V, X i → ℝ≥0∞, (∀ i j, G.Adj i j → m i j = m₀ i j) ∧
      ∀ i j, m i j = bpProduct ψ Ψ μ m i ((G.neighborFinset i).erase j) :=
  ⟨fun i j => bpProduct ψ Ψ μ m₀ i ((G.neighborFinset i).erase j), h, fun i _ =>
    bpProduct_congr fun k hk =>
      (h k i ((mem_neighborFinset ..).1 (mem_of_mem_erase hk)).symm).symm⟩

/-- **Normalized belief propagation**, equations (4.6) and (4.8): normalizing a solution of the
belief propagation equations solves the normalized ones. -/
theorem normalized_bpProduct_eq {m : ∀ i _ : V, X i → ℝ≥0∞}
    (hm : ∀ i j, m i j = bpProduct ψ Ψ μ m i ((G.neighborFinset i).erase j))
    (h0 : ∀ i j, G.Adj i j → ∫⁻ s, m i j s ∂μ i ≠ 0)
    (htop : ∀ i j, G.Adj i j → ∫⁻ s, m i j s ∂μ i ≠ ∞)
    {η : ∀ i _ : V, X i → ℝ≥0∞} (hη : η = fun i j s => m i j s * (∫⁻ t, m i j t ∂μ i)⁻¹)
    (i j : V) :
    η i j = fun s => bpProduct ψ Ψ μ η i ((G.neighborFinset i).erase j) s /
      ∫⁻ t, bpProduct ψ Ψ μ η i ((G.neighborFinset i).erase j) t ∂μ i := by
  set C : ℝ≥0∞ := ∏ k ∈ (G.neighborFinset i).erase j, (∫⁻ t, m k i t ∂μ k)⁻¹ with hC
  have hadj : ∀ k ∈ (G.neighborFinset i).erase j, G.Adj k i := fun k hk =>
    ((mem_neighborFinset ..).1 (mem_of_mem_erase hk)).symm
  have hC0 : C ≠ 0 := prod_ne_zero_iff.2 fun k hk => ENNReal.inv_ne_zero.2 (htop k i (hadj k hk))
  have hCt : C ≠ ∞ :=
    ENNReal.prod_ne_top fun k hk => ENNReal.inv_ne_top.2 (h0 k i (hadj k hk))
  have hstep : ∀ t, bpProduct ψ Ψ μ η i ((G.neighborFinset i).erase j) t = m i j t * C :=
    fun t => by
      rw [hη, bpProduct_mul_const m fun k hk => ENNReal.inv_ne_top.2 (h0 k i (hadj k hk)), ← hC,
        ← hm i j]
  funext s
  simp only [hstep]
  rw [lintegral_mul_const' _ _ hCt, ENNReal.mul_div_mul_right _ _ hC0 hCt, div_eq_mul_inv, hη]

theorem measurable_pairWeight (hψ : ∀ i, Measurable (ψ i))
    (hΨm : ∀ i j, Measurable (uncurry (Ψ i j))) (B : Finset V) :
    Measurable (G.pairWeight ψ Ψ hΨ B) := by
  refine Measurable.mul (Finset.measurable_prod _ fun v _ => (hψ v).comp (measurable_pi_apply v))
    (Finset.measurable_prod _ fun e _ => ?_)
  induction e with
  | _ i j => exact (hΨm i j).comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))

omit [∀ i, MeasurableSpace (X i)] in
theorem dependsOn_pairWeight (B : Finset V) : DependsOn (G.pairWeight ψ Ψ hΨ B) B := by
  intro x y h
  simp only [pairWeight_apply]
  congr 1
  · exact prod_congr rfl fun v hv => by rw [h v hv]
  refine prod_congr rfl fun e he => ?_
  induction e with
  | _ i j =>
    rw [mem_filter, mk_mem_sym2_iff] at he
    simp only [Sym2.lift_mk]
    rw [h i he.2.1, h j he.2.2]

omit [Fintype V] [DecidableEq V] in
theorem measurable_bpProduct [∀ i, SigmaFinite (μ i)] (hψ : ∀ i, Measurable (ψ i))
    (hΨm : ∀ i j, Measurable (uncurry (Ψ i j))) {m : ∀ i _ : V, X i → ℝ≥0∞}
    (hm : ∀ i j, Measurable (m i j)) (i : V) (T : Finset V) :
    Measurable (bpProduct ψ Ψ μ m i T) := by
  refine (hψ i).mul (Finset.measurable_prod _ fun k _ => ?_)
  refine Measurable.lintegral_prod_right' (f := fun p : X i × X k => Ψ i k p.1 p.2 * m k i p.2) ?_
  exact (hΨm i k).mul ((hm k i).comp measurable_snd)

/-- **The belief propagation algorithm on a forest**: parallel sweeps of the normalized equations
reach the solution from every initialization, after as many sweeps as there are vertices. In
particular there is at most one solution. -/
theorem IsAcyclic.iterate_normalized_bpProduct_eq (hG : G.IsAcyclic)
    {η : ∀ i _ : V, X i → ℝ≥0∞}
    (hη : ∀ i j, η i j = fun s => bpProduct ψ Ψ μ η i ((G.neighborFinset i).erase j) s /
      ∫⁻ t, bpProduct ψ Ψ μ η i ((G.neighborFinset i).erase j) t ∂μ i)
    (η₀ : ∀ i _ : V, X i → ℝ≥0∞) {n : ℕ} (hn : Fintype.card V ≤ n) :
    (fun m i j s => bpProduct ψ Ψ μ m i ((G.neighborFinset i).erase j) s /
      ∫⁻ t, bpProduct ψ Ψ μ m i ((G.neighborFinset i).erase j) t ∂μ i)^[n] η₀ = η := by
  refine funext fun i => funext fun j => ?_
  refine hG.iterate_messagePassing_eq_of_isFixedPt (fun i j m m' h => ?_)
    (funext₂ fun i j => (hη i j).symm) ((card_le_univ _).trans hn) η₀
  funext s
  rw [bpProduct_congr h]

/-- On a finite alphabet with positive finite vertex weights and the counting measure, the
messages of a forest are positive and finite, as soon as the edge weights are finite and every
state has a partner state of positive weight (an indicator of a relation, for instance). -/
theorem IsAcyclic.message_ne_zero_ne_top [∀ i, Finite (X i)]
    [∀ i, MeasurableSingletonClass (X i)] (hG : G.IsAcyclic)
    (hψ : ∀ i s, ψ i s ≠ 0 ∧ ψ i s ≠ ∞)
    (hΨ' : ∀ i j s, (∀ t, Ψ i j s t ≠ ∞) ∧ ∃ t, Ψ i j s t ≠ 0)
    {m : ∀ i _ : V, X i → ℝ≥0∞}
    (hm : ∀ i j, m i j = bpProduct ψ Ψ (fun _ => Measure.count) m i ((G.neighborFinset i).erase j))
    (i j : V) (s : X i) : m i j s ≠ 0 ∧ m i j s ≠ ∞ := by
  have hsum : ∀ (i : V) (f : X i → ℝ≥0∞), (∀ s, f s ≠ ∞) → (∃ s, f s ≠ 0) →
      ∫⁻ s, f s ∂Measure.count ≠ 0 ∧ ∫⁻ s, f s ∂Measure.count ≠ ∞ := fun i f hf hf0 => by
    have := Fintype.ofFinite (X i)
    rw [lintegral_count, tsum_fintype]
    refine ⟨fun h => ?_, ENNReal.sum_ne_top.2 fun s _ => hf s⟩
    obtain ⟨s, hs⟩ := hf0
    exact hs (sum_eq_zero_iff.1 h s (mem_univ s))
  set F := fun (m : ∀ i _ : V, X i → ℝ≥0∞) i j =>
    bpProduct ψ Ψ (fun _ => Measure.count) m i ((G.neighborFinset i).erase j) with hF
  have h : ∀ (n : ℕ) i j s,
      F^[n] (fun _ _ _ => 1) i j s ≠ 0 ∧ F^[n] (fun _ _ _ => 1) i j s ≠ ∞ := by
    intro n
    induction n with
    | zero => exact fun _ _ _ => ⟨one_ne_zero, ENNReal.one_ne_top⟩
    | succ n ih =>
      intro i j s
      rw [iterate_succ_apply']
      have hk : ∀ k, ∫⁻ t, Ψ i k s t * F^[n] (fun _ _ _ => 1) k i t ∂Measure.count ≠ 0 ∧
          ∫⁻ t, Ψ i k s t * F^[n] (fun _ _ _ => 1) k i t ∂Measure.count ≠ ∞ :=
        fun k => hsum k _ (fun t => ENNReal.mul_ne_top ((hΨ' i k s).1 t) (ih k i t).2)
          (let ⟨t, ht⟩ := (hΨ' i k s).2; ⟨t, mul_ne_zero ht (ih k i t).1⟩)
      exact ⟨mul_ne_zero (hψ i s).1 (prod_ne_zero_iff.2 fun k _ => (hk k).1),
        ENNReal.mul_ne_top (hψ i s).2 (ENNReal.prod_ne_top fun k _ => (hk k).2)⟩
  rw [← hG.iterate_messagePassing_eq_of_isFixedPt (F := F)
    (fun _ _ _ _ h => bpProduct_congr h) (funext₂ fun i j => (hm i j).symm)
    (le_refl (G.branch i j).card) fun _ _ _ => 1]
  exact h _ _ _ _

omit [∀ i, MeasurableSpace (X i)] in
/-- **Factorization of the weight** of a vertex and the branches at some of its neighbours. -/
theorem IsAcyclic.pairWeight_insert_biUnion_branch (hG : G.IsAcyclic) {i : V} {T : Finset V}
    (hT : ∀ k ∈ T, G.Adj i k) (x : ∀ i, X i) :
    G.pairWeight ψ Ψ hΨ (insert i (T.biUnion fun k => G.branch k i)) x =
      ψ i (x i) * ∏ k ∈ T, Ψ i k (x i) (x k) * G.pairWeight ψ Ψ hΨ (G.branch k i) x := by
  have hi : i ∉ T.biUnion fun k => G.branch k i := by
    rw [mem_biUnion]
    rintro ⟨k, hk, h⟩
    exact hG.notMem_branch (hT k hk).symm h
  have hdisj := hG.pairwiseDisjoint_branch hT
  have hE : (T : Set V).PairwiseDisjoint fun k =>
      {e ∈ G.edgeFinset | e ∈ (G.branch k i).sym2} := fun k hk l hl hkl => by
    refine Finset.disjoint_left.2 fun e he he' => ?_
    induction e with
    | _ a b =>
      rw [mem_filter, mk_mem_sym2_iff] at he he'
      exact Finset.disjoint_left.1 (hdisj hk hl hkl) he.2.1 he'.2.1
  have hsep : Disjoint (T.image fun k => s(i, k))
      (T.biUnion fun k => {e ∈ G.edgeFinset | e ∈ (G.branch k i).sym2}) := by
    refine Finset.disjoint_left.2 fun e he he' => ?_
    obtain ⟨k, -, rfl⟩ := mem_image.1 he
    obtain ⟨l, hl, h⟩ := mem_biUnion.1 he'
    rw [mem_filter, mk_mem_sym2_iff] at h
    exact hG.notMem_branch (hT l hl).symm h.2.1
  simp only [pairWeight_apply]
  have hedges (F : Sym2 V → ℝ≥0∞) :
      ∏ e ∈ G.edgeFinset with e ∈ (insert i (T.biUnion fun k => G.branch k i)).sym2, F e =
        (∏ k ∈ T, F s(i, k)) *
          ∏ k ∈ T, ∏ e ∈ G.edgeFinset with e ∈ (G.branch k i).sym2, F e := by
    rw [hG.filter_edgeFinset_insert_biUnion_branch hT, prod_union hsep, prod_biUnion hE,
      prod_image fun a _ b _ h => Sym2.congr_right.1 h]
  rw [prod_insert hi, prod_biUnion hdisj, hedges]
  simp only [Sym2.lift_mk, prod_mul_distrib]
  ring

/-- **The recursion for partial partition functions.** If the messages `k → i`, `k ∈ T`, are the
partial partition functions of the branches, then marginalizing the branches gives the belief
propagation product at `i`. -/
theorem IsAcyclic.lmarginal_pairWeight_insert [∀ i, SigmaFinite (μ i)] (hG : G.IsAcyclic)
    (hψ : ∀ i, Measurable (ψ i)) (hΨm : ∀ i j, Measurable (uncurry (Ψ i j)))
    {m : ∀ i _ : V, X i → ℝ≥0∞} {i : V} {T : Finset V} (hT : ∀ k ∈ T, G.Adj i k)
    (hm : ∀ k ∈ T, ∀ y : ∀ i, X i,
      (∫⋯∫⁻_(G.branch k i).erase k, G.pairWeight ψ Ψ hΨ (G.branch k i) ∂μ) y = m k i (y k))
    (x : ∀ i, X i) :
    (∫⋯∫⁻_T.biUnion fun k => G.branch k i,
      G.pairWeight ψ Ψ hΨ (insert i (T.biUnion fun k => G.branch k i)) ∂μ) x =
      bpProduct ψ Ψ μ m i T (x i) := by
  have hi : ∀ k ∈ T, i ∉ G.branch k i := fun k hk => hG.notMem_branch (hT k hk).symm
  set w : V → (∀ i, X i) → ℝ≥0∞ := fun k => G.pairWeight ψ Ψ hΨ (G.branch k i) with hw
  have hwm : ∀ k, Measurable (w k) := fun k => measurable_pairWeight hψ hΨm _
  set f : V → (∀ i, X i) → ℝ≥0∞ := fun k x => Ψ i k (x i) (x k) * w k x with hf
  have hfm : ∀ k, Measurable (f k) := fun k =>
    ((hΨm i k).comp ((measurable_pi_apply i).prodMk (measurable_pi_apply k))).mul (hwm k)
  have hfac : G.pairWeight ψ Ψ hΨ (insert i (T.biUnion fun k => G.branch k i)) =
      fun x => ψ i (x i) * ∏ k ∈ T, f k x :=
    funext fun x => hG.pairWeight_insert_biUnion_branch hT x
  have hψi : DependsOn (fun x : ∀ i, X i => ψ i (x i))
      (↑(T.biUnion fun k => G.branch k i))ᶜ := fun a b h => by
    have : i ∉ T.biUnion fun k => G.branch k i := by
      rw [mem_biUnion]
      rintro ⟨k, hk, h⟩
      exact hi k hk h
    exact congrArg (ψ i) (h i this)
  rw [hfac, lmarginal_mul_of_dependsOn
    (Finset.measurable_prod _ fun k _ => hfm k) hψi,
    lmarginal_biUnion_prod T (fun k => G.branch k i) (fun k => insert i (G.branch k i : Set V)) f
      (fun k _ => hfm k) (hG.pairwiseDisjoint_branch hT)]
  rotate_left
  · intro k _ a b h
    have hk : k ∈ (G.branch k i : Set V) := self_mem_branch
    simp only [hf, hw]
    rw [h i (Set.mem_insert _ _), h k (Set.mem_insert_of_mem _ hk),
      dependsOn_pairWeight (G.branch k i) fun v hv => h v (Set.mem_insert_of_mem _ hv)]
  · intro k hk l hl hkl
    refine Set.disjoint_insert_left.2 ⟨hi l hl, ?_⟩
    exact Finset.disjoint_coe.2 (hG.pairwiseDisjoint_branch hT hk hl hkl)
  simp only [bpProduct_apply]
  refine congrArg (ψ i (x i) * ·) (prod_congr rfl fun k hk => ?_)
  -- marginalize the root of the branch last
  have hins : insert k ((G.branch k i).erase k) = G.branch k i := insert_erase self_mem_branch
  have hik : i ≠ k := (hT k hk).ne
  conv_lhs => rw [← hins]
  rw [lmarginal_insert _ (hfm k) (notMem_erase _ _)]
  refine lintegral_congr fun t => ?_
  have hΨd : DependsOn (fun x : ∀ i, X i => Ψ i k (x i) (x k))
      (↑((G.branch k i).erase k))ᶜ := fun a b h =>
    congrArg₂ (Ψ i k) (h i fun h => hi k hk (mem_of_mem_erase h)) (h k (notMem_erase _ _))
  rw [hf, lmarginal_mul_of_dependsOn (hwm k) hΨd]
  simp only
  rw [hm k hk, update_self, update_of_ne hik]

/-- **Message passing computes the partial partition functions** (4.4): after at least as many
parallel sweeps as the branch at `i` seen from `j` has vertices, from any initialization, the
message `i → j` is the partition function of that branch with the state of `i` fixed. -/
theorem IsAcyclic.lmarginal_pairWeight_branch [∀ i, SigmaFinite (μ i)] (hG : G.IsAcyclic)
    (hψ : ∀ i, Measurable (ψ i)) (hΨm : ∀ i j, Measurable (uncurry (Ψ i j)))
    (m : ∀ i _ : V, X i → ℝ≥0∞) {n : ℕ} {i j : V} (hn : (G.branch i j).card ≤ n)
    (x : ∀ i, X i) :
    (∫⋯∫⁻_(G.branch i j).erase i, G.pairWeight ψ Ψ hΨ (G.branch i j) ∂μ) x =
      (fun m i j => bpProduct ψ Ψ μ m i ((G.neighborFinset i).erase j))^[n] m i j (x i) := by
  induction n generalizing i j x with
  | zero => exact absurd hn card_branch_pos.not_ge
  | succ n ih =>
    set T := (G.neighborFinset i).erase j with hT
    have hadj : ∀ k ∈ T, G.Adj i k := fun k hk =>
      (mem_neighborFinset ..).1 (mem_of_mem_erase hk)
    have hins := hG.insert_biUnion_branch i j
    have hi : i ∉ T.biUnion fun k => G.branch k i := by
      rw [mem_biUnion]
      rintro ⟨k, hk, h⟩
      exact hG.notMem_branch (hadj k hk).symm h
    have herase : (G.branch i j).erase i = T.biUnion fun k => G.branch k i := by
      rw [← hins, ← hT, erase_insert hi]
    rw [herase, ← hins, ← hT, iterate_succ_apply']
    refine hG.lmarginal_pairWeight_insert hψ hΨm hadj (fun k hk y => ?_) x
    have hk' := mem_erase.1 (hT ▸ hk)
    have := hG.card_branch_lt (hadj k hk) hk'.1
    exact ih (by omega) y

/-- **Equation (4.4):** any solution of the belief propagation equations on a forest consists of
the partial partition functions. -/
theorem IsAcyclic.lmarginal_pairWeight_eq_message [∀ i, SigmaFinite (μ i)]
    (hG : G.IsAcyclic) (hψ : ∀ i, Measurable (ψ i))
    (hΨm : ∀ i j, Measurable (uncurry (Ψ i j))) {m : ∀ i _ : V, X i → ℝ≥0∞}
    (hm : ∀ i j, m i j = bpProduct ψ Ψ μ m i ((G.neighborFinset i).erase j))
    (i j : V) (x : ∀ i, X i) :
    (∫⋯∫⁻_(G.branch i j).erase i, G.pairWeight ψ Ψ hΨ (G.branch i j) ∂μ) x = m i j (x i) := by
  have hfix : IsFixedPt (fun m i j => bpProduct ψ Ψ μ m i ((G.neighborFinset i).erase j)) m :=
    funext₂ fun i j => (hm i j).symm
  rw [hG.lmarginal_pairWeight_branch hψ hΨm m le_rfl x, (hfix.iterate _).eq]

/-- The solution of the belief propagation equations is measurable. -/
theorem IsAcyclic.measurable_message [∀ i, SigmaFinite (μ i)] (hG : G.IsAcyclic)
    (hψ : ∀ i, Measurable (ψ i)) (hΨm : ∀ i j, Measurable (uncurry (Ψ i j)))
    {m : ∀ i _ : V, X i → ℝ≥0∞}
    (hm : ∀ i j, m i j = bpProduct ψ Ψ μ m i ((G.neighborFinset i).erase j))
    (i j : V) : Measurable (m i j) := by
  set F := fun (m : ∀ i _ : V, X i → ℝ≥0∞) i j =>
    bpProduct ψ Ψ μ m i ((G.neighborFinset i).erase j) with hF
  have h : ∀ (n : ℕ) i j, Measurable (F^[n] (fun _ _ _ => 1) i j) := by
    intro n
    induction n with
    | zero => exact fun _ _ => measurable_const
    | succ n ih =>
      intro i j
      rw [iterate_succ_apply']
      exact measurable_bpProduct hψ hΨm ih _ _
  rw [← hG.iterate_messagePassing_eq_of_isFixedPt (F := F)
    (fun _ _ _ _ h => bpProduct_congr h) (funext₂ fun i j => (hm i j).symm)
    (le_refl (G.branch i j).card) fun _ _ _ => 1]
  exact h _ _ _

section Tree

variable [∀ i, SigmaFinite (μ i)] [∀ i, Nonempty (X i)] {m : ∀ i _ : V, X i → ℝ≥0∞}

omit [∀ i, Nonempty (X i)] in
/-- **Equation (4.5):** on a tree, marginalizing all vertices but `i` gives the belief
propagation product over all neighbours of `i`. -/
theorem IsTree.lmarginal_pairWeight_univ (hG : G.IsTree) (hψ : ∀ i, Measurable (ψ i))
    (hΨm : ∀ i j, Measurable (uncurry (Ψ i j)))
    (hm : ∀ i j, m i j = bpProduct ψ Ψ μ m i ((G.neighborFinset i).erase j)) (i : V)
    (x : ∀ i, X i) :
    (∫⋯∫⁻_univ.erase i, G.pairWeight ψ Ψ hΨ univ ∂μ) x =
      bpProduct ψ Ψ μ m i (G.neighborFinset i) (x i) := by
  have hadj : ∀ k ∈ G.neighborFinset i, G.Adj i k := fun k hk => (mem_neighborFinset ..).1 hk
  have hi : i ∉ (G.neighborFinset i).biUnion fun k => G.branch k i := by
    rw [mem_biUnion]
    rintro ⟨k, hk, h⟩
    exact hG.isAcyclic.notMem_branch (hadj k hk).symm h
  have herase : univ.erase i = (G.neighborFinset i).biUnion fun k => G.branch k i := by
    rw [← hG.insert_biUnion_branch i, erase_insert hi]
  rw [herase, ← hG.insert_biUnion_branch i]
  exact hG.isAcyclic.lmarginal_pairWeight_insert hψ hΨm hadj
    (fun k _ y => hG.isAcyclic.lmarginal_pairWeight_eq_message hψ hΨm hm k i y) x

/-- **Expectation of a function of one vertex**: it only sees the belief propagation product at
that vertex. -/
theorem IsTree.lintegral_mul_pairWeight (hG : G.IsTree) (hψ : ∀ i, Measurable (ψ i))
    (hΨm : ∀ i j, Measurable (uncurry (Ψ i j)))
    (hm : ∀ i j, m i j = bpProduct ψ Ψ μ m i ((G.neighborFinset i).erase j)) (i : V)
    {g : X i → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g (x i) * G.pairWeight ψ Ψ hΨ univ x ∂Measure.pi μ =
      ∫⁻ s, g s * bpProduct ψ Ψ μ m i (G.neighborFinset i) s ∂μ i := by
  have x : ∀ i, X i := Classical.arbitrary _
  have hW := measurable_pairWeight (G := G) (hΨ := hΨ) hψ hΨm univ
  have hF : Measurable fun x : ∀ i, X i => g (x i) * G.pairWeight ψ Ψ hΨ univ x :=
    (hg.comp (measurable_pi_apply i)).mul hW
  have h := lmarginal_insert (μ := μ) _ hF (notMem_erase i univ) x
  rw [insert_erase (mem_univ i)] at h
  rw [lintegral_eq_lmarginal_univ x, h]
  refine lintegral_congr fun s => ?_
  have hgd : DependsOn (fun x : ∀ i, X i => g (x i)) (↑(univ.erase i))ᶜ := fun a b h =>
    congrArg g (h i (notMem_erase _ _))
  rw [lmarginal_mul_of_dependsOn hW hgd]
  simp only [update_self]
  rw [hG.lmarginal_pairWeight_univ hψ hΨm hm i, update_self]

/-- The partition function from the marginal at any vertex: `Z = ∑ Z_i`. -/
theorem IsTree.lintegral_pairWeight (hG : G.IsTree) (hψ : ∀ i, Measurable (ψ i))
    (hΨm : ∀ i j, Measurable (uncurry (Ψ i j)))
    (hm : ∀ i j, m i j = bpProduct ψ Ψ μ m i ((G.neighborFinset i).erase j)) (i : V) :
    ∫⁻ x, G.pairWeight ψ Ψ hΨ univ x ∂Measure.pi μ =
      ∫⁻ s, bpProduct ψ Ψ μ m i (G.neighborFinset i) s ∂μ i := by
  simpa using hG.lintegral_mul_pairWeight (hΨ := hΨ) hψ hΨm hm i (g := fun _ => 1)
    measurable_const

/-- **The vertex marginal** of a tree model has density `bpProduct m i (N i)`. -/
theorem IsTree.map_eval_withDensity_pairWeight (hG : G.IsTree) (hψ : ∀ i, Measurable (ψ i))
    (hΨm : ∀ i j, Measurable (uncurry (Ψ i j)))
    (hm : ∀ i j, m i j = bpProduct ψ Ψ μ m i ((G.neighborFinset i).erase j)) (i : V) :
    ((Measure.pi μ).withDensity (G.pairWeight ψ Ψ hΨ univ)).map (fun x => x i) =
      (μ i).withDensity (bpProduct ψ Ψ μ m i (G.neighborFinset i)) := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have hW := measurable_pairWeight (G := G) (hΨ := hΨ) hψ hΨm univ
  have hmm := hG.isAcyclic.measurable_message hψ hΨm hm
  have hb := measurable_bpProduct (μ := μ) hψ hΨm hmm i (G.neighborFinset i)
  rw [lintegral_map hg (measurable_pi_apply i),
    lintegral_withDensity_eq_lintegral_mul _ hW (g := fun x => g (x i))
      (hg.comp (measurable_pi_apply i)),
    lintegral_withDensity_eq_lintegral_mul _ hb hg]
  simp only [Pi.mul_apply, mul_comm (G.pairWeight ψ Ψ hΨ univ _),
    mul_comm (bpProduct ψ Ψ μ m i (G.neighborFinset i) _)]
  exact hG.lintegral_mul_pairWeight hψ hΨm hm i hg

omit [∀ i, MeasurableSpace (X i)] [∀ i, SigmaFinite (μ i)] [∀ i, Nonempty (X i)] in
/-- Cutting an edge of a tree: the weight is the product of the weights of the two branches and
of the factor of the edge. -/
theorem IsTree.pairWeight_univ_eq_mul (hG : G.IsTree) {i j : V} (h : G.Adj i j)
    (x : ∀ i, X i) :
    G.pairWeight ψ Ψ hΨ univ x =
      G.pairWeight ψ Ψ hΨ (G.branch i j) x * Ψ i j (x i) (x j) *
        G.pairWeight ψ Ψ hΨ (G.branch j i) x := by
  have hj : j ∈ G.neighborFinset i := (mem_neighborFinset ..).2 h
  have huniv := hG.isAcyclic.pairWeight_insert_biUnion_branch (ψ := ψ) (Ψ := Ψ) (hΨ := hΨ)
    (i := i) (T := G.neighborFinset i) (fun k hk => (mem_neighborFinset ..).1 hk) x
  have hbranch := hG.isAcyclic.pairWeight_insert_biUnion_branch (ψ := ψ) (Ψ := Ψ) (hΨ := hΨ)
    (i := i) (T := (G.neighborFinset i).erase j)
    (fun k hk => (mem_neighborFinset ..).1 (mem_of_mem_erase hk)) x
  rw [hG.insert_biUnion_branch i, ← mul_prod_erase _ _ hj] at huniv
  rw [hG.isAcyclic.insert_biUnion_branch i j] at hbranch
  rw [huniv, hbranch]
  ring

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- The two branches of an edge of a forest are disjoint. -/
theorem IsAcyclic.disjoint_branch (hG : G.IsAcyclic) {i j : V} (h : G.Adj i j) :
    Disjoint (G.branch i j) (G.branch j i) := by
  classical
  rw [← hG.insert_biUnion_branch i j, disjoint_insert_left, disjoint_biUnion_left]
  refine ⟨hG.notMem_branch h.symm, fun k hk => ?_⟩
  have hk' := mem_erase.1 hk
  exact hG.pairwiseDisjoint_branch (i := i) (T := G.neighborFinset i)
    (fun k hk => (mem_neighborFinset ..).1 hk) hk'.2 ((mem_neighborFinset ..).2 h) hk'.1

omit [DecidableRel G.Adj] in
/-- The two branches of an edge of a tree cover the tree. -/
theorem IsTree.branch_union_branch (hG : G.IsTree) {i j : V} (h : G.Adj i j) :
    G.branch i j ∪ G.branch j i = univ := by
  classical
  have hN : (G.neighborFinset i).biUnion (fun k => G.branch k i) = G.branch j i ∪
      ((G.neighborFinset i).erase j).biUnion fun k => G.branch k i := by
    conv_lhs => rw [← insert_erase ((mem_neighborFinset ..).2 h : j ∈ G.neighborFinset i),
      biUnion_insert]
  rw [← hG.isAcyclic.insert_biUnion_branch i j, insert_union, union_comm, ← hN]
  exact hG.insert_biUnion_branch i

omit [∀ i, Nonempty (X i)] in
/-- Marginalizing all vertices but the two ends of an edge. -/
theorem IsTree.lmarginal_pairWeight_adj (hG : G.IsTree) (hψ : ∀ i, Measurable (ψ i))
    (hΨm : ∀ i j, Measurable (uncurry (Ψ i j)))
    (hm : ∀ i j, m i j = bpProduct ψ Ψ μ m i ((G.neighborFinset i).erase j)) {i j : V}
    (h : G.Adj i j) (x : ∀ i, X i) :
    (∫⋯∫⁻_(univ.erase i).erase j, G.pairWeight ψ Ψ hΨ univ ∂μ) x =
      m i j (x i) * Ψ i j (x i) (x j) * m j i (x j) := by
  have hac := hG.isAcyclic
  have hjij : j ∉ G.branch i j := hac.notMem_branch h
  have hiji : i ∉ G.branch j i := hac.notMem_branch h.symm
  have hunion := hG.branch_union_branch h
  have hdisj := hac.disjoint_branch h
  set A := (G.branch i j).erase i with hA
  set B := (G.branch j i).erase j with hB
  have hAB : Disjoint A B := hdisj.mono (erase_subset _ _) (erase_subset _ _)
  have hsplit : (univ.erase i).erase j = A ∪ B := by
    ext v
    have hv : v ∈ G.branch i j ∨ v ∈ G.branch j i := mem_union.1 (hunion ▸ mem_univ v)
    simp only [hA, hB, mem_erase, mem_univ, and_true, mem_union]
    constructor
    · rintro ⟨hvj, hvi⟩
      exact hv.imp (fun h => ⟨hvi, h⟩) fun h => ⟨hvj, h⟩
    · rintro (⟨hvi, hv⟩ | ⟨hvj, hv⟩)
      · exact ⟨fun e => hjij (e ▸ hv), hvi⟩
      · exact ⟨hvj, fun e => hiji (e ▸ hv)⟩
  set f := G.pairWeight ψ Ψ hΨ (G.branch i j) with hf
  set g := G.pairWeight ψ Ψ hΨ (G.branch j i) with hg
  have hfm : Measurable f := measurable_pairWeight hψ hΨm _
  have hgm : Measurable g := measurable_pairWeight hψ hΨm _
  have hW : G.pairWeight ψ Ψ hΨ univ = fun x => (f x * Ψ i j (x i) (x j)) * g x :=
    funext fun x => hG.pairWeight_univ_eq_mul h x
  have h1 : DependsOn (fun x => f x * Ψ i j (x i) (x j)) (↑B)ᶜ := fun a b hab => by
    have hi : i ∉ B := fun h => hiji (mem_of_mem_erase h)
    have hj : j ∉ B := notMem_erase _ _
    exact congrArg₂ _ (dependsOn_pairWeight (G.branch i j) fun v hv => hab v fun hvB =>
      Finset.disjoint_left.1 hdisj hv (mem_of_mem_erase hvB))
      (congrArg₂ (Ψ i j) (hab i hi) (hab j hj))
  have h2 : DependsOn (fun x : ∀ i, X i => Ψ i j (x i) (x j) * m j i (x j)) (↑A)ᶜ :=
    fun a b hab => by
      have hi : i ∉ A := notMem_erase _ _
      have hj : j ∉ A := fun h => hjij (mem_of_mem_erase h)
      exact congrArg₂ (fun s t => Ψ i j s t * m j i t) (hab i hi) (hab j hj)
  have hB' : (∫⋯∫⁻_B, G.pairWeight ψ Ψ hΨ univ ∂μ) =
      fun x => (Ψ i j (x i) (x j) * m j i (x j)) * f x := by
    rw [hW, lmarginal_mul_of_dependsOn hgm h1]
    funext x
    rw [hg, hB, hac.lmarginal_pairWeight_eq_message hψ hΨm hm j i x]
    ring
  rw [hsplit, lmarginal_union μ _ (measurable_pairWeight hψ hΨm _) hAB, hB',
    lmarginal_mul_of_dependsOn hfm h2]
  simp only
  rw [hf, hA, hac.lmarginal_pairWeight_eq_message hψ hΨm hm i j x]
  ring

/-- **Expectation of a function of the two ends of an edge.** -/
theorem IsTree.lintegral_mul_pairWeight_adj (hG : G.IsTree) (hψ : ∀ i, Measurable (ψ i))
    (hΨm : ∀ i j, Measurable (uncurry (Ψ i j)))
    (hm : ∀ i j, m i j = bpProduct ψ Ψ μ m i ((G.neighborFinset i).erase j)) {i j : V}
    (h : G.Adj i j) {g : X i → X j → ℝ≥0∞} (hg : Measurable (uncurry g)) :
    ∫⁻ x, g (x i) (x j) * G.pairWeight ψ Ψ hΨ univ x ∂Measure.pi μ =
      ∫⁻ s, ∫⁻ t, g s t * (m i j s * Ψ i j s t * m j i t) ∂μ j ∂μ i := by
  have x : ∀ i, X i := Classical.arbitrary _
  have hij : i ≠ j := h.ne
  set R := (univ.erase i).erase j with hR
  have hiR : i ∉ insert j R := by
    rw [mem_insert, not_or]
    exact ⟨hij, fun h => notMem_erase i univ (mem_of_mem_erase h)⟩
  have hjR : j ∉ R := notMem_erase _ _
  have huniv : insert i (insert j R) = univ := by
    rw [hR, insert_erase (mem_erase.2 ⟨hij.symm, mem_univ j⟩), insert_erase (mem_univ i)]
  have hW := measurable_pairWeight (G := G) (hΨ := hΨ) hψ hΨm univ
  have hgx : Measurable fun x : ∀ i, X i => g (x i) (x j) :=
    hg.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  have hF : Measurable fun x : ∀ i, X i => g (x i) (x j) * G.pairWeight ψ Ψ hΨ univ x :=
    hgx.mul hW
  have h1 := lmarginal_insert (μ := μ) _ hF hiR x
  rw [huniv] at h1
  rw [lintegral_eq_lmarginal_univ x, h1]
  refine lintegral_congr fun s => ?_
  rw [lmarginal_insert _ hF hjR]
  refine lintegral_congr fun t => ?_
  have hgd : DependsOn (fun x : ∀ i, X i => g (x i) (x j)) (↑R)ᶜ := fun a b hab => by
    have hi : i ∉ R := fun h => notMem_erase i univ (mem_of_mem_erase h)
    exact congrArg₂ g (hab i hi) (hab j hjR)
  rw [lmarginal_mul_of_dependsOn hW hgd]
  simp only
  rw [hR, hG.lmarginal_pairWeight_adj hψ hΨm hm h]
  simp only [update_self, update_of_ne hij]

/-- **The marginal of an edge** of a tree model has density `m i j s * Ψ i j s t * m j i t`. -/
theorem IsTree.map_prod_withDensity_pairWeight (hG : G.IsTree) (hψ : ∀ i, Measurable (ψ i))
    (hΨm : ∀ i j, Measurable (uncurry (Ψ i j)))
    (hm : ∀ i j, m i j = bpProduct ψ Ψ μ m i ((G.neighborFinset i).erase j)) {i j : V}
    (h : G.Adj i j) :
    ((Measure.pi μ).withDensity (G.pairWeight ψ Ψ hΨ univ)).map (fun x => (x i, x j)) =
      ((μ i).prod (μ j)).withDensity fun p => m i j p.1 * Ψ i j p.1 p.2 * m j i p.2 := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have hW := measurable_pairWeight (G := G) (hΨ := hΨ) hψ hΨm univ
  have hmm := hG.isAcyclic.measurable_message hψ hΨm hm
  have hd : Measurable fun p : X i × X j => m i j p.1 * Ψ i j p.1 p.2 * m j i p.2 :=
    (((hmm i j).comp measurable_fst).mul (hΨm i j)).mul ((hmm j i).comp measurable_snd)
  have hp : Measurable fun x : ∀ i, X i => (x i, x j) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  rw [lintegral_map hg hp, lintegral_withDensity_eq_lintegral_mul _ hW
      (g := fun x => g (x i, x j)) (hg.comp hp),
    lintegral_withDensity_eq_lintegral_mul _ hd hg,
    lintegral_prod (fun p => _) (hd.mul hg).aemeasurable]
  simp only [Pi.mul_apply, mul_comm (G.pairWeight ψ Ψ hΨ univ _)]
  rw [hG.lintegral_mul_pairWeight_adj hψ hΨm hm h (g := fun s t => g (s, t)) hg]
  simp_rw [mul_comm (g _)]

end Tree

section Bethe

/-! ### The Bethe free energy on a tree

`m` solves the belief propagation equations (4.4) with messages of positive finite mass, and
`η i j = m i j / ∫ m i j` are the normalized messages of (4.6). The normalization constants are
`z i = ∫ bpProduct η i (N i)` for a site and `z ij = ∫∫ η i j * Ψ i j * η j i` for an edge. -/

variable [∀ i, SigmaFinite (μ i)] [∀ i, Nonempty (X i)] {m : ∀ i _ : V, X i → ℝ≥0∞}

/-- `z i = Z / ∏ k ∈ N i, ∫ m k i`. -/
theorem IsTree.lintegral_bpProduct_normalized (hG : G.IsTree) (hψ : ∀ i, Measurable (ψ i))
    (hΨm : ∀ i j, Measurable (uncurry (Ψ i j))) (hΨs : ∀ i j s t, Ψ i j s t = Ψ j i t s)
    (hm : ∀ i j, m i j = bpProduct ψ Ψ μ m i ((G.neighborFinset i).erase j))
    (h0 : ∀ i j, G.Adj i j → ∫⁻ s, m i j s ∂μ i ≠ 0) (i : V) :
    ∫⁻ s, bpProduct ψ Ψ μ (fun i j s => m i j s * (∫⁻ t, m i j t ∂μ i)⁻¹) i
        (G.neighborFinset i) s ∂μ i =
      (∫⁻ x, G.pairWeight ψ Ψ hΨs univ x ∂Measure.pi μ) *
        ∏ k ∈ G.neighborFinset i, (∫⁻ t, m k i t ∂μ k)⁻¹ := by
  have hc : ∀ k ∈ G.neighborFinset i, (∫⁻ t, m k i t ∂μ k)⁻¹ ≠ ∞ := fun k hk =>
    ENNReal.inv_ne_top.2 (h0 k i ((mem_neighborFinset ..).1 hk).symm)
  simp only [bpProduct_mul_const m (c := fun i j => (∫⁻ t, m i j t ∂μ i)⁻¹) hc]
  rw [lintegral_mul_const' _ _ (ENNReal.prod_ne_top hc),
    ← hG.lintegral_pairWeight (hΨ := hΨs) hψ hΨm hm i]

/-- `z ij = Z / (∫ m i j * ∫ m j i)`. -/
theorem IsTree.lintegral_edge_normalized (hG : G.IsTree) (hψ : ∀ i, Measurable (ψ i))
    (hΨm : ∀ i j, Measurable (uncurry (Ψ i j))) (hΨs : ∀ i j s t, Ψ i j s t = Ψ j i t s)
    (hm : ∀ i j, m i j = bpProduct ψ Ψ μ m i ((G.neighborFinset i).erase j))
    (h0 : ∀ i j, G.Adj i j → ∫⁻ s, m i j s ∂μ i ≠ 0) {i j : V}
    (h : G.Adj i j) :
    ∫⁻ s, ∫⁻ t, (m i j s * (∫⁻ s, m i j s ∂μ i)⁻¹) * Ψ i j s t *
        (m j i t * (∫⁻ t, m j i t ∂μ j)⁻¹) ∂μ j ∂μ i =
      (∫⁻ x, G.pairWeight ψ Ψ hΨs univ x ∂Measure.pi μ) *
        ((∫⁻ s, m i j s ∂μ i)⁻¹ * (∫⁻ t, m j i t ∂μ j)⁻¹) := by
  have hZ := hG.lintegral_mul_pairWeight_adj (hΨ := hΨs) hψ hΨm hm h
    (g := fun _ _ => 1) measurable_const
  simp only [one_mul] at hZ
  set a := (∫⁻ s, m i j s ∂μ i)⁻¹ with ha
  set b := (∫⁻ t, m j i t ∂μ j)⁻¹ with hb
  have hab : a * b ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (h0 i j h))
      (ENNReal.inv_ne_top.2 (h0 j i h.symm))
  have e : ∀ s t, m i j s * a * Ψ i j s t * (m j i t * b)
      = m i j s * Ψ i j s t * m j i t * (a * b) := fun s t => by ring
  simp only [e, lintegral_mul_const' _ _ hab]
  rw [hZ]

/-- `z ij * z (i → j) = z i`. -/
theorem IsTree.edge_mul_bpProduct_normalized (hG : G.IsTree) (hψ : ∀ i, Measurable (ψ i))
    (hΨm : ∀ i j, Measurable (uncurry (Ψ i j))) (hΨs : ∀ i j s t, Ψ i j s t = Ψ j i t s)
    (hm : ∀ i j, m i j = bpProduct ψ Ψ μ m i ((G.neighborFinset i).erase j))
    (h0 : ∀ i j, G.Adj i j → ∫⁻ s, m i j s ∂μ i ≠ 0)
    (htop : ∀ i j, G.Adj i j → ∫⁻ s, m i j s ∂μ i ≠ ∞) {i j : V} (h : G.Adj i j) :
    (∫⁻ s, ∫⁻ t, (m i j s * (∫⁻ s, m i j s ∂μ i)⁻¹) * Ψ i j s t *
        (m j i t * (∫⁻ t, m j i t ∂μ j)⁻¹) ∂μ j ∂μ i) *
      ∫⁻ s, bpProduct ψ Ψ μ (fun i j s => m i j s * (∫⁻ t, m i j t ∂μ i)⁻¹) i
        ((G.neighborFinset i).erase j) s ∂μ i =
    ∫⁻ s, bpProduct ψ Ψ μ (fun i j s => m i j s * (∫⁻ t, m i j t ∂μ i)⁻¹) i
      (G.neighborFinset i) s ∂μ i := by
  have hstep : ∫⁻ s, bpProduct ψ Ψ μ (fun i j s => m i j s * (∫⁻ t, m i j t ∂μ i)⁻¹) i
      ((G.neighborFinset i).erase j) s ∂μ i = (∫⁻ s, m i j s ∂μ i) *
        ∏ k ∈ (G.neighborFinset i).erase j, (∫⁻ t, m k i t ∂μ k)⁻¹ := by
    have hc : ∀ k ∈ (G.neighborFinset i).erase j, (∫⁻ t, m k i t ∂μ k)⁻¹ ≠ ∞ := fun k hk =>
      ENNReal.inv_ne_top.2 (h0 k i ((mem_neighborFinset ..).1 (mem_of_mem_erase hk)).symm)
    simp only [bpProduct_mul_const m (c := fun i j => (∫⁻ t, m i j t ∂μ i)⁻¹) hc]
    rw [lintegral_mul_const' _ _ (ENNReal.prod_ne_top hc)]
    congr 1
    exact lintegral_congr fun s => (congrFun (hm i j) s).symm
  rw [hG.lintegral_edge_normalized hψ hΨm hΨs hm h0 h, hstep,
    hG.lintegral_bpProduct_normalized hψ hΨm hΨs hm h0 i,
    ← mul_prod_erase (G.neighborFinset i) _ ((mem_neighborFinset ..).2 h)]
  have hc := ENNReal.inv_mul_cancel (h0 i j h) (htop i j h)
  calc _ = (∫⁻ x, G.pairWeight ψ Ψ hΨs univ x ∂Measure.pi μ) *
        ((∫⁻ t, m j i t ∂μ j)⁻¹ *
          ∏ k ∈ (G.neighborFinset i).erase j, (∫⁻ t, m k i t ∂μ k)⁻¹) *
        ((∫⁻ s, m i j s ∂μ i)⁻¹ * ∫⁻ s, m i j s ∂μ i) := by ring
    _ = _ := by rw [hc, mul_one]

/-- **The Bethe free energy on a tree**: `Z * ∏ ij, z ij = ∏ i, z i`, where the `z` are the
normalization constants of the normalized belief propagation messages. -/
theorem IsTree.mul_prod_bpEdge_eq_prod_bpVertex (hG : G.IsTree) (hψ : ∀ i, Measurable (ψ i))
    (hΨm : ∀ i j, Measurable (uncurry (Ψ i j))) (hΨs : ∀ i j s t, Ψ i j s t = Ψ j i t s)
    (hm : ∀ i j, m i j = bpProduct ψ Ψ μ m i ((G.neighborFinset i).erase j))
    (h0 : ∀ i j, G.Adj i j → ∫⁻ s, m i j s ∂μ i ≠ 0)
    {z : Sym2 V → ℝ≥0∞}
    (hz : ∀ i j, G.Adj i j → z s(i, j) =
      ∫⁻ s, ∫⁻ t, (m i j s * (∫⁻ s, m i j s ∂μ i)⁻¹) * Ψ i j s t *
        (m j i t * (∫⁻ t, m j i t ∂μ j)⁻¹) ∂μ j ∂μ i) :
    (∫⁻ x, G.pairWeight ψ Ψ hΨs univ x ∂Measure.pi μ) * ∏ e ∈ G.edgeFinset, z e =
      ∏ i, ∫⁻ s, bpProduct ψ Ψ μ (fun i j s => m i j s * (∫⁻ t, m i j t ∂μ i)⁻¹) i
        (G.neighborFinset i) s ∂μ i := by
  set Z := ∫⁻ x, G.pairWeight ψ Ψ hΨs univ x ∂Measure.pi μ with hZ
  set f : V → V → ℝ≥0∞ := fun i k => (∫⁻ t, m k i t ∂μ k)⁻¹ with hf
  have hedge : ∀ e ∈ G.edgeFinset,
      z e = Z * Sym2.lift ⟨fun i k => f i k * f k i, fun _ _ => mul_comm _ _⟩ e := by
    intro e he
    induction e with
    | _ i j =>
      have h : G.Adj i j := G.mem_edgeSet.1 (mem_edgeFinset.1 he)
      rw [hz i j h, hG.lintegral_edge_normalized hψ hΨm hΨs hm h0 h, Sym2.lift_mk,
        mul_comm ((∫⁻ s, m i j s ∂μ i)⁻¹)]
  simp only [hG.lintegral_bpProduct_normalized hψ hΨm hΨs hm h0, ← hZ]
  have hprod : ∏ e ∈ G.edgeFinset, z e =
      Z ^ #G.edgeFinset * ∏ i, ∏ k ∈ G.neighborFinset i, f i k := by
    rw [prod_congr rfl hedge, prod_mul_distrib, prod_const,
      G.prod_prod_neighborFinset_eq_prod_edgeFinset f]
  simp only [hprod, prod_mul_distrib, prod_const, card_univ, ← hG.card_edgeFinset]
  ring

end Bethe

end SimpleGraph
