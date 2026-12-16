/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.Branch
public import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.ProdEdges
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MarginalProd
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Belief propagation on trees for pairwise models

A pairwise model on a finite graph `G` has a state `x i : X i` at each vertex and the weight
`∏ i, ψ i (x i) * ∏ ij ∈ E, Ψ i j (x i) (x j)` with respect to a product `∏ i, μ i` of σ-finite
measures (Krzakala–Zdeborová, Section 4.2.1; counting measures give the sums of the notes).

The **message** `i → j` is a function on `X i`, and the belief propagation update is
`bpStep`: `m i j s = ψ i s * ∏ k ∈ N i \ {j}, ∫ Ψ i k s t * m k i t ∂μ k t`.

## Main results

On a forest (`G.IsAcyclic`):

* `SimpleGraph.IsAcyclic.lmarginal_pairWeight_branch`: after enough parallel sweeps, from any
  initialization, the message `i → j` is the partial partition function of the branch at `i`
  seen from `j`;
* `SimpleGraph.IsAcyclic.lmarginal_pairWeight_eq_of_isFixedPt`: the same for a fixed point,
  which is equation (4.4);
* `SimpleGraph.IsAcyclic.existsUnique_isFixedPt_bpNormStep`: normalized belief propagation
  (4.6), (4.8) has one fixed point and reaches it after finitely many sweeps.

On a tree (`G.IsTree`):

* `SimpleGraph.IsTree.map_eval_withDensity_pairWeight`: the vertex marginal has density
  `bpProduct m i (N i)`, equation (4.5);
* `SimpleGraph.IsTree.map_prod_withDensity_pairWeight`: the marginal of an edge has density
  `m i j s * Ψ i j s t * m j i t`;
* `SimpleGraph.IsTree.mul_prod_bpEdge_eq_prod_bpVertex`: `Z * ∏ ij, z ij = ∏ i, z i`, the
  Bethe free energy on a tree.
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

/-- The belief propagation product at `i` over the neighbours `T`, from the messages `m`. -/
noncomputable def bpProduct (m : ∀ i _ : V, X i → ℝ≥0∞) (i : V) (T : Finset V) (s : X i) : ℝ≥0∞ :=
  ψ i s * ∏ k ∈ T, ∫⁻ t, Ψ i k s t * m k i t ∂μ k

/-- One parallel sweep of belief propagation. -/
noncomputable def bpStep (m : ∀ i _ : V, X i → ℝ≥0∞) (i j : V) (s : X i) : ℝ≥0∞ :=
  bpProduct ψ Ψ μ m i ((G.neighborFinset i).erase j) s

variable {G ψ Ψ hΨ μ}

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
  unfold pairWeight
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

/-- The update `i → j` only uses the messages `k → i` from the neighbours `k ≠ j`. -/
theorem bpStep_congr {m m' : ∀ i _ : V, X i → ℝ≥0∞} {i j : V}
    (h : ∀ k ∈ (G.neighborFinset i).erase j, m k i = m' k i) :
    G.bpStep ψ Ψ μ m i j = G.bpStep ψ Ψ μ m' i j := by
  funext s
  unfold bpStep bpProduct
  rw [prod_congr rfl fun k hk => by rw [h k hk]]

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
  unfold pairWeight
  rw [prod_insert hi, prod_biUnion hdisj, hG.filter_edgeFinset_insert_biUnion_branch hT,
    prod_union hsep, prod_biUnion hE,
    prod_image fun a _ b _ h => Sym2.congr_right.1 h]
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
  unfold bpProduct
  refine congrArg (ψ i (x i) * ·) (prod_congr rfl fun k hk => ?_)
  -- marginalize the root of the branch last
  have hins : insert k ((G.branch k i).erase k) = G.branch k i := insert_erase self_mem_branch
  have hik : i ≠ k := (hT k hk).ne
  conv_lhs => rw [← hins]
  rw [lmarginal_insert _ (hfm k) (notMem_erase _ _)]
  refine lintegral_congr fun t => ?_
  have hΨd : DependsOn (fun x : ∀ i, X i => Ψ i k (x i) (x k))
      (↑((G.branch k i).erase k))ᶜ := fun a b h => by
    have h1 : i ∉ (G.branch k i).erase k := fun h => hi k hk (mem_of_mem_erase h)
    change Ψ i k (a i) (a k) = Ψ i k (b i) (b k)
    rw [h i h1, h k (notMem_erase _ _)]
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
      (G.bpStep ψ Ψ μ)^[n] m i j (x i) := by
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
theorem IsAcyclic.lmarginal_pairWeight_eq_of_isFixedPt [∀ i, SigmaFinite (μ i)]
    (hG : G.IsAcyclic) (hψ : ∀ i, Measurable (ψ i))
    (hΨm : ∀ i j, Measurable (uncurry (Ψ i j))) {m : ∀ i _ : V, X i → ℝ≥0∞}
    (hm : IsFixedPt (G.bpStep ψ Ψ μ) m) (i j : V) (x : ∀ i, X i) :
    (∫⋯∫⁻_(G.branch i j).erase i, G.pairWeight ψ Ψ hΨ (G.branch i j) ∂μ) x = m i j (x i) := by
  rw [hG.lmarginal_pairWeight_branch hψ hΨm m le_rfl x, (hm.iterate _).eq]

/-- The solution of the belief propagation equations is measurable. -/
theorem IsAcyclic.measurable_of_isFixedPt_bpStep [∀ i, SigmaFinite (μ i)] (hG : G.IsAcyclic)
    (hψ : ∀ i, Measurable (ψ i)) (hΨm : ∀ i j, Measurable (uncurry (Ψ i j)))
    {m : ∀ i _ : V, X i → ℝ≥0∞} (hm : IsFixedPt (G.bpStep ψ Ψ μ) m) (i j : V) :
    Measurable (m i j) := by
  have h : ∀ (n : ℕ) i j, Measurable ((G.bpStep ψ Ψ μ)^[n] (fun _ _ _ => 1) i j) := by
    intro n
    induction n with
    | zero => exact fun _ _ => measurable_const
    | succ n ih =>
      intro i j
      rw [iterate_succ_apply']
      exact measurable_bpProduct hψ hΨm ih _ _
  rw [← hG.iterate_messagePassing_eq_of_isFixedPt (F := G.bpStep ψ Ψ μ)
    (fun _ _ _ _ => bpStep_congr) hm (le_refl (G.branch i j).card) fun _ _ _ => 1]
  exact h _ _ _

section Tree

variable [∀ i, SigmaFinite (μ i)] [∀ i, Nonempty (X i)] {m : ∀ i _ : V, X i → ℝ≥0∞}

omit [∀ i, Nonempty (X i)] in
/-- **Equation (4.5):** on a tree, marginalizing all vertices but `i` gives the belief
propagation product over all neighbours of `i`. -/
theorem IsTree.lmarginal_pairWeight_univ (hG : G.IsTree) (hψ : ∀ i, Measurable (ψ i))
    (hΨm : ∀ i j, Measurable (uncurry (Ψ i j))) (hm : IsFixedPt (G.bpStep ψ Ψ μ) m) (i : V)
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
    (fun k _ y => hG.isAcyclic.lmarginal_pairWeight_eq_of_isFixedPt hψ hΨm hm k i y) x

/-- **Expectation of a function of one vertex**: it only sees the belief propagation product at
that vertex. -/
theorem IsTree.lintegral_mul_pairWeight (hG : G.IsTree) (hψ : ∀ i, Measurable (ψ i))
    (hΨm : ∀ i j, Measurable (uncurry (Ψ i j))) (hm : IsFixedPt (G.bpStep ψ Ψ μ) m) (i : V)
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
    (hΨm : ∀ i j, Measurable (uncurry (Ψ i j))) (hm : IsFixedPt (G.bpStep ψ Ψ μ) m) (i : V) :
    ∫⁻ x, G.pairWeight ψ Ψ hΨ univ x ∂Measure.pi μ =
      ∫⁻ s, bpProduct ψ Ψ μ m i (G.neighborFinset i) s ∂μ i := by
  simpa using hG.lintegral_mul_pairWeight (hΨ := hΨ) hψ hΨm hm i (g := fun _ => 1)
    measurable_const

/-- **The vertex marginal** of a tree model has density `bpProduct m i (N i)`. -/
theorem IsTree.map_eval_withDensity_pairWeight (hG : G.IsTree) (hψ : ∀ i, Measurable (ψ i))
    (hΨm : ∀ i j, Measurable (uncurry (Ψ i j))) (hm : IsFixedPt (G.bpStep ψ Ψ μ) m) (i : V) :
    ((Measure.pi μ).withDensity (G.pairWeight ψ Ψ hΨ univ)).map (fun x => x i) =
      (μ i).withDensity (bpProduct ψ Ψ μ m i (G.neighborFinset i)) := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have hW := measurable_pairWeight (G := G) (hΨ := hΨ) hψ hΨm univ
  have hmm := hG.isAcyclic.measurable_of_isFixedPt_bpStep hψ hΨm hm
  have hb := measurable_bpProduct (μ := μ) hψ hΨm hmm i (G.neighborFinset i)
  rw [lintegral_map hg (measurable_pi_apply i),
    lintegral_withDensity_eq_lintegral_mul _ hW
      (hg.comp (measurable_pi_apply i) : Measurable fun x : ∀ i, X i => g (x i)),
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
  rw [← hG.insert_biUnion_branch i, ← hG.isAcyclic.insert_biUnion_branch i j,
    hG.isAcyclic.pairWeight_insert_biUnion_branch
      (fun k hk => (mem_neighborFinset ..).1 hk),
    hG.isAcyclic.pairWeight_insert_biUnion_branch
      (fun k hk => (mem_neighborFinset ..).1 (mem_of_mem_erase hk)),
    ← mul_prod_erase _ _ hj]
  ring

omit [∀ i, Nonempty (X i)] in
/-- Marginalizing all vertices but the two ends of an edge. -/
theorem IsTree.lmarginal_pairWeight_adj (hG : G.IsTree) (hψ : ∀ i, Measurable (ψ i))
    (hΨm : ∀ i j, Measurable (uncurry (Ψ i j))) (hm : IsFixedPt (G.bpStep ψ Ψ μ) m) {i j : V}
    (h : G.Adj i j) (x : ∀ i, X i) :
    (∫⋯∫⁻_(univ.erase i).erase j, G.pairWeight ψ Ψ hΨ univ ∂μ) x =
      m i j (x i) * Ψ i j (x i) (x j) * m j i (x j) := by
  have hac := hG.isAcyclic
  have hjij : j ∉ G.branch i j := hac.notMem_branch h
  have hiji : i ∉ G.branch j i := hac.notMem_branch h.symm
  have hunion : G.branch i j ∪ G.branch j i = univ := by
    rw [← hG.insert_biUnion_branch i, ← hac.insert_biUnion_branch i j,
      ← insert_erase ((mem_neighborFinset ..).2 h : j ∈ G.neighborFinset i), biUnion_insert,
      erase_insert (notMem_erase _ _), insert_union, union_comm, ← insert_union]
  have hdisj : Disjoint (G.branch i j) (G.branch j i) := by
    rw [← hac.insert_biUnion_branch i j, disjoint_insert_left, disjoint_biUnion_left]
    refine ⟨hiji, fun k hk => ?_⟩
    have hk' := mem_erase.1 hk
    exact hac.pairwiseDisjoint_branch (i := i) (T := G.neighborFinset i)
      (fun k hk => (mem_neighborFinset ..).1 hk) hk'.2
      ((mem_neighborFinset ..).2 h) hk'.1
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
  have hΨx : Measurable fun x : ∀ i, X i => Ψ i j (x i) (x j) :=
    (hΨm i j).comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  have hW : G.pairWeight ψ Ψ hΨ univ = fun x => (f x * Ψ i j (x i) (x j)) * g x :=
    funext fun x => hG.pairWeight_univ_eq_mul h x
  have h1 : DependsOn (fun x => f x * Ψ i j (x i) (x j)) (↑B)ᶜ := fun a b hab => by
    have hi : i ∉ B := fun h => hiji (mem_of_mem_erase h)
    have hj : j ∉ B := notMem_erase _ _
    change f a * Ψ i j (a i) (a j) = f b * Ψ i j (b i) (b j)
    rw [hf, dependsOn_pairWeight (G.branch i j) fun v hv => hab v fun hvB =>
      Finset.disjoint_left.1 hdisj hv (mem_of_mem_erase hvB), hab i hi, hab j hj]
  have h2 : DependsOn (fun x : ∀ i, X i => Ψ i j (x i) (x j) * m j i (x j)) (↑A)ᶜ :=
    fun a b hab => by
      have hi : i ∉ A := notMem_erase _ _
      have hj : j ∉ A := fun h => hjij (mem_of_mem_erase h)
      change Ψ i j (a i) (a j) * m j i (a j) = Ψ i j (b i) (b j) * m j i (b j)
      rw [hab i hi, hab j hj]
  have hB' : (∫⋯∫⁻_B, G.pairWeight ψ Ψ hΨ univ ∂μ) =
      fun x => (Ψ i j (x i) (x j) * m j i (x j)) * f x := by
    rw [hW, lmarginal_mul_of_dependsOn hgm h1]
    funext x
    rw [hg, hB, hac.lmarginal_pairWeight_eq_of_isFixedPt hψ hΨm hm j i x]
    ring
  rw [hsplit, lmarginal_union μ _ (measurable_pairWeight hψ hΨm _) hAB, hB',
    lmarginal_mul_of_dependsOn hfm h2]
  simp only
  rw [hf, hA, hac.lmarginal_pairWeight_eq_of_isFixedPt hψ hΨm hm i j x]
  ring

/-- **Expectation of a function of the two ends of an edge.** -/
theorem IsTree.lintegral_mul_pairWeight_adj (hG : G.IsTree) (hψ : ∀ i, Measurable (ψ i))
    (hΨm : ∀ i j, Measurable (uncurry (Ψ i j))) (hm : IsFixedPt (G.bpStep ψ Ψ μ) m) {i j : V}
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
    change g (a i) (a j) = g (b i) (b j)
    rw [hab i hi, hab j hjR]
  rw [lmarginal_mul_of_dependsOn hW hgd]
  simp only
  rw [hR, hG.lmarginal_pairWeight_adj hψ hΨm hm h]
  simp only [update_self, update_of_ne hij]

/-- **The marginal of an edge** of a tree model has density `m i j s * Ψ i j s t * m j i t`. -/
theorem IsTree.map_prod_withDensity_pairWeight (hG : G.IsTree) (hψ : ∀ i, Measurable (ψ i))
    (hΨm : ∀ i j, Measurable (uncurry (Ψ i j))) (hm : IsFixedPt (G.bpStep ψ Ψ μ) m) {i j : V}
    (h : G.Adj i j) :
    ((Measure.pi μ).withDensity (G.pairWeight ψ Ψ hΨ univ)).map (fun x => (x i, x j)) =
      ((μ i).prod (μ j)).withDensity fun p => m i j p.1 * Ψ i j p.1 p.2 * m j i p.2 := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have hW := measurable_pairWeight (G := G) (hΨ := hΨ) hψ hΨm univ
  have hmm := hG.isAcyclic.measurable_of_isFixedPt_bpStep hψ hΨm hm
  have hd : Measurable fun p : X i × X j => m i j p.1 * Ψ i j p.1 p.2 * m j i p.2 :=
    (((hmm i j).comp measurable_fst).mul (hΨm i j)).mul ((hmm j i).comp measurable_snd)
  have hp : Measurable fun x : ∀ i, X i => (x i, x j) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  rw [lintegral_map hg hp, lintegral_withDensity_eq_lintegral_mul _ hW
      (hg.comp hp : Measurable fun x : ∀ i, X i => g (x i, x j)),
    lintegral_withDensity_eq_lintegral_mul _ hd hg,
    lintegral_prod (fun p => _) (hd.mul hg).aemeasurable]
  simp only [Pi.mul_apply, mul_comm (G.pairWeight ψ Ψ hΨ univ _)]
  rw [hG.lintegral_mul_pairWeight_adj hψ hΨm hm h (g := fun s t => g (s, t)) hg]
  simp_rw [mul_comm (g _)]

end Tree

end SimpleGraph
