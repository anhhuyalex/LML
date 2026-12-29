/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.SelfAvoidingRecursion
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The matching generating function (monomer-dimer model)

`G.matchingPartition A x` is the sum of `x ^ |M|` over the matchings `M` of `G`, seen as sets of
edges, which cover no vertex of `A`: the partition function of the monomer-dimer model on `G` with
the vertices of `A` removed. Splitting the matchings according to the edge at a vertex `v` gives
the Heilmann–Lieb recursion, hence an exact recursion for the ratios
`Z (insert v A) / Z A`, the probability that `v` is not covered.

## Main results

* `SimpleGraph.matchingPartition_eq_add`: the recursion at a vertex;
* `SimpleGraph.matchingPartition_insert_div`: the recursion for the ratios;
* `SimpleGraph.two_mul_sum_card_mul_pow`: the mean size of a matching is half the mean number of
  covered vertices;
* `SimpleGraph.hasDerivAt_log_matchingPartition`: the derivative of `log Z` in the edge weight;
* `SimpleGraph.matchingPartition_singleton_div_mem_Icc_of_isRegular`: on a regular tree-like ball
  the probability that the centre is not covered is pinned by two iterates of a scalar recursion.
-/

@[expose] public section

open Finset Real

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

open Classical in
/-- The matchings of `G`, as finsets of edges, which cover no vertex of `A`. -/
noncomputable def matchingsAvoiding (A : Finset V) : Finset (Finset (Sym2 V)) :=
  {M | (∀ e ∈ M, e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∉ A) ∧ ∀ e ∈ M, ∀ f ∈ M, ∀ v ∈ e, v ∈ f → e = f}

/-- The matching generating function: the sum of `x ^ |M|` over the matchings of `G` which cover
no vertex of `A`. -/
noncomputable def matchingPartition {R : Type*} [CommSemiring R] (A : Finset V) (x : R) : R :=
  ∑ M ∈ G.matchingsAvoiding A, x ^ #M

variable {G}

omit [DecidableEq V] in
theorem mem_matchingsAvoiding {A : Finset V} {M : Finset (Sym2 V)} :
    M ∈ G.matchingsAvoiding A ↔ (∀ e ∈ M, e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∉ A) ∧
      ∀ e ∈ M, ∀ f ∈ M, ∀ v ∈ e, v ∈ f → e = f := by
  simp [matchingsAvoiding]

/-- A matching avoids `insert v A` if it avoids `A` and does not cover `v`. -/
theorem matchingsAvoiding_insert (A : Finset V) (v : V) :
    G.matchingsAvoiding (insert v A) = {M ∈ G.matchingsAvoiding A | ∀ e ∈ M, v ∉ e} := by
  ext M
  simp only [mem_filter, mem_matchingsAvoiding, mem_insert, not_or]
  refine ⟨fun ⟨h, hm⟩ => ⟨⟨fun e he => ⟨(h e he).1, fun w hw => ((h e he).2 w hw).2⟩, hm⟩,
    fun e he hv => ((h e he).2 v hv).1 rfl⟩, fun ⟨⟨h, hm⟩, hv⟩ => ⟨fun e he =>
      ⟨(h e he).1, fun w hw => ⟨fun hwv => hv e he (hwv ▸ hw), (h e he).2 w hw⟩⟩, hm⟩⟩

omit [DecidableEq V] in
theorem empty_mem_matchingsAvoiding (A : Finset V) : ∅ ∈ G.matchingsAvoiding A := by
  simp [mem_matchingsAvoiding]

omit [DecidableEq V] in
theorem matchingsAvoiding_anti : Antitone (G.matchingsAvoiding) := fun A B hAB M hM => by
  rw [mem_matchingsAvoiding] at hM ⊢
  exact ⟨fun e he => ⟨(hM.1 e he).1, fun v hv hvA => (hM.1 e he).2 v hv (hAB hvA)⟩, hM.2⟩

/-- The matchings with no restriction are the sets of edges with at most one edge at each
vertex. -/
theorem matchingsAvoiding_empty [DecidableRel G.Adj] :
    G.matchingsAvoiding ∅ = {M ∈ G.edgeFinset.powerset | ∀ v, #{e ∈ M | v ∈ e} ≤ 1} := by
  ext M
  simp only [mem_filter, mem_powerset, mem_matchingsAvoiding, notMem_empty, not_false_eq_true,
    implies_true, and_true, card_le_one, subset_iff, mem_edgeFinset]
  exact and_congr_right fun _ => ⟨fun h v e he f hf => h e he.1 f hf.1 v he.2 hf.2,
    fun h e he f hf v hve hvf => h v e ⟨he, hve⟩ f ⟨hf, hvf⟩⟩

/-- Adding the edge `s(v, u)` to a matching which avoids `u`, `v` and `A` gives a matching which
avoids `A`. -/
private theorem insert_mem_matchingsAvoiding {A : Finset V} {v u : V} (hv : v ∉ A)
    (hadj : G.Adj v u) (hu : u ∉ A) {M : Finset (Sym2 V)}
    (hM : M ∈ G.matchingsAvoiding (insert u (insert v A))) :
    insert s(v, u) M ∈ G.matchingsAvoiding A := by
  rw [mem_matchingsAvoiding] at hM ⊢
  have hfree (f) (hf : f ∈ M) (w) (hw : w ∈ f) (hwe : w ∈ s(v, u)) : False := by
    have h := (hM.1 f hf).2 w hw
    rcases Sym2.mem_iff.1 hwe with rfl | rfl
    · exact h (mem_insert_of_mem (mem_insert_self _ _))
    · exact h (mem_insert_self _ _)
  constructor
  · intro e he
    rcases mem_insert.1 he with rfl | he
    · refine ⟨hadj, fun w hw => ?_⟩
      rcases Sym2.mem_iff.1 hw with rfl | rfl
      exacts [hv, hu]
    · exact ⟨(hM.1 e he).1, fun w hw hwA =>
        (hM.1 e he).2 w hw (mem_insert_of_mem (mem_insert_of_mem hwA))⟩
  · intro e he f hf w hwe hwf
    rcases mem_insert.1 he with rfl | he <;> rcases mem_insert.1 hf with rfl | hf
    · rfl
    · exact (hfree f hf w hwf hwe).elim
    · exact (hfree e he w hwe hwf).elim
    · exact hM.2 e he f hf w hwe hwf

/-- The matchings which cover `v` are obtained by adding an edge `s(v, u)` to a matching which
avoids `u` and `v`. -/
private theorem filter_not_forall_notMem_matchingsAvoiding [DecidableRel G.Adj] {A : Finset V}
    {v : V} (hv : v ∉ A) :
    {M ∈ G.matchingsAvoiding A | ¬∀ e ∈ M, v ∉ e} =
      ({u | G.Adj v u ∧ u ∉ A} : Finset V).biUnion fun u =>
        (G.matchingsAvoiding (insert u (insert v A))).image (insert s(v, u)) := by
  ext M
  simp only [mem_filter, mem_biUnion, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨hM, hcov⟩
    push Not at hcov
    obtain ⟨e, he, hve⟩ := hcov
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 hve
    rw [mem_matchingsAvoiding] at hM
    refine ⟨u, ⟨(hM.1 _ he).1, (hM.1 _ he).2 u (Sym2.mem_mk_right _ _)⟩, M.erase s(v, u),
      mem_matchingsAvoiding.2 ⟨fun f hf => ?_, fun e' he' f hf =>
        hM.2 e' (mem_of_mem_erase he') f (mem_of_mem_erase hf)⟩, insert_erase he⟩
    rw [mem_erase] at hf
    refine ⟨(hM.1 f hf.2).1, fun w hw => ?_⟩
    simp only [mem_insert, not_or]
    exact ⟨fun h => hf.1 (hM.2 f hf.2 _ he w hw (h ▸ Sym2.mem_mk_right _ _)),
      fun h => hf.1 (hM.2 f hf.2 _ he w hw (h ▸ Sym2.mem_mk_left _ _)),
      (hM.1 f hf.2).2 w hw⟩
  · rintro ⟨u, hu, M', hM', rfl⟩
    exact ⟨insert_mem_matchingsAvoiding hv hu.1 hu.2 hM',
      fun h => h _ (mem_insert_self _ _) (Sym2.mem_mk_left _ _)⟩

/-- **The recursion at a vertex** (Heilmann–Lieb): a matching avoiding `A` either does not cover
`v`, or contains exactly one edge `s(v, u)`, with `u` a neighbour of `v` outside `A`. -/
theorem matchingPartition_eq_add [DecidableRel G.Adj] {R : Type*} [CommSemiring R] {A : Finset V}
    {v : V} (hv : v ∉ A) (x : R) :
    G.matchingPartition A x = G.matchingPartition (insert v A) x +
      x * ∑ u with G.Adj v u ∧ u ∉ A, G.matchingPartition (insert u (insert v A)) x := by
  have hnotMem (u : V) {M} (hM : M ∈ G.matchingsAvoiding (insert u (insert v A))) :
      s(v, u) ∉ M := fun h => ((mem_matchingsAvoiding.1 hM).1 _ h).2 v (Sym2.mem_mk_left _ _)
    (mem_insert_of_mem (mem_insert_self _ _))
  simp only [matchingPartition]
  have hsplit := sum_filter_add_sum_filter_not (G.matchingsAvoiding A)
    (fun M => ∀ e ∈ M, v ∉ e) fun M => x ^ #M
  rw [← matchingsAvoiding_insert, filter_not_forall_notMem_matchingsAvoiding hv] at hsplit
  rw [← hsplit, sum_biUnion, mul_sum]
  · refine congrArg _ (sum_congr rfl fun u _ => ?_)
    rw [sum_image fun M hM N hN h => ?_, mul_sum]
    · exact sum_congr rfl fun M hM => by rw [card_insert_of_notMem (hnotMem u hM), pow_succ']
    · rw [← erase_insert (hnotMem u hM), h, erase_insert (hnotMem u hN)]
  · intro u hu w hw huw
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu hw
    simp only [Function.onFun, Finset.disjoint_left]
    intro M hMu hMw
    refine absurd ?_ huw
    obtain ⟨N, hN, rfl⟩ := mem_image.1 hMu
    obtain ⟨N', hN', h⟩ := mem_image.1 hMw
    have hm := (mem_matchingsAvoiding.1 (insert_mem_matchingsAvoiding hv hu.1 hu.2 hN)).2
    have h1 := hm _ (mem_insert_self _ _) s(v, w) (h ▸ mem_insert_self _ _) v
      (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
    exact Sym2.congr_right.1 h1

/-- **The mean size of a matching** is half the mean number of covered vertices. -/
theorem two_mul_sum_card_mul_pow {R : Type*} [CommRing R] (A : Finset V) (x : R) :
    2 * ∑ M ∈ G.matchingsAvoiding A, (#M : R) * x ^ #M =
      ∑ v ∈ Aᶜ, (G.matchingPartition A x - G.matchingPartition (insert v A) x) := by
  have h (v : V) : G.matchingPartition A x - G.matchingPartition (insert v A) x =
      ∑ M ∈ G.matchingsAvoiding A, if ∃ e ∈ M, v ∈ e then x ^ #M else 0 := by
    have hsplit := sum_filter_add_sum_filter_not (G.matchingsAvoiding A)
      (fun M => ∀ e ∈ M, v ∉ e) fun M => x ^ #M
    simp only [← matchingsAvoiding_insert, not_forall, not_not, exists_prop] at hsplit
    rw [← sum_filter, sub_eq_iff_eq_add']
    exact hsplit.symm
  simp only [h]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun M hM => ?_
  rw [mem_matchingsAvoiding] at hM
  have hcov : ({v ∈ Aᶜ | ∃ e ∈ M, v ∈ e} : Finset V) = M.biUnion Sym2.toFinset := by
    ext v
    simp only [mem_filter, mem_compl, mem_biUnion, Sym2.mem_toFinset]
    exact and_iff_right_of_imp fun ⟨e, he, hv⟩ => (hM.1 e he).2 v hv
  have hdisj : (M : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset := fun e he f hf hef => by
    simp only [Function.onFun, Finset.disjoint_left]
    intro v hve hvf
    exact hef (hM.2 e he f hf v (Sym2.mem_toFinset.1 hve) (Sym2.mem_toFinset.1 hvf))
  have hcard : #({v ∈ Aᶜ | ∃ e ∈ M, v ∈ e} : Finset V) = 2 * #M := by
    rw [hcov, card_biUnion hdisj, mul_comm]
    exact sum_const_nat fun e he => Sym2.card_toFinset_of_not_isDiag _
      (G.not_isDiag_of_mem_edgeSet (hM.1 e he).1)
  simp only [← sum_filter, sum_const, nsmul_eq_mul, hcard, Nat.cast_mul, Nat.cast_two, mul_assoc]

omit [DecidableEq V] in
/-- With edge weight `0` only the empty matching counts. -/
@[simp]
theorem matchingPartition_zero {R : Type*} [CommSemiring R] (A : Finset V) :
    G.matchingPartition A (0 : R) = 1 := by
  rw [matchingPartition, sum_eq_single_of_mem _ (empty_mem_matchingsAvoiding A) fun M _ hM => by
    rw [zero_pow (card_ne_zero.2 (ne_empty_iff_nonempty.1 hM))], card_empty, pow_zero]

section Ordered

variable {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R] {x : R}

omit [DecidableEq V] in
theorem one_le_matchingPartition (A : Finset V) (hx : 0 ≤ x) : 1 ≤ G.matchingPartition A x := by
  refine le_trans (by simp) (single_le_sum (fun M _ => pow_nonneg hx _)
    (empty_mem_matchingsAvoiding A))

omit [DecidableEq V] in
theorem matchingPartition_anti (hx : 0 ≤ x) : Antitone fun A => G.matchingPartition A x :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (matchingsAvoiding_anti h) fun _ _ _ =>
    pow_nonneg hx _

end Ordered

section Real

variable {x : ℝ}

omit [DecidableEq V] in
theorem matchingPartition_pos (A : Finset V) (hx : 0 ≤ x) : 0 < G.matchingPartition A x :=
  one_pos.trans_le (one_le_matchingPartition A hx)

/-- The ratio `Z (insert v A) / Z A`, the probability that `v` is not covered, lies in
`[0, 1]`. -/
theorem matchingPartition_insert_div_mem_Icc (A : Finset V) (v : V) (hx : 0 ≤ x) :
    G.matchingPartition (insert v A) x / G.matchingPartition A x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (matchingPartition_pos _ hx).le (matchingPartition_pos _ hx).le,
    (div_le_one (matchingPartition_pos _ hx)).2 (matchingPartition_anti hx (subset_insert _ _))⟩

/-- **The recursion for the ratios**: the probability that `v` is not covered is
`(1 + x ∑_u r_u)⁻¹`, where `r_u` is the probability that the neighbour `u` is not covered once
`v` is removed. It is exact on every graph. -/
theorem matchingPartition_insert_div [DecidableRel G.Adj] {A : Finset V} {v : V} (hv : v ∉ A)
    (hx : 0 ≤ x) :
    G.matchingPartition (insert v A) x / G.matchingPartition A x =
      (1 + x * ∑ u with G.Adj v u ∧ u ∉ A,
        G.matchingPartition (insert u (insert v A)) x /
          G.matchingPartition (insert v A) x)⁻¹ := by
  have h := (matchingPartition_pos (G := G) (insert v A) hx).ne'
  simp only [← sum_div, mul_div_assoc', one_add_div h, inv_div]
  rw [matchingPartition_eq_add hv]

/-- The probability that `v` is covered is at most `x` times its degree. -/
theorem one_sub_matchingPartition_insert_div_le [DecidableRel G.Adj] {A : Finset V} {v : V}
    (hv : v ∉ A) (hx : 0 ≤ x) :
    1 - G.matchingPartition (insert v A) x / G.matchingPartition A x ≤ x * G.degree v := by
  rw [matchingPartition_insert_div hv hx]
  set s : ℝ := ∑ u with G.Adj v u ∧ u ∉ A,
    G.matchingPartition (insert u (insert v A)) x / G.matchingPartition (insert v A) x with hs
  have hs0 : 0 ≤ s := sum_nonneg fun u _ => (matchingPartition_insert_div_mem_Icc _ u hx).1
  have hsd : s ≤ G.degree v := by
    refine (sum_le_card_nsmul _ _ (1 : ℝ) fun u _ =>
      (matchingPartition_insert_div_mem_Icc _ u hx).2).trans ?_
    rw [nsmul_one, ← card_neighborFinset_eq_degree]
    have hsub : ({u | G.Adj v u ∧ u ∉ A} : Finset V) ⊆ G.neighborFinset v := fun u hu =>
      (mem_neighborFinset _ _ _).2 (mem_filter.1 hu).2.1
    exact_mod_cast card_le_card hsub
  have h : 1 - (1 + x * s)⁻¹ ≤ x * s := by
    have h1 : 0 < 1 + x * s := by positivity
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', inv_eq_one_div, le_div_iff₀ h1]
    nlinarith [sq_nonneg (x * s)]
  exact h.trans (mul_le_mul_of_nonneg_left hsd hx)

omit [DecidableEq V] in
/-- **On a regular tree-like ball** of radius `2 n + 1` around `v`, with degree `d` within distance
`2 n`, the probability that `v` is not covered lies between the values at `1` and at `0` of the
`2 n`-th iterate of `y ↦ (1 + x (d - 1) y)⁻¹`, each inserted into `s ↦ (1 + x d s)⁻¹`. -/
theorem matchingPartition_singleton_div_mem_Icc_of_isRegular [DecidableRel G.Adj] (hx : 0 ≤ x)
    {d : ℕ} (n : ℕ) (v : V) (hT : (G.induce {w | G.edist v w ≤ (2 * n + 1 : ℕ)}).IsTree)
    (hd : ∀ w, G.edist v w ≤ (2 * n : ℕ) → G.degree w = d) :
    G.matchingPartition {v} x / G.matchingPartition ∅ x ∈ Set.Icc
      (1 + x * (d * (fun y : ℝ => (1 + x * ((d - 1 : ℕ) * y))⁻¹)^[2 * n] 1))⁻¹
      (1 + x * (d * (fun y : ℝ => (1 + x * ((d - 1 : ℕ) * y))⁻¹)^[2 * n] 0))⁻¹ := by
  classical
  set g : ℝ → ℝ := fun s => (1 + x * s)⁻¹ with hg
  have hganti : AntitoneOn g (Set.Ici 0) := fun a (ha : 0 ≤ a) b _ hab =>
    inv_anti₀ (by positivity) (add_le_add le_rfl (mul_le_mul_of_nonneg_left hab hx))
  have hg0 (s : ℝ) (hs : 0 ≤ s) : 0 ≤ g s := inv_nonneg.2 (by positivity)
  -- the ratios solve the recursion exactly
  set r : Finset V → V → ℝ :=
    fun A w => G.matchingPartition (insert w A) x / G.matchingPartition A x with hr
  have hrec (A : Finset V) (w : V) (hw : w ∉ A) :
      r A w = g (∑ k with G.Adj w k ∧ k ∉ A, r (insert w A) k) :=
    matchingPartition_insert_div hw hx
  have hsand (k : V) (hk : k ∈ G.neighborFinset v) :=
    G.selfAvoidingRecursion_two_mul_le_and_le hganti hg0 hrec le_rfl
      (fun A w _ => matchingPartition_insert_div_mem_Icc A w hx) n (A := {v}) (v := k)
      (mem_singleton.not.2 ((mem_neighborFinset _ _ _).1 hk).ne')
  have hsum (c : ℝ) : ∑ k ∈ G.neighborFinset v,
      G.selfAvoidingRecursion (fun _ => g) c (2 * n) {v} k =
        d * (fun y : ℝ => g ((d - 1 : ℕ) * y))^[2 * n] c := by
    simp only [← nsmul_eq_mul]
    exact G.sum_selfAvoidingRecursion_eq_nsmul_iterate g c (2 * n) v hT hd
  have hlo := (hsum 0).symm.trans_le (sum_le_sum fun k hk => (hsand k hk).1)
  have hhi := (sum_le_sum fun k hk => (hsand k hk).2).trans_eq (hsum 1)
  have h0 : 0 ≤ ∑ k ∈ G.neighborFinset v, r {v} k :=
    sum_nonneg fun k _ => (matchingPartition_insert_div_mem_Icc _ k hx).1
  have hroot : G.matchingPartition {v} x / G.matchingPartition ∅ x =
      g (∑ k ∈ G.neighborFinset v, r {v} k) := by
    have h := hrec ∅ v (notMem_empty v)
    have hset : ({k | G.Adj v k ∧ k ∉ (∅ : Finset V)} : Finset V) = G.neighborFinset v := by
      ext k
      simp
    rwa [hset, insert_empty] at h
  rw [hroot]
  have hlo0 : 0 ≤ d * (fun y : ℝ => g ((d - 1 : ℕ) * y))^[2 * n] 0 := by
    refine mul_nonneg (Nat.cast_nonneg _) (Set.MapsTo.iterate (s := Set.Ici (0 : ℝ))
      (fun y (hy : 0 ≤ y) => hg0 _ (mul_nonneg (Nat.cast_nonneg _) hy)) _ Set.self_mem_Ici)
  exact ⟨hganti h0 (h0.trans hhi) hhi, hganti hlo0 h0 hlo⟩

omit [DecidableEq V] in
/-- `log Z` is differentiable at every nonnegative edge weight. -/
theorem differentiableAt_log_matchingPartition (A : Finset V) (hx : 0 ≤ x) :
    DifferentiableAt ℝ (fun y => log (G.matchingPartition A y)) x := by
  refine DifferentiableAt.log ?_ (matchingPartition_pos A hx).ne'
  unfold matchingPartition
  fun_prop

/-- **The derivative of `log Z` in the edge weight**: `2 x (log Z)'` is the mean number of covered
vertices. -/
theorem hasDerivAt_log_matchingPartition (A : Finset V) (hx : 0 < x) :
    HasDerivAt (fun y => log (G.matchingPartition A y))
      ((∑ v ∈ Aᶜ, (1 - G.matchingPartition (insert v A) x / G.matchingPartition A x)) /
        (2 * x)) x := by
  have hZ := (matchingPartition_pos (G := G) A hx.le).ne'
  set Z' : ℝ := ∑ M ∈ G.matchingsAvoiding A, (#M : ℝ) * x ^ (#M - 1) with hZ'
  have h : HasDerivAt (fun y : ℝ => G.matchingPartition A y) Z' x :=
    HasDerivAt.fun_sum fun M _ => hasDerivAt_pow #M x
  have hx' : x * Z' = ∑ M ∈ G.matchingsAvoiding A, (#M : ℝ) * x ^ #M := by
    rw [hZ', mul_sum]
    refine sum_congr rfl fun M _ => ?_
    rcases Nat.eq_zero_or_pos #M with h0 | h0
    · simp [h0]
    · rw [mul_left_comm, mul_pow_sub_one h0.ne']
  have hsum : ∑ v ∈ Aᶜ, (1 - G.matchingPartition (insert v A) x / G.matchingPartition A x) =
      2 * (x * Z') / G.matchingPartition A x := by
    rw [hx', two_mul_sum_card_mul_pow, sum_div]
    exact sum_congr rfl fun v _ => by rw [sub_div, div_self hZ]
  refine (h.log hZ).congr_deriv ?_
  rw [hsum]
  field_simp

/-- On a graph with degrees at most `d`, the derivative of `log Z` in a positive edge weight lies
between `0` and `d / 2` per vertex of the graph outside `A`. -/
theorem deriv_log_matchingPartition_mem_Icc [DecidableRel G.Adj] {d : ℕ}
    (hd : ∀ v, G.degree v ≤ d) (A : Finset V) (hx : 0 < x) :
    deriv (fun y => log (G.matchingPartition A y)) x ∈ Set.Icc (0 : ℝ) (#Aᶜ * (d / 2)) := by
  have h (v : V) (hv : v ∈ Aᶜ) :
      0 ≤ 1 - G.matchingPartition (insert v A) x / G.matchingPartition A x ∧
        1 - G.matchingPartition (insert v A) x / G.matchingPartition A x ≤ x * d :=
    ⟨sub_nonneg.2 (matchingPartition_insert_div_mem_Icc A v hx.le).2,
      (one_sub_matchingPartition_insert_div_le (mem_compl.1 hv) hx.le).trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (hd v)) hx.le)⟩
  have h2 : 0 < 2 * x := mul_pos two_pos hx
  rw [(hasDerivAt_log_matchingPartition A hx).deriv]
  refine ⟨div_nonneg (sum_nonneg fun v hv => (h v hv).1) h2.le, (div_le_iff₀ h2).2 ?_⟩
  refine (sum_le_card_nsmul _ _ _ fun v hv => (h v hv).2).trans_eq ?_
  rw [nsmul_eq_mul]
  ring

end Real

end SimpleGraph
