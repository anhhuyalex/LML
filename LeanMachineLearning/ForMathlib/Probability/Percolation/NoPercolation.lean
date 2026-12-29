/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Percolation.BurtonKeane
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import TauCeti.MeasureTheory.MeasurableSpace.SimpleGraph

/-!
# No percolation from vanishing average connections

Let `μ k` be bond percolations on `ℤ ^ d` which are insertion tolerant uniformly in `k`, become
translation invariant as `k → ∞`, and whose probabilities of connection, averaged over pairs of
sites of large finite sets, become small. Then they do not percolate, uniformly: the probability
that the origin is connected to the outside of a large box is eventually small.

No limit of the `μ k` is assumed to exist, and no ergodicity is used: a subsequential weak limit
has at most two infinite clusters, by `TauCeti.measure_three_infinite_clusters_eq_zero`, so two
sites in infinite clusters are connected often enough for the averages to see the percolation.

## Main results

* `TauCeti.eventually_real_reachable_outside_le`.

## References

* M. Aizenman, H. Duminil-Copin, V. Sidoravicius, *Random currents and continuity of Ising model's
  spontaneous magnetization*, Comm. Math. Phys. 334 (2015), 719-742, where the argument is made for
  the random current measures, through their infinite-volume limit, its ergodicity and the
  uniqueness of the infinite cluster.
* R. M. Burton, M. Keane, *Density and uniqueness in percolation*, Comm. Math. Phys. 121 (1989),
  501-505.
-/

public section

open MeasureTheory SimpleGraph Finset Filter Topology
open scoped ENNReal symmDiff

namespace TauCeti

variable {d : ℕ}

/-- The sites of `ℤ ^ d`. -/
local notation "ℤᵈ" => Fin d → ℤ

/-- The box of radius `n` around the origin. -/
local notation "B[" n "]" =>
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-((n : ℕ) : ℤ)) ((n : ℕ) : ℤ))

/-- The graph obtained from `G` by opening all the bonds within `S`. -/
local notation "O[" S "]" =>
  (latticeGraph d ⊓ fromRel fun x y : ℤᵈ ↦ x ∈ (S : Finset (Fin d → ℤ)) ∧ y ∈ S)

/-- The part of `G` within `S`. -/
local notation G " ↾ " S =>
  (G ⊓ fromRel fun x y : ℤᵈ ↦ x ∈ (S : Finset (Fin d → ℤ)) ∧ y ∈ S)

/-- The graph of the configuration `ω`. -/
local notation "g[" ω "]" =>
  (fromEdgeSet ((ω : Sym2 (Fin d → ℤ) → Bool) ⁻¹' (Singleton.singleton true)))

private lemma measurable_graph : Measurable fun ω : Sym2 ℤᵈ → Bool ↦ g[ω] := by
  refine measurable_fromEdgeSet.comp (measurable_set_iff.2 fun e ↦ ?_)
  exact (measurable_from_top (f := fun b : Bool ↦ b ∈ ({true} : Set Bool))).comp
    (measurable_pi_apply e)

private lemma measurable_restrict (S : Finset ℤᵈ) :
    Measurable fun G : SimpleGraph ℤᵈ ↦ G ↾ S := by
  refine SimpleGraph.measurable_iff_adj.2 fun u v ↦ ?_
  simp only [inf_adj]
  exact (by fun_prop : Measurable fun G : SimpleGraph ℤᵈ ↦ G.Adj u v).and measurable_const

private lemma measurable_connect (S : Finset ℤᵈ) (x y : ℤᵈ) :
    MeasurableSet {G : SimpleGraph ℤᵈ | (G ↾ S).Reachable x y} :=
  measurable_restrict S (measurableSet_setOf_reachable x y)

/-- A configuration event which depends on finitely many bonds is clopen. -/
private lemma isClopen_of_mem_measurableCylinders {K : Set (Sym2 ℤᵈ → Bool)}
    (hK : K ∈ measurableCylinders fun _ : Sym2 ℤᵈ ↦ Bool) : IsClopen K := by
  obtain ⟨s, S, -, rfl⟩ := (mem_measurableCylinders _).1 hK
  exact (isClopen_discrete S).preimage (by exact continuous_pi fun i ↦ continuous_apply _)

/-- Events which agree on the bonds of a finite set of pairs of sites are cylinders. -/
private lemma mem_measurableCylinders_of_dependsOn {K : Set (Sym2 ℤᵈ → Bool)}
    (s : Finset (Sym2 ℤᵈ)) (hK : ∀ ω ω', (∀ e ∈ s, ω e = ω' e) → (ω ∈ K ↔ ω' ∈ K)) :
    K ∈ measurableCylinders fun _ : Sym2 ℤᵈ ↦ Bool := by
  refine (mem_measurableCylinders _).2 ⟨s, s.restrict '' K, .of_discrete, ?_⟩
  ext ω
  refine ⟨fun hω ↦ ⟨ω, hω, rfl⟩, fun ⟨ω', hω', h⟩ ↦ ?_⟩
  exact (hK ω' ω fun e he ↦ congrFun h ⟨e, he⟩).1 hω'

/-- Connections within a finite set depend on finitely many bonds. -/
private lemma connect_mem_measurableCylinders (S : Finset ℤᵈ) (x y : ℤᵈ) :
    {ω : Sym2 ℤᵈ → Bool | (g[ω] ↾ S).Reachable x y} ∈
      measurableCylinders fun _ : Sym2 ℤᵈ ↦ Bool := by
  refine mem_measurableCylinders_of_dependsOn S.sym2 fun ω ω' h ↦ ?_
  have : (g[ω] ↾ S) = g[ω'] ↾ S := by
    ext a b
    simp only [inf_adj, fromEdgeSet_adj, fromRel_adj, Set.mem_preimage, Set.mem_singleton_iff]
    refine and_congr_left fun ⟨_, hab⟩ ↦ and_congr_left fun _ ↦ ?_
    have hS : a ∈ S ∧ b ∈ S := hab.elim id And.symm
    rw [h s(a, b) (mk_mem_sym2_iff.2 hS)]
  simp only [Set.mem_ofPred_eq, this]

/-- A finite measure which is dominated on the cylinder events is dominated. -/
private lemma measure_le_of_forall_measurableCylinders (ρ₁ ρ₂ : Measure (Sym2 ℤᵈ → Bool))
    [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
    (h : ∀ K ∈ measurableCylinders (fun _ : Sym2 ℤᵈ ↦ Bool), ρ₁ K ≤ ρ₂ K) : ρ₁ ≤ ρ₂ := by
  refine Measure.le_iff.2 fun E hE ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hgen : (MeasurableSpace.pi : MeasurableSpace (Sym2 ℤᵈ → Bool)) =
      MeasurableSpace.generateFrom (measurableCylinders fun _ : Sym2 ℤᵈ ↦ Bool) :=
    generateFrom_measurableCylinders.symm
  obtain ⟨K, hK, hKE⟩ := MeasureTheory.exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ := ρ₁ + ρ₂) isSetRing_measurableCylinders
    ⟨{Set.univ}, Set.countable_singleton _, by
      simpa using univ_mem_measurableCylinders fun _ : Sym2 ℤᵈ ↦ Bool, by simp⟩ hgen hE
    (ε := (ε : ℝ≥0∞))
    (ENNReal.coe_pos.2 hε)
  rw [add_apply] at hKE
  have h1 : ρ₁ E ≤ ρ₁ K + ρ₁ (K ∆ E) := by
    refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
    by_cases hωK : ω ∈ K
    · exact .inl hωK
    · exact .inr (.inr ⟨hω, hωK⟩)
  have h2 : ρ₂ K ≤ ρ₂ E + ρ₂ (K ∆ E) := by
    refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
    by_cases hωE : ω ∈ E
    · exact .inl hωE
    · exact .inr (.inl ⟨hω, hωE⟩)
  calc ρ₁ E ≤ ρ₁ K + ρ₁ (K ∆ E) := h1
    _ ≤ (ρ₂ E + ρ₂ (K ∆ E)) + ρ₁ (K ∆ E) := by gcongr; exact (h K hK).trans h2
    _ ≤ ρ₂ E + ε := by
      rw [add_assoc, add_comm (ρ₂ (K ∆ E))]
      gcongr

/-- With at most two infinite clusters, at least half of the pairs of sites in infinite clusters
are connected. -/
private lemma sq_card_le_two_mul_card_reachable (G : SimpleGraph ℤᵈ) (S : Finset ℤᵈ)
    [DecidableRel G.Reachable]
    (h3 : ¬∃ x : Fin 3 → ℤᵈ, (∀ i, {y | G.Reachable (x i) y}.Infinite) ∧
      Pairwise fun i j ↦ ¬G.Reachable (x i) (x j))
    (hS : ∀ x ∈ S, {y | G.Reachable x y}.Infinite) :
    #S ^ 2 ≤ 2 * #{p ∈ S ×ˢ S | G.Reachable p.1 p.2} := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  set S₁ := S.filter (G.Reachable a) with hS₁
  set S₂ := S.filter fun x ↦ ¬G.Reachable a x with hS₂
  have h2 : ∀ x ∈ S₂, ∀ y ∈ S₂, G.Reachable x y := fun x hx y hy ↦ by
    by_contra hxy
    rw [hS₂, mem_filter] at hx hy
    refine h3 ⟨![a, x, y], fun i ↦ ?_, fun i j hij h ↦ ?_⟩
    · fin_cases i
      exacts [hS a ha, hS x hx.1, hS y hy.1]
    · have hxa : ¬G.Reachable x a := fun h ↦ hx.2 h.symm
      have hya : ¬G.Reachable y a := fun h ↦ hy.2 h.symm
      have hyx : ¬G.Reachable y x := fun h ↦ hxy h.symm
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | exact hx.2 h | exact hy.2 h | exact hxy h | exact hxa h | exact hya h | exact hyx h
  have hsub : S₁ ×ˢ S₁ ∪ S₂ ×ˢ S₂ ⊆ {p ∈ S ×ˢ S | G.Reachable p.1 p.2} := by
    rintro ⟨x, y⟩ hp
    rw [mem_union, mem_product, mem_product] at hp
    rw [mem_filter, mem_product]
    rcases hp with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hS₁, mem_filter] at hx hy
      exact ⟨⟨hx.1, hy.1⟩, hx.2.symm.trans hy.2⟩
    · exact ⟨⟨(mem_filter.1 hx).1, (mem_filter.1 hy).1⟩, h2 x hx y hy⟩
  have hdisj : Disjoint (S₁ ×ˢ S₁) (S₂ ×ˢ S₂) :=
    disjoint_product.2 (.inl (disjoint_filter_filter_not _ _ _))
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_product, card_product] at hcard
  have hsplit : #S₁ + #S₂ = #S := card_filter_add_card_filter_not _
  rw [← hsplit]
  nlinarith [two_mul_le_add_sq #S₁ #S₂]

/-- A second moment bound: if the square of the number of the events `A i` that occur is almost
surely at most `C` times the number of the events `B j` that occur, then the same holds between the
square of the expected number and the expected number. -/
private lemma sq_sum_measureReal_le {α ι κ : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (s : Finset ι) (A : ι → Set α) (t : Finset κ) (B : κ → Set α)
    (hA : ∀ i, MeasurableSet (A i)) (hB : ∀ j, MeasurableSet (B j)) (C : ℝ)
    (h : ∀ᵐ a ∂ν, (∑ i ∈ s, (A i).indicator 1 a) ^ 2 ≤
      C * ∑ j ∈ t, (B j).indicator (1 : α → ℝ) a) :
    (∑ i ∈ s, ν.real (A i)) ^ 2 ≤ C * ∑ j ∈ t, ν.real (B j) := by
  set N : α → ℝ := fun a ↦ ∑ i ∈ s, (A i).indicator 1 a with hN
  have hAi (i : ι) : Integrable ((A i).indicator (1 : α → ℝ)) ν :=
    (integrable_const 1).indicator (hA i)
  have hBi (j : κ) : Integrable ((B j).indicator (1 : α → ℝ)) ν :=
    (integrable_const 1).indicator (hB j)
  have hNm : MemLp N 2 ν := memLp_finsetSum _ fun i _ ↦
    (memLp_const 1).indicator (hA i).nullMeasurableSet
  have hEN : ∫ a, N a ∂ν = ∑ i ∈ s, ν.real (A i) := by
    rw [integral_finsetSum _ fun i _ ↦ hAi i]
    exact sum_congr rfl fun i _ ↦ integral_indicator_one (hA i)
  have hjensen : (∫ a, N a ∂ν) ^ 2 ≤ ∫ a, N a ^ 2 ∂ν := by
    have h := ProbabilityTheory.variance_nonneg N ν
    rw [ProbabilityTheory.variance_eq_sub hNm] at h
    exact sub_nonneg.1 h
  have hfinal := hjensen.trans (integral_mono_ae hNm.integrable_sq
    ((integrable_finsetSum _ fun j _ ↦ hBi j).const_mul C) h)
  rwa [integral_const_mul, hEN, integral_finsetSum _ fun j _ ↦ hBi j,
    sum_congr rfl fun j _ ↦ integral_indicator_one (hB j)] at hfinal

/-- The event that the cluster of a site is infinite is a translate of the same event at the
origin. -/
private lemma preimage_comap_setOf_infinite_reachable (x : ℤᵈ) :
    (fun G : SimpleGraph ℤᵈ ↦ G.comap (· + x)) ⁻¹' {G | {y | G.Reachable 0 y}.Infinite} =
      {G | {y | G.Reachable x y}.Infinite} := by
  ext G
  let φ : G.comap (· + x) ≃g G := Iso.comap (Equiv.addRight x) G
  have himg : {y | G.Reachable x y} =
      (Equiv.addRight x) '' {y | (G.comap (· + x)).Reachable 0 y} := by
    refine Set.ext fun y ↦ ?_
    rw [(Equiv.addRight x).image_eq_preimage_symm]
    have h := φ.reachable_iff (u := 0) (v := (Equiv.addRight x).symm y)
    have h0 : φ 0 = x := zero_add x
    have hy : φ ((Equiv.addRight x).symm y) = y := (Equiv.addRight x).apply_symm_apply y
    rw [h0, hy] at h
    exact h
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [himg, Set.infinite_image_iff (Equiv.addRight x).injective.injOn]

/-- A translation-invariant percolation with at most two infinite clusters whose average connection
probabilities are arbitrarily small does not percolate. -/
private lemma measure_infinite_eq_zero (ν : Measure (SimpleGraph ℤᵈ)) [IsProbabilityMeasure ν]
    (hinv : ∀ a : ℤᵈ, MeasurePreserving (fun G : SimpleGraph ℤᵈ ↦ G.comap (· + a)) ν ν)
    (h3 : ν {G | ∃ x : Fin 3 → ℤᵈ, (∀ i, {y | G.Reachable (x i) y}.Infinite) ∧
      Pairwise fun i j ↦ ¬G.Reachable (x i) (x j)} = 0)
    (hmeas : ∀ x : ℤᵈ, MeasurableSet {G : SimpleGraph ℤᵈ | {y | G.Reachable x y}.Infinite})
    (hreach : ∀ x y : ℤᵈ, MeasurableSet {G : SimpleGraph ℤᵈ | G.Reachable x y})
    (hdecay : ∀ ε : ℝ, 0 < ε → ∃ Q : Finset ℤᵈ, Q.Nonempty ∧
      ∑ x ∈ Q, ∑ y ∈ Q, ν.real {G | G.Reachable x y} ≤ ε * #Q ^ 2) :
    ν {G | {y | G.Reachable 0 y}.Infinite} = 0 := by
  classical
  set I : ℤᵈ → Set (SimpleGraph ℤᵈ) := fun x ↦ {G | {y | G.Reachable x y}.Infinite} with hI
  have hshift (x : ℤᵈ) : ν.real (I x) = ν.real (I 0) := by
    simp only [hI, ← preimage_comap_setOf_infinite_reachable x]
    exact (hinv x).measureReal_preimage (hmeas 0).nullMeasurableSet
  have key (ε : ℝ) (hε : 0 < ε) : ν.real (I 0) ^ 2 ≤ 2 * ε := by
    obtain ⟨Q, hQ, hle⟩ := hdecay ε hε
    set N : SimpleGraph ℤᵈ → ℝ := fun G ↦ ∑ x ∈ Q, (I x).indicator 1 G with hN
    set M : SimpleGraph ℤᵈ → ℝ := fun G ↦
      ∑ p ∈ Q ×ˢ Q, {H : SimpleGraph ℤᵈ | H.Reachable p.1 p.2}.indicator 1 G with hM
    have hae : ∀ᵐ G ∂ν, N G ^ 2 ≤ 2 * M G := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with G hG
      have hNG : N G = #(Q.filter fun x ↦ G ∈ I x) := by
        simp only [hN, Set.indicator_apply, Pi.one_apply, sum_boole]
      set S := Q.filter fun x ↦ G ∈ I x with hS
      have hcard := sq_card_le_two_mul_card_reachable G S hG fun x hx ↦ (mem_filter.1 hx).2
      have hMG : (#{p ∈ S ×ˢ S | G.Reachable p.1 p.2} : ℝ) ≤ M G := by
        have hMG : M G = #{p ∈ Q ×ˢ Q | G.Reachable p.1 p.2} := by
          rw [card_filter]
          push_cast
          rfl
        rw [hMG]
        exact_mod_cast card_le_card (filter_subset_filter _
          (product_subset_product (filter_subset _ _) (filter_subset _ _)))
      rw [hNG]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hMG zero_le_two)
      exact_mod_cast hcard
    have hfinal := sq_sum_measureReal_le ν Q I (Q ×ˢ Q) (fun p ↦ {G | G.Reachable p.1 p.2})
      hmeas (fun p ↦ hreach p.1 p.2) 2 hae
    rw [sum_congr rfl fun x _ ↦ hshift x, sum_const, nsmul_eq_mul, mul_pow, sum_product] at hfinal
    have hQ0 : (0 : ℝ) < #Q ^ 2 := pow_pos (Nat.cast_pos.2 hQ.card_pos) 2
    refine le_of_mul_le_mul_left ?_ hQ0
    exact hfinal.trans ((mul_le_mul_of_nonneg_left hle zero_le_two).trans_eq (by ring))
  have h0 : ν.real (I 0) ^ 2 ≤ 0 := le_of_forall_pos_le_add fun ε hε ↦ by
    have := key (ε / 2) (half_pos hε)
    linarith
  have h1 : ν.real (I 0) = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h0 (sq_nonneg _))
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h1

private lemma box_mono {m n : ℕ} (h : m ≤ n) : B[m] ⊆ B[n] :=
  Fintype.piFinset_subset _ _ fun _ ↦
    Finset.Icc_subset_Icc (neg_le_neg (Int.ofNat_le.2 h)) (Int.ofNat_le.2 h)

private lemma restrict_box_mono (G : SimpleGraph ℤᵈ) {m n : ℕ} (h : m ≤ n) :
    (G ↾ B[m]) ≤ (G ↾ B[n]) := by
  intro u v huv
  simp only [inf_adj, fromRel_adj] at huv ⊢
  refine ⟨huv.1, huv.2.1, huv.2.2.imp (fun a ↦ ?_) fun a ↦ ?_⟩
  all_goals exact ⟨box_mono h a.1, box_mono h a.2⟩

/-- A walk stays in some box, so connections are exhausted by the connections within boxes. -/
private lemma reachable_iff_exists_box (G : SimpleGraph ℤᵈ) (x y : ℤᵈ) :
    G.Reachable x y ↔ ∃ n : ℕ, (G ↾ B[n]).Reachable x y := by
  refine ⟨fun h ↦ ?_, fun ⟨n, h⟩ ↦ h.mono inf_le_left⟩
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨0, .refl _⟩
  | @tail b c _ hbc ih =>
    obtain ⟨n, hn⟩ := ih
    set m : ℕ := n ⊔ (univ.sup fun i ↦ (b i).natAbs) ⊔ univ.sup fun i ↦ (c i).natAbs with hm
    have hmem (z : ℤᵈ) (hz : (univ.sup fun i ↦ (z i).natAbs) ≤ m) : z ∈ B[m] := by
      refine Fintype.mem_piFinset.2 fun i ↦ Finset.mem_Icc.2 (abs_le.1 ?_)
      rw [Int.abs_eq_natAbs]
      exact_mod_cast (le_sup (f := fun i ↦ (z i).natAbs) (mem_univ i)).trans hz
    have hnm : n ≤ m := le_sup_left.trans le_sup_left
    refine ⟨m, (hn.mono (restrict_box_mono G hnm)).trans (Adj.reachable ⟨hbc, ?_⟩)⟩
    · exact ⟨hbc.ne, .inl ⟨hmem b (le_sup_right.trans le_sup_left), hmem c le_sup_right⟩⟩

/-- In the lattice a path from the origin leaves the box of radius `n` through its outer
boundary. -/
private lemma exists_reachable_shell (G : SimpleGraph ℤᵈ) (hG : G ≤ latticeGraph d) (n : ℕ)
    (y : ℤᵈ) (hy : y ∉ B[n]) (h : G.Reachable 0 y) :
    ∃ z ∈ B[n + 1], z ∉ B[n] ∧ (G ↾ B[n + 1]).Reachable 0 z := by
  have h0 : (0 : ℤᵈ) ∈ B[n] := Fintype.mem_piFinset.2 fun _ ↦ by simp
  have key (a : ℤᵈ) (ha : Relation.ReflTransGen G.Adj 0 a) :
      (a ∈ B[n] ∧ (G ↾ B[n + 1]).Reachable 0 a) ∨
        ∃ z ∈ B[n + 1], z ∉ B[n] ∧ (G ↾ B[n + 1]).Reachable 0 z := by
    induction ha with
    | refl => exact .inl ⟨h0, .refl _⟩
    | @tail b c _ hbc ih =>
      refine ih.elim (fun ⟨hb, hr⟩ ↦ ?_) .inr
      have hc : c ∈ B[n + 1] := by
        obtain ⟨i, hi⟩ := latticeGraph_adj_iff_exists.1 (hG hbc)
        refine Fintype.mem_piFinset.2 fun j ↦ ?_
        have hbj := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hb j)
        have h1 : |c j - b j| ≤ 1 := by
          rcases hi with rfl | rfl <;> rcases eq_or_ne j i with rfl | hj <;> simp [*]
        rw [abs_le] at h1
        rw [Finset.mem_Icc, Nat.cast_succ]
        omega
      have hstep : (G ↾ B[n + 1]).Reachable 0 c :=
        hr.trans (Adj.reachable ⟨hbc, hbc.ne, .inl ⟨box_mono n.le_succ hb, hc⟩⟩)
      by_cases hcn : c ∈ B[n]
      exacts [.inl ⟨hcn, hstep⟩, .inr ⟨c, hc, hcn, hstep⟩]
  rcases key y ((reachable_iff_reflTransGen ..).1 h) with h' | h'
  exacts [absurd h'.1 hy, h']

/-- A subsequential weak limit of the percolations, as a law on the configurations of the bonds. -/
private lemma exists_limit (μ : ℕ → Measure (SimpleGraph ℤᵈ)) [∀ k, IsProbabilityMeasure (μ k)]
    (H : SimpleGraph ℤᵈ → Sym2 ℤᵈ → Bool) (hH : Measurable H) (φ : ℕ → ℕ) :
    ∃ (lam : Measure (Sym2 ℤᵈ → Bool)) (ψ : ℕ → ℕ), IsProbabilityMeasure lam ∧ StrictMono ψ ∧
      ∀ K : Set (Sym2 ℤᵈ → Bool), IsClopen K →
        Tendsto (fun j ↦ (μ (φ (ψ j))).real (H ⁻¹' K)) atTop (𝓝 (lam.real K)) := by
  set P : ℕ → ProbabilityMeasure (Sym2 ℤᵈ → Bool) := fun j ↦
    ⟨(μ (φ j)).map H, inferInstance⟩ with hP
  obtain ⟨lam, -, ψ, hψ, hlim⟩ := isCompact_univ.tendsto_subseq (x := P) fun _ ↦ Set.mem_univ _
  refine ⟨lam, ψ, inferInstance, hψ, fun K hK ↦ ?_⟩
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlim
    (E := K) (by rw [hK.frontier_eq, measure_empty])
  have h' := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h
  refine h'.congr fun j ↦ ?_
  change ((μ (φ (ψ j))).map H).real K = _
  rw [map_measureReal_apply hH hK.isOpen.measurableSet]

/-- The limit is supported on the subgraphs of the lattice. -/
private lemma limit_le (μ : ℕ → Measure (SimpleGraph ℤᵈ)) [∀ k, IsProbabilityMeasure (μ k)]
    (H : SimpleGraph ℤᵈ → Sym2 ℤᵈ → Bool)
    (hgH : ∀ G, g[H G] = G) (hle : ∀ k, ∀ᵐ G ∂μ k, G ≤ latticeGraph d)
    (lam : Measure (Sym2 ℤᵈ → Bool)) [IsFiniteMeasure lam] (k : ℕ → ℕ)
    (hconv : ∀ K : Set (Sym2 ℤᵈ → Bool), IsClopen K →
      Tendsto (fun j ↦ (μ (k j)).real (H ⁻¹' K)) atTop (𝓝 (lam.real K))) :
    ∀ᵐ G ∂lam.map (fun ω ↦ g[ω]), G ≤ latticeGraph d := by
  have key (a b : ℤᵈ) : ∀ᵐ ω ∂lam, (g[ω]).Adj a b → (latticeGraph d).Adj a b := by
    by_cases hab : (latticeGraph d).Adj a b
    · exact .of_forall fun _ _ ↦ hab
    set K : Set (Sym2 ℤᵈ → Bool) := {ω | (g[ω]).Adj a b} with hK
    have hKc : IsClopen K := by
      have : K = (fun ω : Sym2 ℤᵈ → Bool ↦ ω s(a, b)) ⁻¹' {true} ∩ {_ω | a ≠ b} := by
        ext ω
        simp [hK]
      rw [this]
      refine ((isClopen_discrete _).preimage (continuous_apply _)).inter ?_
      by_cases h : a = b
      · simp only [h, ne_eq, not_true_eq_false, Set.ofPred_false, isClopen_empty]
      · simp only [ne_eq, h, not_false_eq_true, Set.ofPred_true, isClopen_univ]
    have h0 : lam.real K = 0 := by
      refine tendsto_nhds_unique (hconv K hKc) (tendsto_const_nhds.congr fun j ↦ ?_)
      refine ((measureReal_eq_zero_iff (measure_ne_top (μ (k j)) _)).2 ?_).symm
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hle (k j)] with G hG hmem
      rw [Set.mem_preimage, hK, Set.mem_ofPred_eq, hgH] at hmem
      exact hab (hG hmem)
    rw [measureReal_eq_zero_iff (measure_ne_top _ _)] at h0
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω h using absurd h hω
  have hall : ∀ᵐ ω ∂lam, g[ω] ≤ latticeGraph d := by
    have := ae_all_iff.2 fun a ↦ ae_all_iff.2 (key a)
    filter_upwards [this] with ω hω a b using hω a b
  refine (ae_map_iff measurable_graph.aemeasurable ?_).2 hall
  have : {G : SimpleGraph ℤᵈ | G ≤ latticeGraph d} =
      ⋂ a, ⋂ b, {G | G.Adj a b → (latticeGraph d).Adj a b} := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h a b ↦ @h a b, fun h a b ↦ h a b⟩
  rw [this]
  exact .iInter fun a ↦ .iInter fun b ↦ measurableSet_setOfPred.2
    ((by fun_prop : Measurable fun G : SimpleGraph ℤᵈ ↦ G.Adj a b).imp measurable_const)

/-- A comparison of laws under a map of graphs passes to the limit, when the map acts
continuously on the bond configurations. -/
private lemma limit_map_le (μ : ℕ → Measure (SimpleGraph ℤᵈ))
    (H : SimpleGraph ℤᵈ → Sym2 ℤᵈ → Bool) (hH : Measurable H)
    (R : SimpleGraph ℤᵈ → SimpleGraph ℤᵈ)
      {T : (Sym2 ℤᵈ → Bool) → Sym2 ℤᵈ → Bool} (hTc : Continuous T)
    (hHT : ∀ G, H (R G) = T (H G)) {C : ℝ} (hC : 0 ≤ C) (k : ℕ → ℕ)
    (hR : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ E : Set (SimpleGraph ℤᵈ), MeasurableSet E →
      (μ (k j)).real (R ⁻¹' E) ≤ C * (μ (k j)).real E + ε)
    (lam : Measure (Sym2 ℤᵈ → Bool)) [IsFiniteMeasure lam]
    (hconv : ∀ K : Set (Sym2 ℤᵈ → Bool), IsClopen K →
      Tendsto (fun j ↦ (μ (k j)).real (H ⁻¹' K)) atTop (𝓝 (lam.real K))) :
    lam.map T ≤ ENNReal.ofReal C • lam := by
  have : IsFiniteMeasure (ENNReal.ofReal C • lam) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  refine measure_le_of_forall_measurableCylinders _ _ fun K hK ↦ ?_
  have hKc := isClopen_of_mem_measurableCylinders hK
  have hle : lam.real (T ⁻¹' K) ≤ C * lam.real K := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    refine le_of_tendsto_of_tendsto (hconv _ (hKc.preimage hTc))
      (((hconv K hKc).const_mul C).add_const ε) ?_
    filter_upwards [hR ε hε] with j hj
    have hpre : H ⁻¹' (T ⁻¹' K) = R ⁻¹' (H ⁻¹' K) := by
      ext G
      simp only [Set.mem_preimage, hHT]
    rw [hpre]
    exact hj _ (hH hKc.isOpen.measurableSet)
  rw [Measure.map_apply hTc.measurable hKc.isOpen.measurableSet, smul_apply, smul_eq_mul,
    ← ofReal_measureReal (μ := lam), ← ofReal_measureReal (μ := lam), ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal hle

/-- The limit is translation invariant. -/
private lemma limit_invariant (μ : ℕ → Measure (SimpleGraph ℤᵈ))
    (H : SimpleGraph ℤᵈ → Sym2 ℤᵈ → Bool)
    (hH : Measurable H)
    (hHG : ∀ (G : SimpleGraph ℤᵈ) e, H G e = true ↔ e ∈ G.edgeSet)
    (hinv : ∀ (a : ℤᵈ) (ε : ℝ), 0 < ε → ∀ᶠ k in atTop, ∀ E : Set (SimpleGraph ℤᵈ), MeasurableSet E →
      |(μ k).real ((fun G ↦ G.comap (· + a)) ⁻¹' E) - (μ k).real E| ≤ ε)
    (lam : Measure (Sym2 ℤᵈ → Bool)) [IsProbabilityMeasure lam] (k : ℕ → ℕ)
    (hk : Tendsto k atTop atTop) (hconv : ∀ K : Set (Sym2 ℤᵈ → Bool), IsClopen K →
      Tendsto (fun j ↦ (μ (k j)).real (H ⁻¹' K)) atTop (𝓝 (lam.real K))) (a : ℤᵈ) :
    MeasurePreserving (fun G : SimpleGraph ℤᵈ ↦ G.comap (· + a)) (lam.map fun ω ↦ g[ω])
      (lam.map fun ω ↦ g[ω]) := by
  have hcomap : Measurable fun G : SimpleGraph ℤᵈ ↦ G.comap (· + a) :=
    SimpleGraph.measurable_iff_adj.2 fun u v ↦ by
      simp only [comap_adj]
      fun_prop
  set T : (Sym2 ℤᵈ → Bool) → Sym2 ℤᵈ → Bool := fun ω e ↦ ω (e.map (· + a)) with hT
  have hTc : Continuous T := continuous_pi fun e ↦ continuous_apply _
  have hgT (ω : Sym2 ℤᵈ → Bool) : g[T ω] = (g[ω]).comap (· + a) := by
    ext x y
    simp [hT]
  have hHT (G : SimpleGraph ℤᵈ) : H (G.comap (· + a)) = T (H G) := by
    funext e
    refine Bool.eq_iff_iff.2 ((hHG _ e).trans (Iff.trans ?_ (hHG G (e.map (· + a))).symm))
    induction e with
    | _ x y => simp
  have hle := limit_map_le μ H hH _ hTc hHT zero_le_one k (fun ε hε ↦ by
    filter_upwards [hk.eventually (hinv a ε hε)] with j hj E hE
    linarith [le_abs_self ((μ (k j)).real ((fun G ↦ G.comap (· + a)) ⁻¹' E) - (μ (k j)).real E),
      hj E hE]) lam hconv
  rw [ENNReal.ofReal_one, one_smul] at hle
  have : IsProbabilityMeasure (lam.map T) := inferInstance
  have hmap : lam.map T = lam := Measure.eq_of_le_of_isProbabilityMeasure hle
  refine ⟨hcomap, ?_⟩
  rw [Measure.map_map hcomap measurable_graph,
    show (fun G : SimpleGraph ℤᵈ ↦ G.comap (· + a)) ∘ (fun ω ↦ g[ω]) = (fun ω ↦ g[ω]) ∘ T from
      funext fun ω ↦ (hgT ω).symm, ← Measure.map_map measurable_graph hTc.measurable, hmap]

/-- The limit is insertion tolerant. -/
private lemma limit_insertion (μ : ℕ → Measure (SimpleGraph ℤᵈ))
    (H : SimpleGraph ℤᵈ → Sym2 ℤᵈ → Bool)
    (hH : Measurable H)
    (hHG : ∀ (G : SimpleGraph ℤᵈ) e, H G e = true ↔ e ∈ G.edgeSet)
    (hins : ∀ S : Finset ℤᵈ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ E : Set (SimpleGraph ℤᵈ),
      MeasurableSet E →
      (μ k).real ((fun G ↦ G ⊔ O[S]) ⁻¹' E) ≤ C * (μ k).real E)
    (lam : Measure (Sym2 ℤᵈ → Bool)) [IsProbabilityMeasure lam] (k : ℕ → ℕ)
    (hk : Tendsto k atTop atTop) (hconv : ∀ K : Set (Sym2 ℤᵈ → Bool), IsClopen K →
      Tendsto (fun j ↦ (μ (k j)).real (H ⁻¹' K)) atTop (𝓝 (lam.real K))) (S : Finset ℤᵈ) :
    (lam.map fun ω ↦ g[ω]).map (fun G ↦ G ⊔ O[S]) ≪ lam.map fun ω ↦ g[ω] := by
  classical
  obtain ⟨C, hC, hev⟩ := hins S
  have hsup : Measurable fun G : SimpleGraph ℤᵈ ↦ G ⊔ O[S] :=
    SimpleGraph.measurable_iff_adj.2 fun u v ↦ by
      simp only [sup_adj]
      exact (by fun_prop : Measurable fun G : SimpleGraph ℤᵈ ↦ G.Adj u v).or measurable_const
  set T : (Sym2 ℤᵈ → Bool) → Sym2 ℤᵈ → Bool :=
    fun ω e ↦ ω e || decide (e ∈ (O[S]).edgeSet) with hT
  have hTc : Continuous T := continuous_pi fun e ↦
    (continuous_of_discreteTopology (f := fun b : Bool ↦ b || decide (e ∈ (O[S]).edgeSet))).comp
      (continuous_apply e)
  have hgT (ω : Sym2 ℤᵈ → Bool) : g[T ω] = g[ω] ⊔ O[S] := by
    have : (T ω) ⁻¹' {true} = ω ⁻¹' {true} ∪ (O[S]).edgeSet := by
      ext e
      simp [hT]
    rw [this, fromEdgeSet_union, fromEdgeSet_edgeSet]
  have hHT (G : SimpleGraph ℤᵈ) : H (G ⊔ O[S]) = T (H G) := funext fun e ↦
    Bool.eq_iff_iff.2 (by simp only [hHG, hT, edgeSet_sup, Set.mem_union, Bool.or_eq_true,
      decide_eq_true_eq])
  have hdom := limit_map_le μ H hH _ hTc hHT hC k (fun ε hε ↦ by
    filter_upwards [hk.eventually hev] with j hj E hE
    exact (hj E hE).trans (le_add_of_nonneg_right hε.le)) lam hconv
  rw [Measure.map_map hsup measurable_graph,
    show (fun G : SimpleGraph ℤᵈ ↦ G ⊔ O[S]) ∘ (fun ω ↦ g[ω]) = (fun ω ↦ g[ω]) ∘ T from
      funext fun ω ↦ (hgT ω).symm, ← Measure.map_map measurable_graph hTc.measurable]
  refine Measure.absolutelyContinuous_of_le_smul (c := ENNReal.ofReal C) ?_
  rw [← Measure.map_smul]
  · exact Measure.map_mono hdom measurable_graph
  · exact measurable_graph.aemeasurable

/-- The averaged connection probabilities of the limit are small. -/
private lemma limit_decay (μ : ℕ → Measure (SimpleGraph ℤᵈ)) [∀ k, IsProbabilityMeasure (μ k)]
    (H : SimpleGraph ℤᵈ → Sym2 ℤᵈ → Bool) (hgH : ∀ G, g[H G] = G)
    (hdecay : ∀ ε : ℝ, 0 < ε → ∃ Q : Finset ℤᵈ, Q.Nonempty ∧ ∀ᶠ k in atTop,
      ∑ x ∈ Q, ∑ y ∈ Q, (μ k).real {G | G.Reachable x y} ≤ ε * #Q ^ 2)
    (lam : Measure (Sym2 ℤᵈ → Bool)) [IsProbabilityMeasure lam] (k : ℕ → ℕ)
    (hk : Tendsto k atTop atTop) (hconv : ∀ K : Set (Sym2 ℤᵈ → Bool), IsClopen K →
      Tendsto (fun j ↦ (μ (k j)).real (H ⁻¹' K)) atTop (𝓝 (lam.real K)))
    (ε : ℝ) (hε : 0 < ε) : ∃ Q : Finset ℤᵈ, Q.Nonempty ∧
      ∑ x ∈ Q, ∑ y ∈ Q, (lam.map fun ω ↦ g[ω]).real {G | G.Reachable x y} ≤ ε * #Q ^ 2 := by
  obtain ⟨Q, hQ, hev⟩ := hdecay ε hε
  refine ⟨Q, hQ, ?_⟩
  set ν : Measure (SimpleGraph ℤᵈ) := lam.map fun ω ↦ g[ω] with hν
  have : IsProbabilityMeasure ν :=
    inferInstance
  have hlim (x y : ℤᵈ) : Tendsto (fun n : ℕ ↦ ν.real {G | (G ↾ B[n]).Reachable x y}) atTop
      (𝓝 (ν.real {G | G.Reachable x y})) := by
    have hmono : Monotone fun n : ℕ ↦ {G : SimpleGraph ℤᵈ | (G ↾ B[n]).Reachable x y} :=
      fun m n h G hr ↦ hr.mono (restrict_box_mono G h)
    have hU : ⋃ n : ℕ, {G : SimpleGraph ℤᵈ | (G ↾ B[n]).Reachable x y} =
        {G | G.Reachable x y} := by
      ext G
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      exact (reachable_iff_exists_box G x y).symm
    have h := tendsto_measure_iUnion_atTop (μ := ν) hmono
    rw [hU] at h
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h
  refine le_of_tendsto' (tendsto_finsetSum Q fun x _ ↦ tendsto_finsetSum Q fun y _ ↦ hlim x y)
    fun n ↦ ?_
  have hKc (x y : ℤᵈ) : IsClopen {ω : Sym2 ℤᵈ → Bool | (g[ω] ↾ B[n]).Reachable x y} :=
    isClopen_of_mem_measurableCylinders (connect_mem_measurableCylinders _ _ _)
  have heq (x y : ℤᵈ) : ν.real {G | (G ↾ B[n]).Reachable x y} =
      lam.real {ω | (g[ω] ↾ B[n]).Reachable x y} :=
    map_measureReal_apply measurable_graph (measurable_connect _ _ _)
  simp only [heq]
  refine le_of_tendsto (tendsto_finsetSum Q fun x _ ↦ tendsto_finsetSum Q fun y _ ↦
    hconv _ (hKc x y)) ?_
  filter_upwards [hk.eventually hev] with j hj
  refine le_trans (sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ measureReal_mono fun G hG ↦ ?_) hj
  rw [Set.mem_preimage, Set.mem_ofPred_eq, hgH] at hG
  exact hG.mono inf_le_left

/-- A percolation on the lattice without infinite cluster at the origin does not reach far. -/
private lemma exists_measure_outside_lt (ν : Measure (SimpleGraph ℤᵈ)) [IsProbabilityMeasure ν]
    (h0 : ν {G | {y | G.Reachable 0 y}.Infinite} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ν.real {G | ∃ y ∉ B[n], G.Reachable 0 y} < ε := by
  set E : ℕ → Set (SimpleGraph ℤᵈ) := fun n ↦ {G | ∃ y ∉ B[n], G.Reachable 0 y} with hE
  have hmeas (n : ℕ) : MeasurableSet (E n) := by
    have : E n = ⋃ y ∈ {y : ℤᵈ | y ∉ B[n]}, {G | G.Reachable 0 y} := by
      ext G
      simp [hE]
    rw [this]
    exact .biUnion (Set.to_countable _) fun y _ ↦ measurableSet_setOf_reachable _ _
  have hanti : Antitone E := fun m n h G ⟨y, hy, hr⟩ ↦ ⟨y, fun h' ↦ hy (box_mono h h'), hr⟩
  have hsub : ⋂ n, E n ⊆ {G | {y | G.Reachable 0 y}.Infinite} := fun G hG hfin ↦ by
    set m : ℕ := hfin.toFinset.sup fun y ↦ univ.sup fun i ↦ (y i).natAbs with hm
    obtain ⟨y, hy, hr⟩ := Set.mem_iInter.1 hG m
    refine hy (Fintype.mem_piFinset.2 fun i ↦ Finset.mem_Icc.2 (abs_le.1 ?_))
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (le_sup (f := fun i ↦ (y i).natAbs) (mem_univ i)).trans
      (le_sup (f := fun y : ℤᵈ ↦ univ.sup fun i ↦ (y i).natAbs) (hfin.mem_toFinset.2 hr))
  have hlim := tendsto_measure_iInter_atTop (μ := ν) (fun n ↦ (hmeas n).nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  rw [measure_mono_null hsub h0] at hlim
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  exact (h.eventually (gt_mem_nhds (by simpa using hε))).exists

/-- If the limit connects the origin to the outside of a box with small probability, then the
percolations eventually connect the origin to the boundary of the next box with small
probability. -/
private lemma eventually_shell_lt (μ : ℕ → Measure (SimpleGraph ℤᵈ))
    (H : SimpleGraph ℤᵈ → Sym2 ℤᵈ → Bool)
    (hgH : ∀ G, g[H G] = G) (lam : Measure (Sym2 ℤᵈ → Bool)) [IsFiniteMeasure lam] (k : ℕ → ℕ)
    (hconv : ∀ K : Set (Sym2 ℤᵈ → Bool), IsClopen K →
      Tendsto (fun j ↦ (μ (k j)).real (H ⁻¹' K)) atTop (𝓝 (lam.real K))) (n : ℕ) {ε : ℝ}
    (h : (lam.map fun ω ↦ g[ω]).real {G | ∃ y ∉ B[n], G.Reachable 0 y} < ε) :
    ∀ᶠ j in atTop, (μ (k j)).real
      {G | ∃ z ∈ B[n + 1], z ∉ B[n] ∧ (G ↾ B[n + 1]).Reachable 0 z} < ε := by
  set F : Set (SimpleGraph ℤᵈ) :=
    {G | ∃ z ∈ B[n + 1], z ∉ B[n] ∧ (G ↾ B[n + 1]).Reachable 0 z} with hF
  set K : Set (Sym2 ℤᵈ → Bool) := (fun ω ↦ g[ω]) ⁻¹' F with hK
  have hKc : IsClopen K := by
    have : K = ⋃ z ∈ B[n + 1].filter (· ∉ B[n]),
        {ω | (g[ω] ↾ B[n + 1]).Reachable 0 z} := by
      ext ω
      simp [hK, hF, and_assoc]
    rw [this]
    exact isClopen_biUnion_finset fun z _ ↦
      isClopen_of_mem_measurableCylinders (connect_mem_measurableCylinders _ _ _)
  have hFm : MeasurableSet F := by
    have : F = ⋃ z ∈ B[n + 1].filter (· ∉ B[n]), {G | (G ↾ B[n + 1]).Reachable 0 z} := by
      ext G
      simp [hF, and_assoc]
    rw [this]
    exact .biUnion (Set.to_countable _) fun z _ ↦ measurable_connect _ _ _
  have hlt : lam.real K < ε := by
    have : lam.real K = (lam.map fun ω ↦ g[ω]).real F :=
      (map_measureReal_apply measurable_graph hFm).symm
    rw [this]
    refine (measureReal_mono (s₂ := {G | ∃ y ∉ B[n], G.Reachable 0 y}) ?_).trans_lt h
    rintro G ⟨z, _, hz, hr⟩
    exact ⟨z, hz, hr.mono inf_le_left⟩
  have hHK : H ⁻¹' K = F := by
    ext G
    simp only [hK, Set.mem_preimage, hgH]
  simpa only [hHK] using (hconv K hKc).eventually (gt_mem_nhds hlt)

/-- **No percolation from vanishing average connections.** Let `μ k` be bond percolations on
`ℤ ^ d` which are insertion tolerant uniformly in `k`, asymptotically translation invariant, and
whose connection probabilities, averaged over pairs of sites of suitable finite sets, are
eventually arbitrarily small. Then the probability that the origin is connected to the outside of
a large box is eventually arbitrarily small. -/
theorem eventually_real_reachable_outside_le (μ : ℕ → Measure (SimpleGraph ℤᵈ))
    [∀ k, IsProbabilityMeasure (μ k)] (hle : ∀ k, ∀ᵐ G ∂μ k, G ≤ latticeGraph d)
    (hins : ∀ S : Finset ℤᵈ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ E : Set (SimpleGraph ℤᵈ),
      MeasurableSet E →
      (μ k).real ((fun G ↦ G ⊔ O[S]) ⁻¹' E) ≤ C * (μ k).real E)
    (hinv : ∀ (a : ℤᵈ) (ε : ℝ), 0 < ε → ∀ᶠ k in atTop, ∀ E : Set (SimpleGraph ℤᵈ), MeasurableSet E →
      |(μ k).real ((fun G ↦ G.comap (· + a)) ⁻¹' E) - (μ k).real E| ≤ ε)
    (hdecay : ∀ ε : ℝ, 0 < ε → ∃ Q : Finset ℤᵈ, Q.Nonempty ∧ ∀ᶠ k in atTop,
      ∑ x ∈ Q, ∑ y ∈ Q, (μ k).real {G | G.Reachable x y} ≤ ε * #Q ^ 2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∀ᶠ k in atTop, (μ k).real {G | ∃ y ∉ B[n], G.Reachable 0 y} ≤ ε := by
  classical
  by_contra! hcon
  obtain ⟨φ, hφ, hφE⟩ := extraction_forall_of_frequently hcon
  set H : SimpleGraph ℤᵈ → Sym2 ℤᵈ → Bool := fun G e ↦ decide (e ∈ G.edgeSet) with hHdef
  have hH : Measurable H := by
    refine measurable_pi_iff.2 fun e ↦ ?_
    induction e with
    | _ a b =>
      exact (Measurable.of_discrete (f := fun p : Prop ↦ decide p)).comp
        (by fun_prop : Measurable fun G : SimpleGraph ℤᵈ ↦ G.Adj a b)
  have hHG (G : SimpleGraph ℤᵈ) (e : Sym2 ℤᵈ) : H G e = true ↔ e ∈ G.edgeSet := by
    simp only [hHdef, decide_eq_true_eq]
  have hgH (G : SimpleGraph ℤᵈ) : g[H G] = G := by
    have : (H G) ⁻¹' {true} = G.edgeSet := Set.ext fun e ↦ by simp [hHdef]
    rw [this, fromEdgeSet_edgeSet]
  obtain ⟨lam, ψ, hlam, hψ, hconv⟩ := exists_limit μ H hH φ
  have hk : Tendsto (fun j ↦ φ (ψ j)) atTop atTop := (hφ.comp hψ).tendsto_atTop
  set ν : Measure (SimpleGraph ℤᵈ) := lam.map fun ω ↦ g[ω] with hν
  have : IsProbabilityMeasure ν :=
    inferInstance
  have h0 := measure_infinite_eq_zero ν (limit_invariant μ H hH hHG hinv lam _ hk hconv)
    (measure_three_infinite_clusters_eq_zero ν (limit_le μ H hgH hle lam _ hconv)
      (limit_invariant μ H hH hHG hinv lam _ hk hconv)
      (limit_insertion μ H hH hHG hins lam _ hk hconv))
    (fun x ↦ ?_) (fun x y ↦ measurableSet_setOf_reachable x y)
    (limit_decay μ H hgH hdecay lam _ hk hconv)
  swap
  · have := measurableSet_setOf_supp_infinite (V := ℤᵈ) x
    simp only [ConnectedComponent.supp] at this
    simpa only [ConnectedComponent.eq, reachable_comm] using this
  obtain ⟨n, hn⟩ := exists_measure_outside_lt ν h0 hε
  have hev := eventually_shell_lt μ H hgH lam _ hconv n hn
  obtain ⟨j, hj, hjn⟩ := (hev.and (eventually_ge_atTop n)).exists
  refine absurd hj (not_lt.2 ?_)
  refine (hφE (ψ j)).le.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
  filter_upwards [hle (φ (ψ j))] with G hG
  rintro ⟨y, hy, hr⟩
  exact exists_reachable_shell G hG n y
    (fun h ↦ hy (box_mono (hjn.trans (hψ.id_le j)) h)) hr

end TauCeti
