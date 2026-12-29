/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingCriticalBeta
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingUniqueness
public import LeanMachineLearning.ForMathlib.Probability.RandomCluster.Ising

/-!
# The Ising critical point is the random-cluster critical point

In a finite volume `Δ ⊆ ℤ^d` with wired boundary the random-cluster model has the bonds of `ℤ^d`
with an end in `Δ`, open with weight `p`; the ends outside `Δ` are identified to one vertex, the
ghost. The probability that the origin is connected to the outside of `Δ` is the magnetization of
the Ising model with plus boundary at inverse temperature `β`, where `p = 1 - exp (-2 β)`. Its
limit `θ (p)` over the volumes is the wired
percolation density, and `p_c = sup {p | θ (p) = 0}` satisfies `β_c = -log (1 - p_c) / 2`.

## Main results

* `TauCeti.integral_spin_gibbsDistribution_eq_wiredConnectionProb`: Edwards-Sokal in a volume.
* `TauCeti.IsPlusState.tendsto_wiredConnectionProb`: the limit over the volumes is the
  magnetization of the plus state.
* `TauCeti.isingCriticalBeta_eq_neg_log_one_sub_randomClusterCriticalPoint`: the two critical
  points agree for `d ≥ 2`.

## References

* C. M. Fortuin, P. W. Kasteleyn, *On the random-cluster model. I*, Physica 57 (1972), 536-564.
* M. Aizenman, J. T. Chayes, L. Chayes, C. M. Newman, *Discontinuity of the magnetization in
  one-dimensional `1/|x-y|²` Ising and Potts models*, J. Stat. Phys. 50 (1988), 1-40.
* G. Grimmett, *The Random-Cluster Model*, Springer (2006), Chapters 4 and 5.
* H. Duminil-Copin, *Lectures on the Ising and Potts models on the hypercubic lattice* (2017).

Atlas states the identity of the critical points as `isingBetaC_eq_fkPc_of_two_le`; the proof here
is independent of it.
-/

public section

open Finset Filter MeasureTheory Real SimpleGraph TauCeti
open scoped Topology

namespace TauCeti

variable {d : ℕ} {β : ℝ}

/-- The nearest-neighbour graph induced on a finite volume. -/
local notation "𝔾[" Δ "]" =>
  (SimpleGraph.comap (Subtype.val : ↥Δ → Site d) (latticeGraph d))

/-- The number of neighbours of `v` outside `Δ`. -/
local notation "∂#[" Δ ", " v "]" =>
  (Finset.card (SimpleGraph.neighborFinset (latticeGraph d) v \ Δ))

/-- The bonds of `ℤ^d` with an end in `Δ`. -/
def wiredBonds (Δ : Finset (Site d)) : Finset (Sym2 (Site d)) :=
  Δ.biUnion fun v ↦ (latticeGraph d).incidenceFinset v

theorem mem_wiredBonds {Δ : Finset (Site d)} {e : Sym2 (Site d)} :
    e ∈ wiredBonds Δ ↔ e ∈ (latticeGraph d).edgeSet ∧ ∃ v ∈ Δ, v ∈ e := by
  simp only [wiredBonds, mem_biUnion, mem_incidenceFinset, incidenceSet, Set.mem_ofPred_eq]
  exact ⟨fun ⟨v, hv, he, hve⟩ ↦ ⟨he, v, hv, hve⟩, fun ⟨he, v, hv, hve⟩ ↦ ⟨v, hv, he, hve⟩⟩

/-- A site as a vertex of the volume `Δ` with wired boundary: itself, or the ghost. -/
def wiredVertex (Δ : Finset (Site d)) (v : Site d) : Option Δ :=
  if h : v ∈ Δ then some ⟨v, h⟩ else none

theorem wiredVertex_of_mem {Δ : Finset (Site d)} {v : Site d} (h : v ∈ Δ) :
    wiredVertex Δ v = some ⟨v, h⟩ :=
  dite_eq_left h

theorem wiredVertex_of_notMem {Δ : Finset (Site d)} {v : Site d} (h : v ∉ Δ) :
    wiredVertex Δ v = none :=
  dite_eq_right h

/-- The bonds of the volume `Δ` with wired boundary. -/
local notation "E[" Δ "]" =>
  (fun e : ↥(wiredBonds Δ) ↦ Sym2.map (wiredVertex Δ) (Subtype.val e))

/-- The open bonds of `ℤ^d` given by a set of open bonds of a volume. -/
local notation "ω[" A "]" => (Finset.map (Function.Embedding.subtype _) A)

open scoped Classical in
/-- The mean of a function of the open bonds under the random-cluster model with cluster weight
`q` and bond weight `p` in the volume `Δ` with wired boundary. -/
noncomputable def wiredMean (q p : ℝ) (Δ : Finset (Site d))
    (f : Finset (Sym2 (Site d)) → ℝ) : ℝ :=
  (∑ A, RandomCluster.weight E[Δ] (fun _ ↦ p) q A * f ω[A]) /
    ∑ A, RandomCluster.weight E[Δ] (fun _ ↦ p) q A

open scoped Classical in
theorem wiredMean_def (q p : ℝ) (Δ : Finset (Site d)) (f : Finset (Sym2 (Site d)) → ℝ) :
    wiredMean q p Δ f =
      (∑ A, RandomCluster.weight (fun e : wiredBonds Δ ↦ e.val.map (wiredVertex Δ))
          (fun _ ↦ p) q A * f (A.map (Function.Embedding.subtype _))) /
        ∑ A, RandomCluster.weight (fun e : wiredBonds Δ ↦ e.val.map (wiredVertex Δ))
          (fun _ ↦ p) q A :=
  (rfl)

/-- The open bonds `ω` connect `x` to the outside of `Λ`. -/
def ConnectedOutside (Λ : Finset (Site d)) (x : Site d) (ω : Set (Sym2 (Site d))) : Prop :=
  ∃ y ∉ Λ, (SimpleGraph.fromEdgeSet ω).Reachable x y

theorem connectedOutside_def {Λ : Finset (Site d)} {x : Site d} {ω : Set (Sym2 (Site d))} :
    ConnectedOutside Λ x ω ↔ ∃ y ∉ Λ, (SimpleGraph.fromEdgeSet ω).Reachable x y :=
  Iff.rfl

open scoped Classical in
/-- The probability that `x` is connected to the boundary in the volume `Δ` with wired
boundary. -/
noncomputable def wiredConnectionProb (p : ℝ) (Δ : Finset (Site d)) (x : Site d) : ℝ :=
  wiredMean 2 p Δ fun ω ↦ if ConnectedOutside Δ x ω then 1 else 0

open scoped Classical in
theorem wiredConnectionProb_def (p : ℝ) (Δ : Finset (Site d)) (x : Site d) :
    wiredConnectionProb p Δ x =
      wiredMean 2 p Δ fun ω ↦ if ConnectedOutside Δ x ω then 1 else 0 :=
  (rfl)

private lemma adj_of_mem_openBonds {Δ : Finset (Site d)} {A : Finset (wiredBonds Δ)} {a b : Site d}
    (h : s(a, b) ∈ ω[A]) : (latticeGraph d).Adj a b := by
  obtain ⟨e, -, he⟩ := mem_map.1 h
  rw [← mem_edgeSet, ← he]
  exact (mem_wiredBonds.1 e.property).1

private lemma connectedOutside_of_reachable {Δ : Finset (Site d)} (A : Finset (wiredBonds Δ))
    (x : Site d)
    (h : (SimpleGraph.fromEdgeSet (E[Δ] '' SetLike.coe A)).Reachable (wiredVertex Δ x) none) :
    ConnectedOutside Δ x ω[A] := by
  have key : ∀ u, (SimpleGraph.fromEdgeSet (E[Δ] '' SetLike.coe A)).Reachable u none →
      ∀ a, wiredVertex Δ a = u → ConnectedOutside Δ a ω[A] := by
    intro u hu
    rw [reachable_iff_reflTransGen] at hu
    induction hu using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro a ha
      refine ⟨a, fun h ↦ ?_, .refl a⟩
      rw [wiredVertex_of_mem h] at ha
      exact Option.some_ne_none _ ha
    | @head u v hadj _ ih =>
      intro a ha
      by_cases haΔ : a ∈ Δ
      swap
      · exact ⟨a, haΔ, .refl a⟩
      obtain ⟨⟨e, he, heq⟩, huv⟩ := (fromEdgeSet_adj _).1 hadj
      obtain ⟨b, c, hbc⟩ : ∃ b c, e.val = s(b, c) := Sym2.ind (fun b c ↦ ⟨b, c, rfl⟩) e.val
      change Sym2.map (wiredVertex Δ) e.val = s(u, v) at heq
      rw [hbc, Sym2.map_mk] at heq
      have heω : s(b, c) ∈ ω[A] := mem_map.2 ⟨e, he, hbc⟩
      -- orient the bond so that its first end is the vertex `u`
      obtain ⟨b, c, hω, hb, hc⟩ : ∃ b c, s(b, c) ∈ ω[A] ∧ wiredVertex Δ b = u ∧
          wiredVertex Δ c = v := by
        rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨b, c, heω, h1, h2⟩
        · exact ⟨c, b, Sym2.eq_swap ▸ heω, h2, h1⟩
      have hab : a = b := by
        rw [← hb, wiredVertex_of_mem haΔ] at ha
        unfold wiredVertex at ha
        split_ifs at ha
        exact congrArg Subtype.val (Option.some.inj ha)
      subst hab
      obtain ⟨y, hy, hreach⟩ := ih c hc
      have hne := (adj_of_mem_openBonds hω).ne
      exact ⟨y, hy, (Adj.reachable ((fromEdgeSet_adj _).2 ⟨hω, hne⟩)).trans hreach⟩
  exact key _ h x rfl

private lemma reachable_of_connectedOutside {Δ : Finset (Site d)} (A : Finset (wiredBonds Δ))
    (x : Site d) (h : ConnectedOutside Δ x ω[A]) :
    (SimpleGraph.fromEdgeSet (E[Δ] '' SetLike.coe A)).Reachable (wiredVertex Δ x) none := by
  obtain ⟨y, hy, hxy⟩ := h
  rw [reachable_iff_reflTransGen] at hxy
  induction hxy using Relation.ReflTransGen.head_induction_on with
  | refl => rw [wiredVertex_of_notMem hy]
  | @head a b hadj _ ih =>
    refine Reachable.trans ?_ ih
    obtain ⟨hω, -⟩ := (fromEdgeSet_adj _).1 hadj
    obtain ⟨e, he, heq⟩ := mem_map.1 hω
    by_cases h : wiredVertex Δ a = wiredVertex Δ b
    · rw [h]
    refine Adj.reachable ((fromEdgeSet_adj _).2 ⟨⟨e, he, ?_⟩, h⟩)
    change Sym2.map (wiredVertex Δ) e.val = _
    rw [show e.val = s(a, b) from heq, Sym2.map_mk]

/-- A connection to the ghost in the wired volume is a connection to the outside of the volume. -/
theorem reachable_wiredVertex_none_iff {Δ : Finset (Site d)} (A : Finset (wiredBonds Δ))
    (x : Site d) :
    (SimpleGraph.fromEdgeSet (E[Δ] '' SetLike.coe A)).Reachable (wiredVertex Δ x) none ↔
      ConnectedOutside Δ x ω[A] :=
  ⟨connectedOutside_of_reachable A x, reachable_of_connectedOutside A x⟩

/-- The bonds inside `Δ`. -/
local notation "I[" Δ "]" => (Finset.image (Sym2.map Subtype.val) (SimpleGraph.edgeFinset 𝔾[Δ]))

/-- The bonds leaving `Δ`, as pairs of a site of `Δ` and a neighbour outside. -/
local notation "L[" Δ "]" =>
  (Finset.sigma Δ fun v ↦ SimpleGraph.neighborFinset (latticeGraph d) v \ Δ)

private lemma mem_leavingBonds {Δ : Finset (Site d)} {q : Σ _ : Site d, Site d} (hq : q ∈ L[Δ]) :
    q.fst ∈ Δ ∧ (latticeGraph d).Adj q.fst q.snd ∧ q.snd ∉ Δ := by
  have h := mem_sdiff.1 (mem_sigma.1 hq).2
  exact ⟨(mem_sigma.1 hq).1, (SimpleGraph.mem_neighborFinset _ _ _).1 h.1, h.2⟩

private lemma mem_innerBonds {Δ : Finset (Site d)} {e : Sym2 (Site d)} :
    e ∈ I[Δ] ↔ e ∈ (latticeGraph d).edgeSet ∧ ∀ v ∈ e, v ∈ Δ := by
  classical
  induction e using Sym2.ind with
  | _ a b =>
    simp only [mem_image, mem_edgeFinset, mem_edgeSet, Sym2.mem_iff, forall_eq_or_imp,
      forall_eq]
    constructor
    · rintro ⟨e, he, heq⟩
      induction e using Sym2.ind with
      | _ u v =>
        rw [mem_edgeSet, comap_adj] at he
        rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨he, u.property, v.property⟩, ⟨he.symm, v.property, u.property⟩]
    · exact fun ⟨h, ha, hb⟩ ↦ ⟨s(⟨a, ha⟩, ⟨b, hb⟩), h, rfl⟩

private lemma wiredBonds_eq_union (Δ : Finset (Site d)) :
    wiredBonds Δ = I[Δ] ∪ L[Δ].image fun q ↦ s(q.fst, q.snd) := by
  classical
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    rw [mem_union, mem_innerBonds]
    simp only [mem_wiredBonds, mem_image, mem_edgeSet, Sym2.mem_iff, forall_eq_or_imp,
      forall_eq]
    constructor
    · rintro ⟨hab, v, hv, rfl | rfl⟩
      · by_cases hb : b ∈ Δ
        · exact .inl ⟨hab, hv, hb⟩
        exact .inr ⟨⟨v, b⟩, mem_sigma.2
          ⟨hv, mem_sdiff.2 ⟨(SimpleGraph.mem_neighborFinset _ _ _).2 hab, hb⟩⟩, rfl⟩
      by_cases ha : a ∈ Δ
      · exact .inl ⟨hab, ha, hv⟩
      exact .inr ⟨⟨v, a⟩, mem_sigma.2
          ⟨hv, mem_sdiff.2 ⟨(SimpleGraph.mem_neighborFinset _ _ _).2 hab.symm, ha⟩⟩, Sym2.eq_swap⟩
    · rintro (⟨hab, ha, -⟩ | ⟨q, hq, heq⟩)
      · exact ⟨hab, a, ha, .inl rfl⟩
      obtain ⟨h1, h2, -⟩ := mem_leavingBonds hq
      refine ⟨?_, q.1, h1, Sym2.mem_iff.1 (heq ▸ Sym2.mem_mk_left _ _)⟩
      rw [← mem_edgeSet, ← heq, mem_edgeSet]
      exact h2

/-- The Ising energy of the bonds with an end in `Δ`, with plus spins outside, is that of the
graph on `Δ` with a boundary field. -/
theorem sum_wiredBonds_eq_isingEnergy (β : ℝ) {Δ : Finset (Site d)} (σ : Δ → ℤˣ) :
    ∑ e : wiredBonds Δ, β *
        (Sym2.map (fun o ↦ ((Option.elim o (1 : ℤˣ) σ : ℤˣ) : ℝ)) (E[Δ] e)).mul =
      (𝔾[Δ]).isingEnergy (fun v ↦ 0 + β * ∂#[Δ, v.val]) (fun _ ↦ β) σ := by
  classical
  set s : Site d → ℝ := fun v ↦ ((Option.elim (wiredVertex Δ v) (1 : ℤˣ) σ : ℤˣ) : ℝ) with hs
  have hin (v : Δ) : s v = σ v := by
    simp only [hs, wiredVertex_of_mem v.property, Option.elim_some, Subtype.coe_eta]
  have hout {v : Site d} (hv : v ∉ Δ) : s v = 1 := by simp [hs, wiredVertex_of_notMem hv]
  have hinj : Set.InjOn (fun q : Σ _ : Site d, Site d ↦ s(q.1, q.2)) L[Δ] := by
    rintro ⟨a, b⟩ hq ⟨a', b'⟩ hq' h
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    exact absurd (mem_leavingBonds hq).1 (mem_leavingBonds hq').2.2
  have hdisj : Disjoint I[Δ] (L[Δ].image fun q ↦ s(q.1, q.2)) := by
    refine disjoint_left.2 fun e he he' ↦ ?_
    obtain ⟨q, hq, rfl⟩ := mem_image.1 he'
    exact (mem_leavingBonds hq).2.2 ((mem_innerBonds.1 he).2 _ (Sym2.mem_mk_right _ _))
  have hsum : ∑ e : wiredBonds Δ, β *
      (Sym2.map (fun o ↦ ((Option.elim o (1 : ℤˣ) σ : ℤˣ) : ℝ)) (E[Δ] e)).mul =
        ∑ e ∈ wiredBonds Δ, β * (e.map s).mul := by
    rw [← sum_coe_sort (wiredBonds Δ) fun e ↦ β * (e.map s).mul]
    exact sum_congr rfl fun e _ ↦ by rw [Sym2.map_map]; rfl
  have hinner : ∑ e ∈ I[Δ], β * (e.map s).mul =
      ∑ e ∈ (𝔾[Δ]).edgeFinset, β * (e.map fun v ↦ (σ v : ℝ)).mul := by
    rw [sum_image (Sym2.map.injective Subtype.val_injective).injOn]
    refine sum_congr rfl fun e _ ↦ ?_
    rw [Sym2.map_map, show s ∘ Subtype.val = fun v ↦ (σ v : ℝ) from funext hin]
  have hbdry : ∑ e ∈ L[Δ].image (fun q ↦ s(q.1, q.2)), β * (e.map s).mul =
      ∑ v : Δ, (0 + β * ∂#[Δ, v.val]) * (σ v : ℝ) := by
    rw [sum_image hinj, sum_sigma, ← sum_coe_sort Δ]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [sum_congr rfl (g := fun _ ↦ β * (σ v : ℝ)), sum_const, nsmul_eq_mul]
    · ring
    intro w hw
    rw [Sym2.map_mk, Sym2.mul_mk, hin, hout (mem_sdiff.1 hw).2, mul_one]
  rw [hsum, wiredBonds_eq_union, sum_union hdisj, hinner, hbdry, isingEnergy_apply, add_comm]

/-- **Edwards-Sokal with wired boundary**: the magnetization with plus boundary is the probability
of a connection to the boundary. -/
theorem integral_spin_gibbsDistribution_eq_wiredConnectionProb (β : ℝ) {Δ : Finset (Site d)}
    {x : Site d} (hx : x ∈ Δ) :
    ∫ ω, spin ω x ∂(isingPotential d β 0).gibbsDistribution Δ ⊥ =
      wiredConnectionProb (1 - exp (-2 * β)) Δ x := by
  classical
  have hspin (σ : Δ → ℤˣ) :
      spin (Function.updateFinset ⊥ Δ fun v ↦ decide (σ v = -1)) x = (σ ⟨x, hx⟩ : ℤ) := by
    rw [spin_def, Function.updateFinset_def]
    beta_reduce
    rw [dite_eq_left hx]
    rcases Int.units_eq_one_or (σ ⟨x, hx⟩) with h | h <;>
      simp [h, show (1 : ℤˣ) ≠ -1 by decide]
  rw [integral_gibbsDistribution_isingPotential_bot]
  have hH := funext fun σ : Δ → ℤˣ ↦ sum_wiredBonds_eq_isingEnergy (d := d) β σ
  simp only [hspin]
  rw [← hH]
  rw [RandomCluster.integral_spin_tilted_bonds E[Δ] (fun _ ↦ β) ⟨x, hx⟩, wiredConnectionProb,
    wiredMean, ← wiredVertex_of_mem hx, sum_filter]
  congr 1
  refine sum_congr rfl fun A _ ↦ ?_
  simp only [reachable_wiredVertex_none_iff, mul_ite, mul_one, mul_zero]

/-- **The limit of the wired connection probabilities is the magnetization** of the plus state. -/
theorem IsPlusState.tendsto_wiredConnectionProb {μ : Measure (IsingConfig d)}
    (hμ : IsPlusState d β 0 μ) (x : Site d) :
    Tendsto (fun Δ : Finset (Site d) ↦ wiredConnectionProb (1 - exp (-2 * β)) Δ x) atTop
      (𝓝 (∫ ω, spin ω.val x ∂μ)) := by
  refine tendsto_of_seq_tendsto fun Δ hΔ ↦ (hμ.tendsto_integral_spin hΔ x).congr' ?_
  filter_upwards [hΔ.eventually_ge_atTop {x}] with n hn
  exact integral_spin_gibbsDistribution_eq_wiredConnectionProb β (singleton_subset_iff.1 hn)

/-- The wired percolation density: the limit of the probabilities that the origin is connected to
the boundary. -/
noncomputable def wiredPercolationDensity (d : ℕ) (p : ℝ) : ℝ :=
  limUnder atTop fun Δ : Finset (Site d) ↦ wiredConnectionProb p Δ 0

theorem wiredPercolationDensity_def (d : ℕ) (p : ℝ) : wiredPercolationDensity d p =
    limUnder atTop fun Δ : Finset (Site d) ↦ wiredConnectionProb p Δ 0 :=
  (rfl)

/-- The critical point of the random-cluster model with two colours on `ℤ^d`. -/
noncomputable def randomClusterCriticalPoint (d : ℕ) : ℝ :=
  sSup {p ∈ Set.Ico 0 1 | wiredPercolationDensity d p = 0}

/-- At zero field there is one Gibbs measure if and only if the wired measure does not
percolate. -/
theorem existsUnique_isIsingGibbs_iff_wiredPercolationDensity_eq_zero (hβ : 0 ≤ β) :
    (∃! ν, IsIsingGibbs d β 0 ν) ↔ wiredPercolationDensity d (1 - exp (-2 * β)) = 0 := by
  obtain ⟨μ, hμ, -⟩ := exists_isPlusState (d := d) hβ 0
  rw [existsUnique_isIsingGibbs_iff_integral_spin_eq_zero hβ hμ, wiredPercolationDensity,
    (hμ.tendsto_wiredConnectionProb 0).limUnder_eq]

/-- **The critical point of the Ising model is that of the random-cluster model**:
`β_c = -log (1 - p_c) / 2` for `d ≥ 2`. -/
theorem isingCriticalBeta_eq_neg_log_one_sub_randomClusterCriticalPoint (hd : 2 ≤ d) :
    isingCriticalBeta d = ENNReal.ofReal (-log (1 - randomClusterCriticalPoint d) / 2) := by
  set U : Set ℝ := {β | 0 ≤ β ∧ ∃! ν, IsIsingGibbs d β 0 ν} with hU
  set f : ℝ → ℝ := fun β ↦ 1 - exp (-2 * β) with hf
  have hfm : Monotone f := fun a b hab ↦ by
    simp only [hf]
    gcongr 1 - exp ?_
    linarith
  have htop := (isingCriticalBeta_lt_top (d := d) hd).ne
  have hle {β : ℝ} (hβ : β ∈ U) : ENNReal.ofReal β ≤ isingCriticalBeta d := by
    rw [isingCriticalBeta_def]
    exact le_iSup_of_le β (le_iSup₂_of_le hβ.1 hβ.2 le_rfl)
  have hbdd : BddAbove U := ⟨(isingCriticalBeta d).toReal,
    fun β hβ ↦ (ENNReal.ofReal_le_iff_le_toReal htop).1 (hle hβ)⟩
  have hne : U.Nonempty := ⟨0, le_rfl, existsUnique_isIsingGibbs_of_lt_criticalBeta le_rfl
    (by rw [ENNReal.ofReal_zero]; exact isingCriticalBeta_pos d)⟩
  have hsup : isingCriticalBeta d = ENNReal.ofReal (sSup U) := by
    refine le_antisymm ?_ ?_
    · refine (isingCriticalBeta_le_iff).2 fun β hβ h ↦ ?_
      exact ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨hβ, h⟩)
    refine (ENNReal.ofReal_le_iff_le_toReal htop).2 (csSup_le hne fun β hβ ↦ ?_)
    exact (ENNReal.ofReal_le_iff_le_toReal htop).1 (hle hβ)
  have himage : {p ∈ Set.Ico 0 1 | wiredPercolationDensity d p = 0} = f '' U := by
    ext p
    constructor
    · rintro ⟨⟨hp0, hp1⟩, hθ⟩
      have hβ : 0 ≤ -log (1 - p) / 2 := by
        have := log_nonpos (sub_nonneg.2 hp1.le) (sub_le_self 1 hp0)
        linarith
      have hfp : f (-log (1 - p) / 2) = p := by
        simp only [hf]
        rw [show -2 * (-log (1 - p) / 2) = log (1 - p) by ring, exp_log (sub_pos.2 hp1),
          sub_sub_cancel]
      refine ⟨_, ⟨hβ, ?_⟩, hfp⟩
      rw [existsUnique_isIsingGibbs_iff_wiredPercolationDensity_eq_zero hβ]
      exact (congrArg _ hfp).trans hθ
    · rintro ⟨β, ⟨hβ, huniq⟩, rfl⟩
      refine ⟨⟨?_, sub_lt_self 1 (exp_pos _)⟩,
        (existsUnique_isIsingGibbs_iff_wiredPercolationDensity_eq_zero hβ).1 huniq⟩
      have := exp_le_one_iff.2 (show -2 * β ≤ 0 by linarith)
      exact sub_nonneg.2 this
  have hpc : randomClusterCriticalPoint d = f (sSup U) := by
    rw [randomClusterCriticalPoint, himage]
    exact (hfm.map_csSup_of_continuousAt (by fun_prop) hne hbdd).symm
  rw [hsup, hpc]
  simp only [hf, sub_sub_cancel, log_exp]
  congr 1
  ring

end TauCeti
