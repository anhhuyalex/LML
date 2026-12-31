/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingEnergy
public import TauCeti.Probability.Gibbs.Ising.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units

/-!
# The Ising Gibbs distribution with plus boundary condition as a finite graph model

For a finite volume `Δ` of `ℤ^d`, Tau Ceti's finite-volume Gibbs distribution with plus boundary
condition is LML's Ising model on the graph induced on `Δ`, with an extra field `β` at each site
for each of its neighbours outside `Δ`. This brings the correlation inequalities for finite graphs
to the lattice.

## Main results

* `TauCeti.integral_gibbsDistribution_isingPotential_bot`: the identification.

## References

* S. Friedli, Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press
  (2017), Section 3.1.
-/

public section

open Real Finset SimpleGraph MeasureTheory Function
open scoped ENNReal

namespace TauCeti

variable {d : ℕ} {β h : ℝ}

/-- The nearest-neighbour graph induced on a finite volume. -/
local notation "𝔾[" Δ "]" =>
  (SimpleGraph.comap (Subtype.val : ↥Δ → Site d) (latticeGraph d))

/-- The number of neighbours of `v` outside `Δ`. -/
local notation "∂#[" Δ ", " v "]" =>
  (Finset.card (SimpleGraph.neighborFinset (latticeGraph d) v \ Δ))

/-- The configuration equal to `σ` in `Δ` and plus outside. -/
local notation "X[" Δ ", " σ "]" =>
  (updateFinset (⊥ : Site d → Bool) Δ fun v ↦ decide (σ v = -1))

/-- The set of sites of a bond. -/
local notation "F[" e "]" => (Sym2.toFinset e)

/-- The bonds of `ℤ^d` with an end in `Δ`. -/
def wiredBonds (Δ : Finset (Site d)) : Finset (Sym2 (Site d)) :=
  Δ.biUnion fun v ↦ (latticeGraph d).incidenceFinset v

theorem mem_wiredBonds {Δ : Finset (Site d)} {e : Sym2 (Site d)} :
    e ∈ wiredBonds Δ ↔ e ∈ (latticeGraph d).edgeSet ∧ ∃ v ∈ Δ, v ∈ e := by
  simp only [wiredBonds, mem_biUnion, mem_incidenceFinset, incidenceSet, Set.mem_ofPred_eq]
  exact ⟨fun ⟨v, hv, he, hve⟩ ↦ ⟨he, v, hv, hve⟩, fun ⟨he, v, hv, hve⟩ ↦ ⟨v, hv, he, hve⟩⟩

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

/-- The Ising energy of the sites of `Δ` and the bonds with an end in `Δ`, with plus spins
outside, is that of the graph on `Δ` with a boundary field. -/
theorem sum_mul_add_sum_wiredBonds_eq_isingEnergy (β : ℝ) {Δ : Finset (Site d)}
    {s : Site d → ℝ} (σ : Δ → ℤˣ) (hin : ∀ v : Δ, s v = (σ v : ℤ))
    (hout : ∀ v ∉ Δ, s v = 1) :
    (∑ v : Δ, h * (σ v : ℤ)) + ∑ e ∈ wiredBonds Δ, β * (e.map s).mul =
      (𝔾[Δ]).isingEnergy (fun v ↦ h + β * ∂#[Δ, v.val]) (fun _ ↦ β) σ := by
  classical
  have hinj : Set.InjOn (fun q : Σ _ : Site d, Site d ↦ s(q.1, q.2)) L[Δ] := by
    rintro ⟨a, b⟩ hq ⟨a', b'⟩ hq' h
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    exact absurd (mem_leavingBonds hq).1 (mem_leavingBonds hq').2.2
  have hdisj : Disjoint I[Δ] (L[Δ].image fun q ↦ s(q.1, q.2)) := by
    refine disjoint_left.2 fun e he he' ↦ ?_
    obtain ⟨q, hq, rfl⟩ := mem_image.1 he'
    exact (mem_leavingBonds hq).2.2 ((mem_innerBonds.1 he).2 _ (Sym2.mem_mk_right _ _))
  have hinner : ∑ e ∈ I[Δ], β * (e.map s).mul =
      ∑ e ∈ (𝔾[Δ]).edgeFinset, β * (e.map fun v ↦ ((σ v : ℤ) : ℝ)).mul := by
    rw [sum_image (Sym2.map.injective Subtype.val_injective).injOn]
    refine sum_congr rfl fun e _ ↦ ?_
    rw [Sym2.map_map, show s ∘ Subtype.val = fun v ↦ ((σ v : ℤ) : ℝ) from funext hin]
  have hbdry : ∑ e ∈ L[Δ].image (fun q ↦ s(q.1, q.2)), β * (e.map s).mul =
      ∑ v : Δ, β * ∂#[Δ, v.val] * (σ v : ℤ) := by
    rw [sum_image hinj, sum_sigma, ← sum_coe_sort Δ]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [sum_congr rfl (g := fun _ ↦ β * ((σ v : ℤ) : ℝ)), sum_const, nsmul_eq_mul]
    · ring
    intro w hw
    rw [Sym2.map_mk, Sym2.mul_mk, hin, hout w (mem_sdiff.1 hw).2, mul_one]
  rw [wiredBonds_eq_union, sum_union hdisj, hinner, hbdry, isingEnergy_apply]
  simp only [add_mul, sum_add_distrib]
  ring

/-- A set of sites meeting `Δ` with nonzero energy is a site of `Δ` or a bond with an end in
`Δ`. -/
private lemma mem_bonds_of_ne_zero {Δ B : Finset (Site d)} {ω : Site d → Bool}
    (hmeet : ¬Disjoint B Δ) (hne : isingPotential d β h B ω ≠ 0) :
    B ∈ (Δ.image fun v ↦ ({v} : Finset (Site d))) ∪ (wiredBonds Δ).image fun e ↦ F[e] := by
  obtain ⟨c, hc, hcΔ⟩ := not_disjoint_iff.1 hmeet
  rcases exists_eq_pair_or_exists_eq_singleton_or_isingPotential_eq_zero d β h B with
    ⟨a, b, rfl, hab⟩ | ⟨a, rfl⟩ | h0
  · refine mem_union_right _ (mem_image.2 ⟨s(a, b), mem_wiredBonds.2 ⟨hab, c, hcΔ, ?_⟩,
      Sym2.toFinset_mk_eq⟩)
    simpa using hc
  · obtain rfl := mem_singleton.1 hc
    exact mem_union_left _ (mem_image_of_mem _ hcΔ)
  · exact absurd (congrFun h0 ω) hne

/-- The Hamiltonian of `Δ` is the sum over its sites and the bonds with an end in it. -/
private lemma hamiltonian_eq_sum_bonds (Δ : Finset (Site d)) (ω : Site d → Bool) :
    (isingPotential d β h).hamiltonian Δ ω =
      (∑ v ∈ Δ, isingPotential d β h {v} ω) +
        ∑ e ∈ wiredBonds Δ, isingPotential d β h F[e] ω := by
  classical
  set s0 : Finset (Finset (Site d)) := Δ.image fun v ↦ {v}
  set s1 : Finset (Finset (Site d)) := (wiredBonds Δ).image fun e ↦ F[e]
  have hmeet : ∀ B ∈ s0 ∪ s1, ¬Disjoint B Δ := fun B hB ↦ by
    rcases mem_union.1 hB with h0 | h1
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 h0
      exact not_disjoint_iff.2 ⟨v, mem_singleton_self v, hv⟩
    · obtain ⟨e, he, rfl⟩ := mem_image.1 h1
      obtain ⟨-, v, hv, hve⟩ := mem_wiredBonds.1 he
      exact not_disjoint_iff.2 ⟨v, Sym2.mem_toFinset.2 hve, hv⟩
  have hcard {e : Sym2 (Site d)} (he : e ∈ wiredBonds Δ) : F[e].card = 2 :=
    Sym2.card_toFinset_of_not_isDiag e
      ((latticeGraph d).not_isDiag_of_mem_edgeSet (mem_wiredBonds.1 he).1)
  have hdisj : Disjoint s0 s1 := disjoint_left.2 fun B h0 h1 ↦ by
    obtain ⟨v, -, rfl⟩ := mem_image.1 h0
    obtain ⟨e, he, heq⟩ := mem_image.1 h1
    have := hcard he
    rw [heq, card_singleton] at this
    omega
  have hinj : Set.InjOn (fun e : Sym2 (Site d) ↦ F[e]) (wiredBonds Δ) := fun e _ e' _ he ↦
    Sym2.ext fun a ↦ by simpa only [Sym2.mem_toFinset] using Finset.ext_iff.1 he a
  rw [Potential.hamiltonian_def,
    tsum_subtype {B : Finset (Site d) | ¬Disjoint B Δ} fun B ↦ isingPotential d β h B ω,
    tsum_eq_sum (s := s0 ∪ s1) fun B hB ↦ ?_]
  · rw [sum_congr rfl fun B hB ↦ Set.indicator_of_mem (s := {B | ¬Disjoint B Δ}) (hmeet B hB) _,
      sum_union hdisj, sum_image singleton_injective.injOn, sum_image hinj]
  exact Set.indicator_apply_eq_zero.2 fun h' ↦ by_contra fun hne ↦
    hB (mem_bonds_of_ne_zero h' hne)

/-- The spin inside `Δ` of the configuration that is `σ` in `Δ` and plus outside. -/
theorem spin_updateFinset_bot_decide {Δ : Finset (Site d)} (σ : Δ → ℤˣ) {x : Site d}
    (hx : x ∈ Δ) :
    spin (updateFinset ⊥ Δ fun v ↦ decide (σ v = -1)) x = (σ ⟨x, hx⟩ : ℤ) := by
  rw [spin_def, updateFinset_def]
  beta_reduce
  rw [dite_eq_left hx]
  rcases Int.units_eq_one_or (σ ⟨x, hx⟩) with h | h <;> simp [h, show (1 : ℤˣ) ≠ -1 by decide]

/-- With plus boundary condition, the Hamiltonian in `Δ` is minus the Ising energy of the
induced graph, with an extra field `β` for each neighbour outside `Δ`. -/
private lemma neg_hamiltonian_eq_isingEnergy (Δ : Finset (Site d)) (σ : Δ → ℤˣ) :
    -(isingPotential d β h).hamiltonian Δ X[Δ, σ] =
      (𝔾[Δ]).isingEnergy (fun v ↦ h + β * ∂#[Δ, v.val]) (fun _ ↦ β) σ := by
  have hin (v : Δ) : spin X[Δ, σ] v.val = (σ v : ℤ) :=
    spin_updateFinset_bot_decide σ v.property
  have hout (w : Site d) (hw : w ∉ Δ) : spin X[Δ, σ] w = 1 := by
    rw [spin_def, updateFinset_def]
    beta_reduce
    rw [dite_eq_right hw]
    rfl
  have hsite : (∑ v ∈ Δ, isingPotential d β h {v} X[Δ, σ]) = -∑ v : Δ, h * (σ v : ℤ) := by
    rw [← sum_coe_sort, ← sum_neg_distrib]
    exact sum_congr rfl fun v _ ↦ by rw [isingPotential_singleton, hin, neg_mul]
  have hbond : (∑ e ∈ wiredBonds Δ, isingPotential d β h F[e] X[Δ, σ]) =
      -∑ e ∈ wiredBonds Δ, β * (e.map (spin X[Δ, σ])).mul := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun e he ↦ ?_
    have hadj := (mem_wiredBonds.1 he).1
    induction e using Sym2.ind with
    | _ x y =>
      rw [Sym2.toFinset_mk_eq, isingPotential_pair hadj, Sym2.map_mk, Sym2.mul_mk, neg_mul]
  rw [hamiltonian_eq_sum_bonds, hsite, hbond, ← neg_add, neg_neg,
    sum_mul_add_sum_wiredBonds_eq_isingEnergy β σ hin hout]

/-- **The finite volume with plus boundary condition is an Ising model on a finite graph.** -/
theorem integral_gibbsDistribution_isingPotential_bot (Δ : Finset (Site d))
    (f : (Site d → Bool) → ℝ) :
    ∫ x, f x ∂(isingPotential d β h).gibbsDistribution Δ ⊥ =
      ∫ σ, f (updateFinset ⊥ Δ fun v ↦ decide (σ v = -1)) ∂Measure.count.tilted
        ((𝔾[Δ]).isingEnergy (fun v ↦ h + β * ∂#[Δ, v.val]) fun _ ↦ β) := by
  classical
  set Φ := isingPotential d β h
  have hZ := Φ.partitionFunction_pos Δ ⊥
  have hsum (g : (Site d → Bool) → ℝ) :
      ∑ x ∈ (Δ.finite_setOf_forall_notMem_eq (⊥ : Site d → Bool)).toFinset, g x =
        ∑ σ : Δ → ℤˣ, g X[Δ, σ] := by
    rw [Finset.sum_toFinset_setOf_forall_notMem_eq]
    refine (Fintype.sum_bijective (fun (σ : Δ → ℤˣ) v ↦ decide (σ v = -1))
      ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun σ τ hστ ↦ funext fun v ↦ ?_, by
        simp⟩) _ _ fun _ ↦ rfl).symm
    have := decide_eq_decide.1 (congrFun hστ v)
    rcases Int.units_eq_one_or (σ v) with h1 | h1 <;>
      rcases Int.units_eq_one_or (τ v) with h2 | h2
    · rw [h1, h2]
    · exact absurd (h1.symm.trans (this.2 h2)) (by decide)
    · exact absurd (h2.symm.trans (this.1 h1)) (by decide)
    · rw [h1, h2]
  have hpart : Φ.partitionFunction Δ ⊥ = ∑ σ : Δ → ℤˣ,
      exp ((𝔾[Δ]).isingEnergy (fun v ↦ h + β * ∂#[Δ, v.val]) (fun _ ↦ β) σ) := by
    rw [Potential.partitionFunction_def, hsum]
    exact sum_congr rfl fun σ _ ↦ congrArg exp (neg_hamiltonian_eq_isingEnergy Δ σ)
  rw [Φ.gibbsDistribution_eq_sum, integral_finsetSum_measure fun x _ ↦
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top]
  simp only [integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (div_nonneg (exp_pos _).le hZ.le)]
  rw [hsum fun x ↦ (exp (-Φ.hamiltonian Δ x) / Φ.partitionFunction Δ ⊥) • f x, integral_tilted,
    integral_count]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [integral_count, ← hpart, neg_hamiltonian_eq_isingEnergy]

end TauCeti
