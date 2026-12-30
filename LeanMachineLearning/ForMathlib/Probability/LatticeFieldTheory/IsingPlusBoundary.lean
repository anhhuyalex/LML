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

/-- The set of sites of a bond inside `Δ`. -/
local notation "F[" e "]" => (Sym2.toFinset (Sym2.map Subtype.val e))

/-- The bonds leaving `Δ`, as pairs of a site of `Δ` and a neighbour outside. -/
local notation "P[" Δ "]" =>
  (Finset.sigma Δ fun v ↦ SimpleGraph.neighborFinset (latticeGraph d) v \ Δ)

private lemma injective_bond (Δ : Finset (Site d)) : Injective fun e : Sym2 Δ ↦ F[e] :=
  fun e e' he ↦
  Sym2.map.injective Subtype.val_injective (Sym2.ext fun a ↦ by
    simpa only [Sym2.mem_toFinset] using Finset.ext_iff.1 he a)

private lemma mem_leaving {Δ : Finset (Site d)} {p : Σ _ : Site d, Site d} (hp : p ∈ P[Δ]) :
    p.1 ∈ Δ ∧ (latticeGraph d).Adj p.1 p.2 ∧ p.2 ∉ Δ := by
  simpa only [Finset.mem_sigma, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] using hp

private lemma injOn_leaving (Δ : Finset (Site d)) :
    Set.InjOn (fun p : Σ _ : Site d, Site d ↦ ({p.1, p.2} : Finset (Site d))) (P[Δ]) := by
  rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' he
  obtain ⟨ha, -, hb⟩ := mem_leaving hp
  obtain ⟨ha', -, hb'⟩ := mem_leaving hp'
  simp only [Finset.ext_iff, mem_insert, mem_singleton] at he
  have h1 : a = a' := ((he a).1 (.inl rfl)).resolve_right fun h ↦ hb' (h ▸ ha)
  have h2 : b = b' := ((he b).1 (.inr rfl)).resolve_left fun h ↦ hb (h ▸ ha')
  rw [h1, h2]

private lemma bond_card_and_subset {Δ : Finset (Site d)} {e : Sym2 Δ}
    (he : e ∈ (𝔾[Δ]).edgeFinset) : F[e].card = 2 ∧ F[e] ⊆ Δ := by
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : x.val ≠ y.val := (comap_adj.1 (mem_edgeFinset.1 he)).ne
    simp only [Sym2.map_mk, Sym2.toFinset_mk_eq]
    exact ⟨card_pair hxy, insert_subset x.property (singleton_subset_iff.2 y.property)⟩

/-- The sites, the bonds inside and the bonds leaving `Δ` are different sets of sites. -/
private lemma disjoint_bonds (Δ : Finset (Site d)) :
    Disjoint (Δ.image fun v ↦ ({v} : Finset (Site d))) (((𝔾[Δ]).edgeFinset.image fun e ↦ F[e])) ∧
      Disjoint ((Δ.image fun v ↦ ({v} : Finset (Site d))) ∪ ((𝔾[Δ]).edgeFinset.image fun e ↦ F[e]))
        ((P[Δ]).image fun p ↦ {p.1, p.2}) := by
  refine ⟨disjoint_left.2 fun B h0 h1 ↦ ?_, disjoint_left.2 fun B h01 h2 ↦ ?_⟩
  · obtain ⟨v, -, rfl⟩ := mem_image.1 h0
    obtain ⟨e, he, heq⟩ := mem_image.1 h1
    have := (bond_card_and_subset he).1
    rw [heq, card_singleton] at this
    omega
  obtain ⟨p, hp, rfl⟩ := mem_image.1 h2
  refine (mem_leaving hp).2.2 ?_
  have hmem : p.2 ∈ ({p.1, p.2} : Finset (Site d)) := mem_insert_of_mem (mem_singleton_self _)
  rcases mem_union.1 h01 with h0 | h1
  · obtain ⟨v, hv, heq⟩ := mem_image.1 h0
    exact (mem_singleton.1 (heq ▸ hmem)) ▸ hv
  · obtain ⟨e, he, heq⟩ := mem_image.1 h1
    exact (bond_card_and_subset he).2 (heq ▸ hmem)

/-- A set of sites meeting `Δ` with nonzero energy is a site, a bond inside or a bond leaving
`Δ`. -/
private lemma mem_bonds_of_ne_zero {Δ B : Finset (Site d)} {ω : Site d → Bool}
    (hmeet : ¬Disjoint B Δ) (hne : isingPotential d β h B ω ≠ 0) :
    B ∈ (Δ.image fun v ↦ ({v} : Finset (Site d))) ∪ ((𝔾[Δ]).edgeFinset.image fun e ↦ F[e]) ∪
      (P[Δ]).image fun p ↦ {p.1, p.2} := by
  rcases exists_eq_pair_or_exists_eq_singleton_or_isingPotential_eq_zero d β h B with
    ⟨a, b, rfl, hab⟩ | ⟨a, rfl⟩ | h0
  · obtain ⟨c, hc, hcΔ⟩ := not_disjoint_iff.1 hmeet
    obtain ⟨c', hcc', hpair⟩ : ∃ c', (latticeGraph d).Adj c c' ∧
        ({a, b} : Finset (Site d)) = {c, c'} := by
      rcases mem_insert.1 hc with rfl | h
      · exact ⟨b, hab, rfl⟩
      · obtain rfl := mem_singleton.1 h
        exact ⟨a, hab.symm, pair_comm _ _⟩
    rw [hpair]
    by_cases hc' : c' ∈ Δ
    · refine mem_union_left _ (mem_union_right _ (mem_image.2 ⟨s(⟨c, hcΔ⟩, ⟨c', hc'⟩),
        mem_edgeFinset.2 (comap_adj.2 hcc'), ?_⟩))
      simp only [Sym2.map_mk, Sym2.toFinset_mk_eq]
    · exact mem_union_right _ (mem_image.2 ⟨⟨c, c'⟩, mem_sigma.2 ⟨hcΔ,
        mem_sdiff.2 ⟨(mem_neighborFinset _ _ _).2 hcc', hc'⟩⟩, rfl⟩)
  · obtain ⟨c, hc, hcΔ⟩ := not_disjoint_iff.1 hmeet
    obtain rfl := mem_singleton.1 hc
    exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hcΔ))
  · exact absurd (congrFun h0 ω) hne

/-- The Hamiltonian of `Δ` is the sum over its sites, the bonds inside and the bonds leaving
it. -/
private lemma hamiltonian_eq_sum_bonds (Δ : Finset (Site d)) (ω : Site d → Bool) :
    (isingPotential d β h).hamiltonian Δ ω =
      (∑ v ∈ Δ, isingPotential d β h {v} ω) +
        (∑ e ∈ (𝔾[Δ]).edgeFinset, isingPotential d β h F[e] ω) +
        ∑ v ∈ Δ, ∑ w ∈ (latticeGraph d).neighborFinset v \ Δ,
          isingPotential d β h {v, w} ω := by
  classical
  set s0 : Finset (Finset (Site d)) := Δ.image fun v ↦ {v}
  set s1 : Finset (Finset (Site d)) := ((𝔾[Δ]).edgeFinset.image fun e ↦ F[e])
  set s2 : Finset (Finset (Site d)) := (P[Δ]).image fun p ↦ {p.1, p.2}
  have hmeet : ∀ B ∈ s0 ∪ s1 ∪ s2, ¬Disjoint B Δ := fun B hB ↦ by
    rcases mem_union.1 hB with h01 | h2
    · rcases mem_union.1 h01 with h0 | h1
      · obtain ⟨v, hv, rfl⟩ := mem_image.1 h0
        exact not_disjoint_iff.2 ⟨v, mem_singleton_self v, hv⟩
      · obtain ⟨e, he, rfl⟩ := mem_image.1 h1
        obtain ⟨a, ha⟩ := card_pos.1 ((bond_card_and_subset he).1 ▸ two_pos)
        exact not_disjoint_iff.2 ⟨a, ha, (bond_card_and_subset he).2 ha⟩
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 h2
      exact not_disjoint_iff.2 ⟨p.1, mem_insert_self _ _, (mem_leaving hp).1⟩
  obtain ⟨d01, d2⟩ := disjoint_bonds Δ
  rw [Potential.hamiltonian_def,
    tsum_subtype {B : Finset (Site d) | ¬Disjoint B Δ} fun B ↦ isingPotential d β h B ω,
    tsum_eq_sum (s := s0 ∪ s1 ∪ s2) fun B hB ↦ ?_]
  · rw [sum_congr rfl fun B hB ↦ Set.indicator_of_mem (s := {B | ¬Disjoint B Δ}) (hmeet B hB) _,
      sum_union d2, sum_union d01, sum_image singleton_injective.injOn,
      sum_image (injective_bond Δ).injOn, sum_image (injOn_leaving Δ), sum_sigma]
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
  have hsite : (∑ v ∈ Δ, isingPotential d β h {v} X[Δ, σ]) = ∑ v : Δ, -h * (σ v : ℤ) := by
    rw [← sum_coe_sort]
    exact sum_congr rfl fun v _ ↦ by rw [isingPotential_singleton, hin]
  have hbond : (∑ e ∈ (𝔾[Δ]).edgeFinset,
        isingPotential d β h (Sym2.toFinset (Sym2.map Subtype.val e)) X[Δ, σ]) =
      ∑ e ∈ (𝔾[Δ]).edgeFinset, -β * (e.map fun v ↦ ((σ v : ℤ) : ℝ)).mul := by
    refine sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Sym2.map_mk, Sym2.toFinset_mk_eq, Sym2.mul_mk]
      rw [isingPotential_pair (comap_adj.1 (mem_edgeFinset.1 he)), hin, hin]
  have hleave : (∑ v ∈ Δ, ∑ w ∈ (latticeGraph d).neighborFinset v \ Δ,
      isingPotential d β h {v, w} X[Δ, σ]) = ∑ v : Δ, -(β * ∂#[Δ, v.val]) * (σ v : ℤ) := by
    rw [← sum_coe_sort]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [sum_congr rfl (g := fun _ ↦ -β * (σ v : ℤ)) fun w hw ↦ by
      obtain ⟨hw1, hw2⟩ := mem_sdiff.1 hw
      rw [isingPotential_pair ((mem_neighborFinset _ _ _).1 hw1), hin, hout w hw2, mul_one],
      sum_const, nsmul_eq_mul]
    ring
  rw [hamiltonian_eq_sum_bonds, hsite, hbond, hleave, isingEnergy_apply]
  simp only [neg_mul, sum_neg_distrib, add_mul, sum_add_distrib]
  ring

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
