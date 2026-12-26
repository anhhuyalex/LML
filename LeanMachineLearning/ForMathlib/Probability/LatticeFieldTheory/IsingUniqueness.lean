/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingEnergy
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingCriticalBeta

/-!
# The two sides of the Ising critical temperature

For `β ≥ 0` the zero-field Ising model on `ℤ^d` has exactly one Gibbs measure if and only if the
plus state has no magnetization, and the magnetization of the plus state is nondecreasing in `β`
and in the field. Hence the Gibbs measure is unique at every `β` below Tau Ceti's
`isingCriticalBeta d`, and the spontaneous magnetization is positive at every `β` above it.

The criterion holds at any field: the minus and plus states bracket every Gibbs measure, and
`∑_{i ∈ A} 1_{σ_i = 1} - 1_{σ_A = 1}` is nondecreasing in the spins, so two ordered states with
the same one-site marginals agree. Monotonicity is Ginibre's comparison inequality, applied to the
finite volume with plus boundary condition, which is the Ising model on the induced graph with an
extra field `β` for each neighbour outside the volume.

## Main results

* `TauCeti.integral_gibbsDistribution_isingPotential_bot`: the finite-volume Gibbs distribution
  with plus boundary condition as an Ising model on a finite graph.
* `TauCeti.existsUnique_isIsingGibbs_iff`: uniqueness if and only if the plus and minus states
  agree at one site.
* `TauCeti.IsPlusState.integral_spin_mono`: the magnetization is monotone in `β` and `h`.
* `TauCeti.existsUnique_isIsingGibbs_of_lt_criticalBeta`: uniqueness below `β_c(d)`.
* `TauCeti.IsPlusState.integral_spin_pos_of_criticalBeta_lt`: positive magnetization above it.

## References

* J. L. Lebowitz, A. Martin-Löf, Comm. Math. Phys. 25 (1972), 276–282.
* J. Ginibre, Comm. Math. Phys. 16 (1970), 310–328.
* S. Friedli, Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press
  (2017), Theorems 3.25 and 3.28.
-/

public section

open Filter Real Finset SimpleGraph MeasureTheory Function TauCeti.LatticeFieldTheory
open scoped Topology ENNReal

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

/-- With plus boundary condition, the Hamiltonian in `Δ` is minus the Ising energy of the
induced graph, with an extra field `β` for each neighbour outside `Δ`. -/
private lemma neg_hamiltonian_eq_isingEnergy (Δ : Finset (Site d)) (σ : Δ → ℤˣ) :
    -(isingPotential d β h).hamiltonian Δ X[Δ, σ] =
      (𝔾[Δ]).isingEnergy (fun v ↦ h + β * ∂#[Δ, v.val]) (fun _ ↦ β) σ := by
  have hin (v : Δ) : spin X[Δ, σ] v.val = (σ v : ℤ) := by
    rw [spin_def, updateFinset_def]
    beta_reduce
    rw [dite_eq_left v.property]
    rcases Int.units_eq_one_or (σ v) with h | h <;> simp [h, show (1 : ℤˣ) ≠ -1 by decide]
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

/-- Ginibre's comparison in finite volume: with plus boundary condition the magnetization is
nonnegative and nondecreasing in `β` and in the field. -/
private lemma abs_integral_spin_gibbsDistribution_le {β₁ β₂ h₁ h₂ : ℝ} (hβ : 0 ≤ β₁)
    (hββ : β₁ ≤ β₂) (hh : 0 ≤ h₁) (hhh : h₁ ≤ h₂) {Δ : Finset (Site d)} (h0 : (0 : Site d) ∈ Δ) :
    |∫ x, spin x 0 ∂(isingPotential d β₁ h₁).gibbsDistribution Δ ⊥| ≤
      ∫ x, spin x 0 ∂(isingPotential d β₂ h₂).gibbsDistribution Δ ⊥ := by
  classical
  have hspin (σ : Δ → ℤˣ) : spin X[Δ, σ] 0 = (σ ⟨0, h0⟩ : ℤ) := by
    rw [spin_def, updateFinset_def]
    beta_reduce
    rw [dite_eq_left h0]
    rcases Int.units_eq_one_or (σ ⟨0, h0⟩) with h | h <;>
      simp [h, show (1 : ℤˣ) ≠ -1 by decide]
  simp only [integral_gibbsDistribution_isingPotential_bot, hspin]
  refine abs_integral_tilted_isingEnergy_le (G := 𝔾[Δ]) (G' := 𝔾[Δ]) le_rfl (fun v ↦ ?_)
    (fun _ _ ↦ hβ.trans hββ) (fun _ _ ↦ (abs_of_nonneg hβ).trans_le hββ)
    (Pi.evalMonoidHom (fun _ : Δ ↦ ℤˣ) ⟨0, h0⟩)
  rw [abs_of_nonneg (add_nonneg hh (mul_nonneg hβ (Nat.cast_nonneg _)))]
  exact add_le_add hhh (mul_le_mul_of_nonneg_right hββ (Nat.cast_nonneg _))

private lemma spin_zero_eq_indicator (ω : IsingConfig d) :
    spin ω.val 0 = 2 * (plusOn {0}).indicator 1 ω - 1 := by
  rw [spin_def]
  by_cases h : ω ∈ plusOn ({0} : Finset (Site d))
  · rw [Set.indicator_of_mem h, mem_plusOn.1 h 0 (mem_singleton_self _)]
    norm_num
  · have h' : ω.val 0 = true := by
      rw [mem_plusOn] at h
      simpa using h
    rw [Set.indicator_of_notMem h, h']
    norm_num

private lemma integral_spin_zero_eq (μ : Measure (IsingConfig d)) [IsProbabilityMeasure μ] :
    ∫ ω, spin ω.val 0 ∂μ = 2 * μ.real (plusOn {0}) - 1 := by
  simp_rw [spin_zero_eq_indicator]
  rw [integral_sub (((integrable_const _).indicator (measurableSet_plusOn _)).const_mul 2)
    (integrable_const _), integral_const_mul, integral_indicator_one (measurableSet_plusOn _),
    integral_const, probReal_univ, one_smul]

/-- The magnetization of the plus state is the limit of the finite-volume magnetizations. -/
private lemma IsPlusState.tendsto_integral_spin {μ : Measure (IsingConfig d)}
    (hμ : IsPlusState d β h μ) {Δ : ℕ → Finset (Site d)} (hΔ : Tendsto Δ atTop atTop) :
    Tendsto (fun n ↦ ∫ x, spin x 0 ∂(isingPotential d β h).gibbsDistribution (Δ n) ⊥) atTop
      (𝓝 (∫ ω, spin ω.val 0 ∂μ)) := by
  have := hμ.isProbabilityMeasure
  have hA : plusOn ({0} : Finset (Site d)) =
      Subtype.val ⁻¹' (cylinder (α := fun _ : Site d ↦ Bool) {0} {fun _ ↦ false}) := by
    ext ω
    simp [mem_plusOn, funext_iff]
  have hlim := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ((isPlusState_def.1 hμ).2 Δ hΔ _
    (cylinder_mem_measurableCylinders (α := fun _ : Site d ↦ Bool) {0} {fun _ ↦ false}
      (Set.toFinite _).measurableSet))
  rw [← hA] at hlim
  rw [integral_spin_zero_eq]
  refine ((hlim.const_mul 2).sub_const 1).congr fun n ↦ ?_
  have h1 := integral_isingKernel (β := β) (h := h) (Δ n) (plusConfig d)
    (fun ω ↦ spin ω.val 0)
  rw [plusConfig_val, integral_spin_zero_eq] at h1
  exact h1

/-- **The magnetization of the plus state is nondecreasing in `β` and in the field.** -/
theorem IsPlusState.integral_spin_mono {β₁ β₂ h₁ h₂ : ℝ} (hβ : 0 ≤ β₁) (hββ : β₁ ≤ β₂)
    (hh : 0 ≤ h₁) (hhh : h₁ ≤ h₂) {μ₁ μ₂ : Measure (IsingConfig d)}
    (hμ₁ : IsPlusState d β₁ h₁ μ₁) (hμ₂ : IsPlusState d β₂ h₂ μ₂) :
    ∫ ω, spin ω.val 0 ∂μ₁ ≤ ∫ ω, spin ω.val 0 ∂μ₂ := by
  obtain ⟨Δ, hΔ⟩ := exists_seq_tendsto (atTop : Filter (Finset (Site d)))
  refine le_of_tendsto_of_tendsto (hμ₁.tendsto_integral_spin hΔ) (hμ₂.tendsto_integral_spin hΔ) ?_
  filter_upwards [hΔ.eventually_ge_atTop {0}] with n hn
  exact (le_abs_self _).trans
    (abs_integral_spin_gibbsDistribution_le hβ hββ hh hhh (singleton_subset_iff.1 hn))

/-- With nonnegative field the magnetization of the plus state is nonnegative. -/
theorem IsPlusState.integral_spin_nonneg (hβ : 0 ≤ β) (hh : 0 ≤ h)
    {μ : Measure (IsingConfig d)} (hμ : IsPlusState d β h μ) :
    0 ≤ ∫ ω, spin ω.val 0 ∂μ := by
  obtain ⟨Δ, hΔ⟩ := exists_seq_tendsto (atTop : Filter (Finset (Site d)))
  refine ge_of_tendsto (hμ.tendsto_integral_spin hΔ) ?_
  filter_upwards [hΔ.eventually_ge_atTop {0}] with n hn
  exact (abs_nonneg _).trans (abs_integral_spin_gibbsDistribution_le hβ le_rfl hh le_rfl
    (singleton_subset_iff.1 hn))

/-- The masses of the one-site events in a translation-invariant measure are all equal. -/
private lemma real_plusOn_singleton {μ : Measure (IsingConfig d)}
    (hμ : ∀ a : Site d, μ.map (translate a) = μ) (i : Site d) :
    μ.real (plusOn {i}) = μ.real (plusOn {0}) := by
  conv_rhs => rw [← hμ i]
  rw [map_measureReal_apply (measurable_translate i) (measurableSet_plusOn _)]
  congr 1
  ext ω
  simp [mem_plusOn]

/-- `∑_{i ∈ A} 1_{σ_i = 1} - 1_{σ_A = 1}`, which is nondecreasing in the spins. -/
local notation "γ[" A "]" =>
  (fun ω ↦ (∑ i ∈ A, Set.indicator (plusOn (Singleton.singleton i)) (1 : IsingConfig d → ℝ) ω) -
    Set.indicator (plusOn A) (1 : IsingConfig d → ℝ) ω)

private lemma antitone_sum_indicator_sub (A : Finset (Site d)) : Antitone γ[A] := fun ω ω' hω ↦ by
  have hmono (i : Site d) : (plusOn {i}).indicator (1 : IsingConfig d → ℝ) ω' ≤
      (plusOn {i}).indicator 1 ω := antitone_indicator_plusOn {i} hω
  have hsum := sum_le_sum fun i (_ : i ∈ A) ↦ hmono i
  by_cases hA : ω' ∈ plusOn A
  · have hA' : ω ∈ plusOn A := mem_plusOn_of_le hω hA
    simp only [Set.indicator_of_mem hA, Set.indicator_of_mem hA']
    exact sub_le_sub_right hsum _
  by_cases hA' : ω ∈ plusOn A
  · obtain ⟨i, hi, hi'⟩ : ∃ i ∈ A, ω'.val i ≠ false := by
      simpa only [mem_plusOn, not_forall, exists_prop] using hA
    have h0 : (plusOn {i}).indicator (1 : IsingConfig d → ℝ) ω' = 0 :=
      Set.indicator_of_notMem (fun h ↦ hi' (mem_plusOn.1 h i (mem_singleton_self i))) _
    have h1 : (plusOn {i}).indicator (1 : IsingConfig d → ℝ) ω = 1 :=
      Set.indicator_of_mem (mem_plusOn.2 fun j hj ↦
        mem_singleton.1 hj ▸ mem_plusOn.1 hA' i hi) _
    have key : (1 : ℝ) ≤ ∑ j ∈ A, ((plusOn {j}).indicator (1 : IsingConfig d → ℝ) ω -
        (plusOn {j}).indicator 1 ω') := by
      refine le_trans (by rw [h0, h1, sub_zero]) (single_le_sum
        (f := fun j ↦ (plusOn {j}).indicator (1 : IsingConfig d → ℝ) ω -
          (plusOn {j}).indicator 1 ω') (fun j _ ↦ sub_nonneg.2 (hmono j)) hi)
    rw [sum_sub_distrib] at key
    simp only [Set.indicator_of_notMem hA, Set.indicator_of_mem hA', Pi.one_apply]
    linarith
  · simp only [Set.indicator_of_notMem hA, Set.indicator_of_notMem hA']
    exact sub_le_sub_right hsum _

private lemma isLocal_sum_indicator_sub (A : Finset (Site d)) : IsLocal γ[A] :=
  isLocal_def.2 ⟨A, fun ω ω' hω ↦ by
    have hmem (B : Finset (Site d)) (hB : B ⊆ A) : ω ∈ plusOn B ↔ ω' ∈ plusOn B := by
      simp only [mem_plusOn]
      exact forall₂_congr fun i hi ↦ by rw [hω i (hB hi)]
    have hind (B : Finset (Site d)) (hB : B ⊆ A) :
        (plusOn B).indicator (1 : IsingConfig d → ℝ) ω = (plusOn B).indicator 1 ω' := by
      by_cases h : ω ∈ plusOn B
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hmem B hB).1 h), Pi.one_apply,
          Pi.one_apply]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt (hmem B hB).2 h)]
    exact congrArg₂ (· - ·) (sum_congr rfl fun i hi ↦ hind _ (singleton_subset_iff.2 hi))
      (hind A subset_rfl)⟩

/-- A Gibbs measure with the one-site marginals of the plus state is the plus state. -/
private lemma eq_of_real_plusOn_singleton_eq (hβ : 0 ≤ β) {μ ν : Measure (IsingConfig d)}
    (hμ : IsPlusState d β h μ) (hν : IsIsingGibbs d β h ν)
    (h1 : ∀ i : Site d, ν.real (plusOn {i}) = μ.real (plusOn {i})) : ν = μ := by
  have := hμ.isProbabilityMeasure
  have := (isIsingGibbs_def.1 hν).1
  refine measure_ext_of_plusOn fun A ↦ le_antisymm (hν.measure_plusOn_le hβ hμ A) ?_
  have hint (ρ : Measure (IsingConfig d)) [IsProbabilityMeasure ρ] :
      ∫ ω, γ[A] ω ∂ρ = (∑ i ∈ A, ρ.real (plusOn {i})) - ρ.real (plusOn A) := by
    have hi (B : Finset (Site d)) : Integrable ((plusOn B).indicator (1 : IsingConfig d → ℝ)) ρ :=
      (integrable_const (1 : ℝ)).indicator (measurableSet_plusOn B)
    rw [integral_sub (integrable_finsetSum _ fun i _ ↦ hi _) (hi A),
      integral_finsetSum _ fun i _ ↦ hi _, integral_indicator_one (measurableSet_plusOn _)]
    simp only [integral_indicator_one (measurableSet_plusOn _)]
  have hle := hν.integral_le_of_isPlusState hβ hμ (antitone_sum_indicator_sub A)
    (isLocal_sum_indicator_sub A)
  rw [hint, hint, sum_congr rfl fun i _ ↦ h1 i, sub_le_sub_iff_left] at hle
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 hle

/-- **The uniqueness criterion.** For `β ≥ 0` there is exactly one Gibbs measure if and only if
the plus and minus states give the same probability to the spin at the origin being `+1`. -/
theorem existsUnique_isIsingGibbs_iff (hβ : 0 ≤ β) {μp μm : Measure (IsingConfig d)}
    (hp : IsPlusState d β h μp) (hm : IsMinusState d β h μm) :
    (∃! ν, IsIsingGibbs d β h ν) ↔ μp.real (plusOn {0}) = μm.real (plusOn {0}) := by
  refine ⟨fun huniq ↦ by rw [huniq.unique hp.isIsingGibbs hm.isIsingGibbs], fun heq ↦
    ⟨μp, hp.isIsingGibbs, fun ν hν ↦ eq_of_real_plusOn_singleton_eq hβ hp hν fun i ↦ ?_⟩⟩
  have := hp.isProbabilityMeasure
  have := hm.isProbabilityMeasure
  have := (isIsingGibbs_def.1 hν).1
  have hbr := hν.integral_between hβ h hp hm (antitone_indicator_plusOn {i})
    (isLocal_indicator_plusOn {i})
  simp only [integral_indicator_one (measurableSet_plusOn _)] at hbr
  have htm : ∀ a : Site d, μm.map (translate a) = μm := by
    obtain ⟨μ', hμ', -, ht⟩ := exists_isPlusState (d := d) hβ (-h)
    have hμm := hμ'.isMinusState_map_spinFlip
    rw [neg_neg] at hμm
    exact fun a ↦ hm.unique hμm ▸ hμm.map_translate a
  have hpi := real_plusOn_singleton hp.map_translate i
  have hmi := real_plusOn_singleton htm i
  exact le_antisymm hbr.2 (by rw [hpi, heq, ← hmi]; exact hbr.1)

/-- At zero field there is exactly one Gibbs measure if and only if the plus state has no
magnetization. -/
theorem existsUnique_isIsingGibbs_iff_integral_spin_eq_zero (hβ : 0 ≤ β)
    {μ : Measure (IsingConfig d)} (hμ : IsPlusState d β 0 μ) :
    (∃! ν, IsIsingGibbs d β 0 ν) ↔ ∫ ω, spin ω.val 0 ∂μ = 0 := by
  have := hμ.isProbabilityMeasure
  have hm := hμ.isMinusState_map_spinFlip
  rw [neg_zero] at hm
  have hflip : (μ.map spinFlip).real (plusOn {0}) = 1 - μ.real (plusOn {0}) := by
    rw [map_measureReal_apply measurable_spinFlip (measurableSet_plusOn _),
      ← probReal_compl_eq_one_sub (measurableSet_plusOn _)]
    congr 1
    ext ω
    simp [mem_plusOn, spinFlip_apply]
  rw [existsUnique_isIsingGibbs_iff hβ hμ hm, hflip, integral_spin_zero_eq]
  constructor <;> intro h <;> linarith

/-- **Uniqueness below the critical temperature.** -/
theorem existsUnique_isIsingGibbs_of_lt_criticalBeta (hβ : 0 ≤ β)
    (hc : ENNReal.ofReal β < isingCriticalBeta d) : ∃! ν, IsIsingGibbs d β 0 ν := by
  rw [isingCriticalBeta_def] at hc
  simp only [lt_iSup_iff] at hc
  obtain ⟨β', hβ', huniq, hlt⟩ := hc
  have hle : β ≤ β' := (ENNReal.ofReal_lt_ofReal_iff'.1 hlt).1.le
  obtain ⟨μ, hμ, -⟩ := exists_isPlusState (d := d) hβ 0
  obtain ⟨μ', hμ', -⟩ := exists_isPlusState (d := d) hβ' 0
  rw [existsUnique_isIsingGibbs_iff_integral_spin_eq_zero hβ hμ]
  refine le_antisymm ?_ (hμ.integral_spin_nonneg hβ le_rfl)
  exact (IsPlusState.integral_spin_mono hβ hle le_rfl le_rfl hμ hμ').trans_eq
    ((existsUnique_isIsingGibbs_iff_integral_spin_eq_zero hβ' hμ').1 huniq)

/-- **Spontaneous magnetization above the critical temperature.** -/
theorem IsPlusState.integral_spin_pos_of_criticalBeta_lt
    (hc : isingCriticalBeta d < ENNReal.ofReal β) {μ : Measure (IsingConfig d)}
    (hμ : IsPlusState d β 0 μ) : 0 < ∫ ω, spin ω.val 0 ∂μ := by
  have hβ : 0 ≤ β := (ENNReal.ofReal_pos.1 (pos_of_gt hc)).le
  refine (hμ.integral_spin_nonneg hβ le_rfl).lt_of_ne fun h ↦ ?_
  exact not_existsUnique_isIsingGibbs hc
    ((existsUnique_isIsingGibbs_iff_integral_spin_eq_zero hβ hμ).2 h.symm)

end TauCeti
