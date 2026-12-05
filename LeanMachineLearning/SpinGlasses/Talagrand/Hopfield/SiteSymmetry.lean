/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.GibbsReplicaEquivariance
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.RestrictedPressureLaw

/-!
# Symmetry among sites in the Hopfield model (Talagrand, Lemma 4.6.2)

Talagrand, *Spin Glasses*, Section 4.6, Lemma 4.6.2, (4.174)–(4.177). Permuting the sites of the
pattern array and of the spins together leaves the Hopfield Hamiltonian unchanged, and permuting the
rows of the pivot array preserves its law. Hence disorder averages of Gibbs averages of
site-equivariant observables do not depend on the site, and the parameters `μ, q, ρ, r` of Section
4.6 can be computed at one distinguished site `i₀` (the book's site `N`).

* `hopfieldHamiltonian_rowPerm`, `hopfieldGibbs_rowPerm`: the Gibbs measure of the permuted array
  is the image of the Gibbs measure under the permutation of the spins.
* `integral_integral_hopfieldGibbs_site_eq`, `integral_integral_hopfieldGibbs_prod_site_eq`: site
  symmetry of `ν` for one and two replicas.
* `integral_integral_hopfieldGibbs_pivot_eq` (4.174), `integral_integral_hopfieldGibbs_overlap_eq`
  (4.175), `integral_integral_hopfieldGibbs_offPivotSq_eq` (4.176),
  `integral_integral_hopfieldGibbs_offPivotOverlap_eq` (4.177).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Site relabelling of the Hopfield Hamiltonian.** Permuting the sites of the field, the patterns
and the spins by the same permutation leaves the Hamiltonian unchanged. -/
theorem hopfieldHamiltonian_rowPerm (β : ℝ) (h : ι → ℝ) (η : ι → κ → ℤˣ) (π : Equiv.Perm ι)
    (σ : ι → ℤˣ) :
    hopfieldHamiltonian β (fun i => h (π i)) (fun i k => η (π i) k) (fun i => σ (π i)) =
      hopfieldHamiltonian β h η σ := by
  have e1 : ∀ k, ∑ i, (((η (π i) k : ℤˣ) : ℤ) : ℝ) * ((σ (π i) : ℤ) : ℝ) =
      ∑ i, (((η i k : ℤˣ) : ℤ) : ℝ) * ((σ i : ℤ) : ℝ) := fun k =>
    Equiv.sum_comp π fun i => (((η i k : ℤˣ) : ℤ) : ℝ) * ((σ i : ℤ) : ℝ)
  have e2 := Equiv.sum_comp π fun i => h i * ((σ i : ℤ) : ℝ)
  simp only [hopfieldHamiltonian_def, e1, e2]

/-- **The Gibbs measure of the site-permuted array.** For a permutation `π` of the sites, the
Gibbs measure of the field `h ∘ π` and patterns `η (π ·)` is the image of the Gibbs measure of
`(h, η)` under `σ ↦ σ ∘ π`. -/
theorem hopfieldGibbs_rowPerm (β : ℝ) (h : ι → ℝ) (η : ι → κ → ℤˣ) (π : Equiv.Perm ι) :
    (Measure.count.tilted fun σ : ι → ℤˣ =>
      -hopfieldHamiltonian β (fun i => h (π i)) (fun i k => η (π i) k) σ) =
    (Measure.count.tilted fun σ : ι → ℤˣ => -hopfieldHamiltonian β h η σ).map
      (fun σ i => σ (π i)) := by
  let ψ : (ι → ℤˣ) ≃ᵐ (ι → ℤˣ) :=
    { toEquiv := (π.symm).arrowCongr (Equiv.refl ℤˣ)
      measurable_toFun := measurable_of_finite _
      measurable_invFun := measurable_of_finite _ }
  have hψ : ∀ σ, ψ σ = fun i => σ (π i) := fun σ => by
    funext i
    simp [ψ, Equiv.arrowCongr_apply]
  have hψs : ∀ σ, ψ.symm σ = fun i => σ (π.symm i) := fun σ => by
    funext i
    simp [ψ, MeasurableEquiv.symm, Equiv.arrowCongr_apply]
  have hmp : MeasurePreserving ψ Measure.count Measure.count := by
    refine ⟨ψ.measurable, Measure.ext fun s _ => ?_⟩
    rw [ψ.map_apply, ← ψ.image_symm]
    exact Measure.count_injective_image ψ.symm.injective s
  have hmap := map_tilted_measurableEquiv ψ hmp
    (e := fun σ : ι → ℤˣ => -hopfieldHamiltonian β h η σ)
  have hfun : (fun σ : ι → ℤˣ => σ ∘ ⇑π) = ⇑ψ := funext fun σ => (hψ σ).symm
  change _ = Measure.map (fun σ : ι → ℤˣ => σ ∘ ⇑π) _
  rw [hfun, hmap]
  congr 1
  funext σ
  simp only [Function.comp_apply, hψs]
  rw [← hopfieldHamiltonian_rowPerm β h η π (fun i => σ (π.symm i))]
  simp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Symmetry among sites, one replica.** For the pivot pattern array (measurable entries), a
constant field and an observable `Θ i η σ` that is equivariant under permutations of the sites
(`Θ i (η (π ·)) (σ ∘ π) = Θ (π i) η σ`), the disorder average of its Gibbs average does not
depend on the site `i`. -/
theorem integral_integral_hopfieldGibbs_site_eq (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ}
    (hmeas : ∀ p, Measurable (ζ p)) (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.1) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P)
    (β h : ℝ) (Θ : ι → (ι → κ → ℤˣ) → (ι → ℤˣ) → ℝ)
    (hΘ : ∀ (π : Equiv.Perm ι) i η σ,
      Θ i (fun j k => η (π j) k) (fun j => σ (π j)) = Θ (π i) η σ) (i j : ι) :
    ∫ ω, ∫ σ, Θ i (fun l k => ζ (l, k) ω) σ ∂(Measure.count.tilted fun σ =>
      -hopfieldHamiltonian β (fun _ => h) (fun l k => ζ (l, k) ω) σ) ∂P =
    ∫ ω, ∫ σ, Θ j (fun l k => ζ (l, k) ω) σ ∂(Measure.count.tilted fun σ =>
      -hopfieldHamiltonian β (fun _ => h) (fun l k => ζ (l, k) ω) σ) ∂P := by
  classical
  let π : Equiv.Perm ι := Equiv.swap i j
  let Φ : (ι × κ → ℤˣ) → ℝ := fun a => ∫ σ, Θ i (fun l k => a (l, k)) σ
    ∂(Measure.count.tilted fun σ => -hopfieldHamiltonian β (fun _ => h) (fun l k => a (l, k)) σ)
  have key := integral_comp_rowPerm_eq_of_pivot k₀ hmeas hpiv hind hlaw π Φ
  change ∫ ω, Φ (fun p => ζ p ω) ∂P = _
  rw [← key]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [Φ]
  rw [hopfieldGibbs_rowPerm β (fun _ => h) (fun l k => ζ (l, k) ω) π,
    integral_map (measurable_of_finite _).aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  exact (hΘ π i (fun l k => ζ (l, k) ω) σ).trans (by simp only [π, Equiv.swap_apply_left])

/-- **Symmetry among sites, two replicas.** As `integral_integral_hopfieldGibbs_site_eq`, for an
equivariant observable of two replicas averaged under the product Gibbs measure. -/
theorem integral_integral_hopfieldGibbs_prod_site_eq (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ}
    (hmeas : ∀ p, Measurable (ζ p)) (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.1) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P)
    (β h : ℝ) (Θ : ι → (ι → κ → ℤˣ) → (ι → ℤˣ) × (ι → ℤˣ) → ℝ)
    (hΘ : ∀ (π : Equiv.Perm ι) i η s,
      Θ i (fun j k => η (π j) k) (fun j => s.1 (π j), fun j => s.2 (π j)) = Θ (π i) η s)
    (i j : ι) :
    ∫ ω, ∫ s, Θ i (fun l k => ζ (l, k) ω) s ∂((Measure.count.tilted fun σ =>
      -hopfieldHamiltonian β (fun _ => h) (fun l k => ζ (l, k) ω) σ).prod
      (Measure.count.tilted fun σ =>
      -hopfieldHamiltonian β (fun _ => h) (fun l k => ζ (l, k) ω) σ)) ∂P =
    ∫ ω, ∫ s, Θ j (fun l k => ζ (l, k) ω) s ∂((Measure.count.tilted fun σ =>
      -hopfieldHamiltonian β (fun _ => h) (fun l k => ζ (l, k) ω) σ).prod
      (Measure.count.tilted fun σ =>
      -hopfieldHamiltonian β (fun _ => h) (fun l k => ζ (l, k) ω) σ)) ∂P := by
  classical
  let π : Equiv.Perm ι := Equiv.swap i j
  let Φ : (ι × κ → ℤˣ) → ℝ := fun a => ∫ s, Θ i (fun l k => a (l, k)) s
    ∂((Measure.count.tilted fun σ =>
      -hopfieldHamiltonian β (fun _ => h) (fun l k => a (l, k)) σ).prod
      (Measure.count.tilted fun σ => -hopfieldHamiltonian β (fun _ => h) (fun l k => a (l, k)) σ))
  have key := integral_comp_rowPerm_eq_of_pivot k₀ hmeas hpiv hind hlaw π Φ
  change ∫ ω, Φ (fun p => ζ p ω) ∂P = _
  rw [← key]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [Φ]
  rw [hopfieldGibbs_rowPerm β (fun _ => h) (fun l k => ζ (l, k) ω) π,
    Measure.map_prod_map _ _ (measurable_of_finite _) (measurable_of_finite _),
    integral_map (measurable_of_finite _).aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  exact (hΘ π i (fun l k => ζ (l, k) ω) s).trans (by simp only [π, Equiv.swap_apply_left])

/-- **Site averages, one replica.** For an equivariant observable `Θ` as in
`integral_integral_hopfieldGibbs_site_eq` and any site `i₀`,
`ν(N⁻¹ ∑ i, Θ i) = ν(Θ i₀)`. -/
theorem integral_integral_hopfieldGibbs_sum_site_eq (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ}
    (hmeas : ∀ p, Measurable (ζ p)) (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.1) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P)
    (β h : ℝ) (Θ : ι → (ι → κ → ℤˣ) → (ι → ℤˣ) → ℝ)
    (hΘ : ∀ (π : Equiv.Perm ι) i η σ,
      Θ i (fun j k => η (π j) k) (fun j => σ (π j)) = Θ (π i) η σ) (i₀ : ι) :
    ∫ ω, ∫ σ, (Fintype.card ι : ℝ)⁻¹ * ∑ i, Θ i (fun l k => ζ (l, k) ω) σ
      ∂(Measure.count.tilted fun σ =>
      -hopfieldHamiltonian β (fun _ => h) (fun l k => ζ (l, k) ω) σ) ∂P =
    ∫ ω, ∫ σ, Θ i₀ (fun l k => ζ (l, k) ω) σ ∂(Measure.count.tilted fun σ =>
      -hopfieldHamiltonian β (fun _ => h) (fun l k => ζ (l, k) ω) σ) ∂P := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos_iff.2 ⟨i₀⟩).ne'
  have hint : ∀ i, Integrable (fun ω => ∫ σ, Θ i (fun l k => ζ (l, k) ω) σ
      ∂(Measure.count.tilted fun σ =>
        -hopfieldHamiltonian β (fun _ => h) (fun l k => ζ (l, k) ω) σ)) P := fun i =>
    integrable_comp_pivot_array k₀ hpiv (fun q => (hlaw q).aemeasurable) (fun a =>
      ∫ σ, Θ i (fun l k => a (l, k)) σ ∂(Measure.count.tilted fun σ =>
        -hopfieldHamiltonian β (fun _ => h) (fun l k => a (l, k)) σ))
  simp_rw [integral_const_mul]
  simp_rw [integral_finsetSum _ fun i _ => Integrable.of_finite]
  rw [integral_finsetSum _ fun i _ => hint i]
  simp_rw [integral_integral_hopfieldGibbs_site_eq k₀ hmeas hpiv hind hlaw β h Θ hΘ _ i₀]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hN,
    one_mul]

/-- **Site averages, two replicas.** As `integral_integral_hopfieldGibbs_sum_site_eq` under the
product Gibbs measure. -/
theorem integral_integral_hopfieldGibbs_prod_sum_site_eq (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ}
    (hmeas : ∀ p, Measurable (ζ p)) (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.1) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P)
    (β h : ℝ) (Θ : ι → (ι → κ → ℤˣ) → (ι → ℤˣ) × (ι → ℤˣ) → ℝ)
    (hΘ : ∀ (π : Equiv.Perm ι) i η s,
      Θ i (fun j k => η (π j) k) (fun j => s.1 (π j), fun j => s.2 (π j)) = Θ (π i) η s)
    (i₀ : ι) :
    ∫ ω, ∫ s, (Fintype.card ι : ℝ)⁻¹ * ∑ i, Θ i (fun l k => ζ (l, k) ω) s
      ∂((Measure.count.tilted fun σ =>
      -hopfieldHamiltonian β (fun _ => h) (fun l k => ζ (l, k) ω) σ).prod
      (Measure.count.tilted fun σ =>
      -hopfieldHamiltonian β (fun _ => h) (fun l k => ζ (l, k) ω) σ)) ∂P =
    ∫ ω, ∫ s, Θ i₀ (fun l k => ζ (l, k) ω) s ∂((Measure.count.tilted fun σ =>
      -hopfieldHamiltonian β (fun _ => h) (fun l k => ζ (l, k) ω) σ).prod
      (Measure.count.tilted fun σ =>
      -hopfieldHamiltonian β (fun _ => h) (fun l k => ζ (l, k) ω) σ)) ∂P := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos_iff.2 ⟨i₀⟩).ne'
  have hint : ∀ i, Integrable (fun ω => ∫ s, Θ i (fun l k => ζ (l, k) ω) s
      ∂((Measure.count.tilted fun σ =>
        -hopfieldHamiltonian β (fun _ => h) (fun l k => ζ (l, k) ω) σ).prod
        (Measure.count.tilted fun σ =>
        -hopfieldHamiltonian β (fun _ => h) (fun l k => ζ (l, k) ω) σ))) P := fun i =>
    integrable_comp_pivot_array k₀ hpiv (fun q => (hlaw q).aemeasurable) (fun a =>
      ∫ s, Θ i (fun l k => a (l, k)) s ∂((Measure.count.tilted fun σ =>
        -hopfieldHamiltonian β (fun _ => h) (fun l k => a (l, k)) σ).prod
        (Measure.count.tilted fun σ =>
        -hopfieldHamiltonian β (fun _ => h) (fun l k => a (l, k)) σ)))
  simp_rw [integral_const_mul]
  simp_rw [integral_finsetSum _ fun i _ => Integrable.of_finite]
  rw [integral_finsetSum _ fun i _ => hint i]
  simp_rw [integral_integral_hopfieldGibbs_prod_site_eq k₀ hmeas hpiv hind hlaw β h Θ hΘ _ i₀]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hN,
    one_mul]

omit [Fintype κ] in
/-- The magnetization is invariant under permuting the sites of the patterns and the spins. -/
theorem hopfieldMagnetization_rowPerm (η : ι → κ → ℤˣ) (π : Equiv.Perm ι) (σ : ι → ℤˣ) (k : κ) :
    hopfieldMagnetization (fun i l => η (π i) l) (fun i => σ (π i)) k =
      hopfieldMagnetization η σ k := by
  rw [hopfieldMagnetization_apply, hopfieldMagnetization_apply]
  congr 1
  exact Equiv.sum_comp π fun i => (((η i k : ℤˣ) : ℤ) : ℝ) * ((σ i : ℤ) : ℝ)

omit [Fintype κ] in
/-- Splitting off the site `i₀`: `m_k(σ) = n_k(σ) + η_{i₀,k} σ_{i₀} / N` (Talagrand (4.173)), with
`n_k(σ) = N⁻¹ ∑_{i ≠ i₀} η_{i,k} σ_i` (4.172). -/
theorem hopfieldMagnetization_eq_add_site [DecidableEq ι] (η : ι → κ → ℤˣ) (σ : ι → ℤˣ) (k : κ)
    (i₀ : ι) :
    hopfieldMagnetization η σ k = (Fintype.card ι : ℝ)⁻¹ *
      ∑ i ∈ Finset.univ.filter (· ≠ i₀), (((η i k : ℤˣ) : ℤ) : ℝ) * ((σ i : ℤ) : ℝ) +
      (((η i₀ k : ℤˣ) : ℤ) : ℝ) * ((σ i₀ : ℤ) : ℝ) / Fintype.card ι := by
  rw [hopfieldMagnetization_apply, Finset.filter_ne', ← Finset.add_sum_erase _ _
    (Finset.mem_univ i₀)]
  ring

omit [Fintype κ] in
/-- The squared overlap with one pattern is a site average:
`m_k(σ) m_k(τ) = N⁻¹ ∑ i, σ_i η_{i,k} m_k(τ)`. -/
theorem hopfieldMagnetization_mul_eq_sum_site (η : ι → κ → ℤˣ) (σ τ : ι → ℤˣ) (k : κ) :
    hopfieldMagnetization η σ k * hopfieldMagnetization η τ k = (Fintype.card ι : ℝ)⁻¹ *
      ∑ i, ((σ i : ℤ) : ℝ) * ((((η i k : ℤˣ) : ℤ) : ℝ) * hopfieldMagnetization η τ k) := by
  rw [hopfieldMagnetization_apply η σ, mul_assoc, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Talagrand (4.174).** For the pivot pattern array (measurable entries), a constant field and
any site `i₀`, `μ = ν(m_{k₀}(σ)) = ν(σ_{i₀})`. -/
theorem integral_integral_hopfieldGibbs_pivot_eq (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ}
    (hmeas : ∀ p, Measurable (ζ p)) (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.1) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P)
    (β h : ℝ) (i₀ : ι) :
    ∫ ω, ∫ σ, hopfieldMagnetization (fun l k => ζ (l, k) ω) σ k₀ ∂(Measure.count.tilted fun σ =>
      -hopfieldHamiltonian β (fun _ => h) (fun l k => ζ (l, k) ω) σ) ∂P =
    ∫ ω, ∫ σ, ((σ i₀ : ℤ) : ℝ) ∂(Measure.count.tilted fun σ =>
      -hopfieldHamiltonian β (fun _ => h) (fun l k => ζ (l, k) ω) σ) ∂P := by
  have key := integral_integral_hopfieldGibbs_sum_site_eq k₀ hmeas hpiv hind hlaw β h
    (fun i _ σ => ((σ i : ℤ) : ℝ)) (fun _ _ _ _ => rfl) i₀
  refine Eq.trans ?_ key
  refine integral_congr_ae (ae_of_all _ fun ω => integral_congr_ae (ae_of_all _ fun σ => ?_))
  simp only [hopfieldMagnetization_apply, hpiv, Units.val_one, Int.cast_one, one_mul]

/-- **Talagrand (4.175).** Under the hypotheses of `integral_integral_hopfieldGibbs_pivot_eq`,
`q = ν(R_{1,2}) = ν(σ¹_{i₀} σ²_{i₀})`, with `R_{1,2} = N⁻¹ ∑ i, σ¹_i σ²_i`. -/
theorem integral_integral_hopfieldGibbs_overlap_eq (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ}
    (hmeas : ∀ p, Measurable (ζ p)) (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.1) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P)
    (β h : ℝ) (i₀ : ι) :
    ∫ ω, ∫ s, (Fintype.card ι : ℝ)⁻¹ * ∑ i, ((s.1 i : ℤ) : ℝ) * ((s.2 i : ℤ) : ℝ)
      ∂((Measure.count.tilted fun σ =>
      -hopfieldHamiltonian β (fun _ => h) (fun l k => ζ (l, k) ω) σ).prod
      (Measure.count.tilted fun σ =>
      -hopfieldHamiltonian β (fun _ => h) (fun l k => ζ (l, k) ω) σ)) ∂P =
    ∫ ω, ∫ s, ((s.1 i₀ : ℤ) : ℝ) * ((s.2 i₀ : ℤ) : ℝ) ∂((Measure.count.tilted fun σ =>
      -hopfieldHamiltonian β (fun _ => h) (fun l k => ζ (l, k) ω) σ).prod
      (Measure.count.tilted fun σ =>
      -hopfieldHamiltonian β (fun _ => h) (fun l k => ζ (l, k) ω) σ)) ∂P :=
  integral_integral_hopfieldGibbs_prod_sum_site_eq k₀ hmeas hpiv hind hlaw β h
    (fun i _ s => ((s.1 i : ℤ) : ℝ) * ((s.2 i : ℤ) : ℝ)) (fun _ _ _ _ => rfl) i₀

/-- **Talagrand (4.176).** Under the hypotheses of `integral_integral_hopfieldGibbs_pivot_eq`,
`ρ = ν(∑_{k ≠ k₀} m_k²) = (M - 1) / N + ν(σ_{i₀} ∑_{k ≠ k₀} η_{i₀,k} n_k(σ))`, with
`n_k(σ) = N⁻¹ ∑_{i ≠ i₀} η_{i,k} σ_i`. -/
theorem integral_integral_hopfieldGibbs_offPivotSq_eq [DecidableEq ι] [DecidableEq κ] (k₀ : κ)
    {ζ : ι × κ → Ω → ℤˣ} (hmeas : ∀ p, Measurable (ζ p)) (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.1) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P)
    (β h : ℝ) (i₀ : ι) :
    ∫ ω, ∫ σ, ∑ k ∈ Finset.univ.filter (· ≠ k₀),
      hopfieldMagnetization (fun l k => ζ (l, k) ω) σ k ^ 2 ∂(Measure.count.tilted fun σ =>
      -hopfieldHamiltonian β (fun _ => h) (fun l k => ζ (l, k) ω) σ) ∂P =
    ((Fintype.card κ : ℝ) - 1) / Fintype.card ι +
    ∫ ω, ∫ σ, ((σ i₀ : ℤ) : ℝ) * ∑ k ∈ Finset.univ.filter (· ≠ k₀),
      ((ζ (i₀, k) ω : ℤ) : ℝ) * ((Fintype.card ι : ℝ)⁻¹ *
        ∑ i ∈ Finset.univ.filter (· ≠ i₀), ((ζ (i, k) ω : ℤ) : ℝ) * ((σ i : ℤ) : ℝ))
      ∂(Measure.count.tilted fun σ =>
      -hopfieldHamiltonian β (fun _ => h) (fun l k => ζ (l, k) ω) σ) ∂P := by
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  have hN : N ≠ 0 := by rw [hNdef]; exact_mod_cast (Fintype.card_pos_iff.2 ⟨i₀⟩).ne'
  have hcard : ((Finset.univ.filter (· ≠ k₀)).card : ℝ) = (Fintype.card κ : ℝ) - 1 := by
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Nat.cast_sub (Fintype.card_pos_iff.2 ⟨k₀⟩), Nat.cast_one]
  let Θ : ι → (ι → κ → ℤˣ) → (ι → ℤˣ) → ℝ := fun i η σ =>
    ((σ i : ℤ) : ℝ) * ∑ k ∈ Finset.univ.filter (· ≠ k₀),
      (((η i k : ℤˣ) : ℤ) : ℝ) * hopfieldMagnetization η σ k
  have hΘ : ∀ (π : Equiv.Perm ι) i η σ,
      Θ i (fun j k => η (π j) k) (fun j => σ (π j)) = Θ (π i) η σ := fun π i η σ => by
    simp only [Θ, hopfieldMagnetization_rowPerm]
  have key := integral_integral_hopfieldGibbs_sum_site_eq k₀ hmeas hpiv hind hlaw β h Θ hΘ i₀
  -- `∑_k m_k² = N⁻¹ ∑_i Θ_i`
  have hsq : ∀ (η : ι → κ → ℤˣ) σ, ∑ k ∈ Finset.univ.filter (· ≠ k₀),
      hopfieldMagnetization η σ k ^ 2 = N⁻¹ * ∑ i, Θ i η σ := fun η σ => by
    simp only [sq, hopfieldMagnetization_mul_eq_sum_site, Θ, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum, hNdef]
  -- `Θ_{i₀} = (M - 1) / N + σ_{i₀} ∑_k η_{i₀,k} n_k`
  have hΘ₀ : ∀ ω σ, Θ i₀ (fun l k => ζ (l, k) ω) σ = ((Fintype.card κ : ℝ) - 1) / N +
      ((σ i₀ : ℤ) : ℝ) * ∑ k ∈ Finset.univ.filter (· ≠ k₀), ((ζ (i₀, k) ω : ℤ) : ℝ) *
        (N⁻¹ * ∑ i ∈ Finset.univ.filter (· ≠ i₀), ((ζ (i, k) ω : ℤ) : ℝ) * ((σ i : ℤ) : ℝ)) :=
    fun ω σ => by
    simp only [Θ, hopfieldMagnetization_eq_add_site _ σ _ i₀, ← hcard, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    rw [add_comm]
    congr 1
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 := intCast_units_mul_self (ζ (i₀, k) ω)
    have h2 := intCast_units_mul_self (σ i₀)
    rw [← hNdef]
    field_simp
    push_cast
    linear_combination (((ζ (i₀, k) ω : ℤ) : ℝ) * ((ζ (i₀, k) ω : ℤ) : ℝ)) * h2 + h1
  have hint : Integrable (fun ω => ∫ σ, ((σ i₀ : ℤ) : ℝ) * ∑ k ∈ Finset.univ.filter (· ≠ k₀),
      ((ζ (i₀, k) ω : ℤ) : ℝ) * (N⁻¹ *
        ∑ i ∈ Finset.univ.filter (· ≠ i₀), ((ζ (i, k) ω : ℤ) : ℝ) * ((σ i : ℤ) : ℝ))
      ∂(Measure.count.tilted fun σ =>
      -hopfieldHamiltonian β (fun _ => h) (fun l k => ζ (l, k) ω) σ)) P :=
    integrable_comp_pivot_array k₀ hpiv (fun q => (hlaw q).aemeasurable) (fun a =>
      ∫ σ, ((σ i₀ : ℤ) : ℝ) * ∑ k ∈ Finset.univ.filter (· ≠ k₀), ((a (i₀, k) : ℤ) : ℝ) *
        (N⁻¹ * ∑ i ∈ Finset.univ.filter (· ≠ i₀), ((a (i, k) : ℤ) : ℝ) * ((σ i : ℤ) : ℝ))
      ∂(Measure.count.tilted fun σ =>
        -hopfieldHamiltonian β (fun _ => h) (fun l k => a (l, k)) σ))
  calc _ = ∫ ω, ∫ σ, N⁻¹ * ∑ i, Θ i (fun l k => ζ (l, k) ω) σ ∂(Measure.count.tilted fun σ =>
        -hopfieldHamiltonian β (fun _ => h) (fun l k => ζ (l, k) ω) σ) ∂P :=
        integral_congr_ae (ae_of_all _ fun ω => integral_congr_ae (ae_of_all _ fun σ =>
          hsq _ σ))
    _ = _ := key
    _ = _ := by
        simp_rw [hΘ₀]
        simp_rw [integral_add (integrable_const _) Integrable.of_finite, integral_const,
          probReal_univ, one_smul]
        rw [integral_add (integrable_const _) hint, integral_const, probReal_univ, one_smul]

/-- **Talagrand (4.177).** Under the hypotheses of `integral_integral_hopfieldGibbs_pivot_eq`,
`r = ν(∑_{k ≠ k₀} m_k(σ¹) m_k(σ²)) = (M - 1) / N · ν(σ¹_{i₀} σ²_{i₀}) +
ν(σ¹_{i₀} ∑_{k ≠ k₀} η_{i₀,k} n_k(σ²))`. -/
theorem integral_integral_hopfieldGibbs_offPivotOverlap_eq [DecidableEq ι] [DecidableEq κ] (k₀ : κ)
    {ζ : ι × κ → Ω → ℤˣ} (hmeas : ∀ p, Measurable (ζ p)) (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.1) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P)
    (β h : ℝ) (i₀ : ι) :
    ∫ ω, ∫ s, ∑ k ∈ Finset.univ.filter (· ≠ k₀),
      hopfieldMagnetization (fun l k => ζ (l, k) ω) s.1 k *
        hopfieldMagnetization (fun l k => ζ (l, k) ω) s.2 k ∂((Measure.count.tilted fun σ =>
      -hopfieldHamiltonian β (fun _ => h) (fun l k => ζ (l, k) ω) σ).prod
      (Measure.count.tilted fun σ =>
      -hopfieldHamiltonian β (fun _ => h) (fun l k => ζ (l, k) ω) σ)) ∂P =
    ((Fintype.card κ : ℝ) - 1) / Fintype.card ι *
      ∫ ω, ∫ s, ((s.1 i₀ : ℤ) : ℝ) * ((s.2 i₀ : ℤ) : ℝ) ∂((Measure.count.tilted fun σ =>
      -hopfieldHamiltonian β (fun _ => h) (fun l k => ζ (l, k) ω) σ).prod
      (Measure.count.tilted fun σ =>
      -hopfieldHamiltonian β (fun _ => h) (fun l k => ζ (l, k) ω) σ)) ∂P +
    ∫ ω, ∫ s, ((s.1 i₀ : ℤ) : ℝ) * ∑ k ∈ Finset.univ.filter (· ≠ k₀),
      ((ζ (i₀, k) ω : ℤ) : ℝ) * ((Fintype.card ι : ℝ)⁻¹ *
        ∑ i ∈ Finset.univ.filter (· ≠ i₀), ((ζ (i, k) ω : ℤ) : ℝ) * ((s.2 i : ℤ) : ℝ))
      ∂((Measure.count.tilted fun σ =>
      -hopfieldHamiltonian β (fun _ => h) (fun l k => ζ (l, k) ω) σ).prod
      (Measure.count.tilted fun σ =>
      -hopfieldHamiltonian β (fun _ => h) (fun l k => ζ (l, k) ω) σ)) ∂P := by
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  have hN : N ≠ 0 := by rw [hNdef]; exact_mod_cast (Fintype.card_pos_iff.2 ⟨i₀⟩).ne'
  have hcard : ((Finset.univ.filter (· ≠ k₀)).card : ℝ) = (Fintype.card κ : ℝ) - 1 := by
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Nat.cast_sub (Fintype.card_pos_iff.2 ⟨k₀⟩), Nat.cast_one]
  let Θ : ι → (ι → κ → ℤˣ) → (ι → ℤˣ) × (ι → ℤˣ) → ℝ := fun i η s =>
    ((s.1 i : ℤ) : ℝ) * ∑ k ∈ Finset.univ.filter (· ≠ k₀),
      (((η i k : ℤˣ) : ℤ) : ℝ) * hopfieldMagnetization η s.2 k
  have hΘ : ∀ (π : Equiv.Perm ι) i η s,
      Θ i (fun j k => η (π j) k) (fun j => s.1 (π j), fun j => s.2 (π j)) = Θ (π i) η s :=
    fun π i η s => by simp only [Θ, hopfieldMagnetization_rowPerm]
  have key := integral_integral_hopfieldGibbs_prod_sum_site_eq k₀ hmeas hpiv hind hlaw β h Θ hΘ
    i₀
  have hsq : ∀ (η : ι → κ → ℤˣ) (s : (ι → ℤˣ) × (ι → ℤˣ)), ∑ k ∈ Finset.univ.filter (· ≠ k₀),
      hopfieldMagnetization η s.1 k * hopfieldMagnetization η s.2 k = N⁻¹ * ∑ i, Θ i η s :=
    fun η s => by
    simp only [hopfieldMagnetization_mul_eq_sum_site, Θ, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum, hNdef]
  have hΘ₀ : ∀ ω (s : (ι → ℤˣ) × (ι → ℤˣ)), Θ i₀ (fun l k => ζ (l, k) ω) s =
      ((Fintype.card κ : ℝ) - 1) / N * (((s.1 i₀ : ℤ) : ℝ) * ((s.2 i₀ : ℤ) : ℝ)) +
      ((s.1 i₀ : ℤ) : ℝ) * ∑ k ∈ Finset.univ.filter (· ≠ k₀), ((ζ (i₀, k) ω : ℤ) : ℝ) *
        (N⁻¹ * ∑ i ∈ Finset.univ.filter (· ≠ i₀), ((ζ (i, k) ω : ℤ) : ℝ) * ((s.2 i : ℤ) : ℝ)) :=
    fun ω s => by
    simp only [Θ, hopfieldMagnetization_eq_add_site _ s.2 _ i₀, ← hcard, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    rw [add_comm]
    congr 1
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 := intCast_units_mul_self (ζ (i₀, k) ω)
    rw [← hNdef]
    field_simp
    push_cast
    linear_combination h1
  have hint : ∀ Φ : (ι × κ → ℤˣ) → (ι → ℤˣ) × (ι → ℤˣ) → ℝ, Integrable (fun ω =>
      ∫ s, Φ (fun p => ζ p ω) s ∂((Measure.count.tilted fun σ =>
      -hopfieldHamiltonian β (fun _ => h) (fun l k => ζ (l, k) ω) σ).prod
      (Measure.count.tilted fun σ =>
      -hopfieldHamiltonian β (fun _ => h) (fun l k => ζ (l, k) ω) σ))) P := fun Φ =>
    integrable_comp_pivot_array k₀ hpiv (fun q => (hlaw q).aemeasurable) (fun a =>
      ∫ s, Φ a s ∂((Measure.count.tilted fun σ =>
        -hopfieldHamiltonian β (fun _ => h) (fun l k => a (l, k)) σ).prod
        (Measure.count.tilted fun σ =>
        -hopfieldHamiltonian β (fun _ => h) (fun l k => a (l, k)) σ)))
  calc _ = ∫ ω, ∫ s, N⁻¹ * ∑ i, Θ i (fun l k => ζ (l, k) ω) s ∂((Measure.count.tilted fun σ =>
        -hopfieldHamiltonian β (fun _ => h) (fun l k => ζ (l, k) ω) σ).prod
        (Measure.count.tilted fun σ =>
        -hopfieldHamiltonian β (fun _ => h) (fun l k => ζ (l, k) ω) σ)) ∂P :=
        integral_congr_ae (ae_of_all _ fun ω => integral_congr_ae (ae_of_all _ fun s =>
          hsq _ s))
    _ = _ := key
    _ = _ := by
        simp_rw [hΘ₀]
        simp_rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul]
        rw [integral_add ((hint fun _ s => ((s.1 i₀ : ℤ) : ℝ) * ((s.2 i₀ : ℤ) : ℝ)).const_mul _)
          (hint fun a s => ((s.1 i₀ : ℤ) : ℝ) * ∑ k ∈ Finset.univ.filter (· ≠ k₀),
            ((a (i₀, k) : ℤ) : ℝ) * (N⁻¹ *
              ∑ i ∈ Finset.univ.filter (· ≠ i₀), ((a (i, k) : ℤ) : ℝ) * ((s.2 i : ℤ) : ℝ))),
          integral_const_mul]

end SpinGlasses
