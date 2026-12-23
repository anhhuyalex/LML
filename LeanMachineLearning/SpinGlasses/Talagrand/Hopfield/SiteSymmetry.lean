/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.SiteSymmetry
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.GaussianConvolution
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

omit [Fintype ι] in
/-- If the energy `E'` at `σ ∘ π` is the energy `E` at `σ`, then the Gibbs measure of `E'` is the
image of the Gibbs measure of `E` under `σ ↦ σ ∘ π`. -/
theorem count_tilted_eq_map_comp_perm [Finite ι] {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {E E' : (ι → S) → ℝ} (π : Equiv.Perm ι)
    (hE : ∀ σ, E' (fun i => σ (π i)) = E σ) :
    Measure.count.tilted E' = (Measure.count.tilted E).map fun σ i => σ (π i) := by
  have h := map_count_tilted_equiv (π.symm.arrowCongr (Equiv.refl S)) E'
  rw [← h]
  congr 1
  exact congrArg _ (funext fun σ => (hE σ))

/-- **The Gibbs measure of the site-permuted array.** For a permutation `π` of the sites, the
Gibbs measure of the field `h ∘ π` and patterns `η (π ·)` is the image of the Gibbs measure of
`(h, η)` under `σ ↦ σ ∘ π`. -/
theorem hopfieldGibbs_rowPerm (β : ℝ) (h : ι → ℝ) (η : ι → κ → ℤˣ) (π : Equiv.Perm ι) :
    (Measure.count.tilted fun σ : ι → ℤˣ =>
      -hopfieldHamiltonian β (fun i => h (π i)) (fun i k => η (π i) k) σ) =
    (Measure.count.tilted fun σ : ι → ℤˣ => -hopfieldHamiltonian β h η σ).map
      (fun σ i => σ (π i)) :=
  count_tilted_eq_map_comp_perm π fun σ => by rw [hopfieldHamiltonian_rowPerm]

omit [Fintype κ] in
/-- The Gibbs measure for permuted vectors `x (π i)` in place of the rows of the pattern matrix is
the image of the Gibbs measure for the vectors `x i` under `σ ↦ σ ∘ π`. -/
theorem hopfieldRowGibbs_rowPerm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β : ℝ) (h : ι → ℝ) (x : ι → E) (π : Equiv.Perm ι) :
    hopfieldRowGibbs[ι, β, fun i => h (π i), fun i => x (π i)] =
      hopfieldRowGibbs[ι, β, h, x].map fun σ i => σ (π i) :=
  count_tilted_eq_map_comp_perm π fun σ => by
    rw [Equiv.sum_comp π fun i => ((σ i : ℤ) : ℝ) • x i,
      Equiv.sum_comp π fun i => h i * ((σ i : ℤ) : ℝ)]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

omit [Fintype ι] [Fintype κ] in
/-- The law of the pivot array is invariant under a permutation of the sites. -/
theorem measurePreserving_rowPerm_map_pivot_array [Finite ι] [Finite κ] (k₀ : κ)
    {ζ : ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    (π : Equiv.Perm ι) :
    MeasurePreserving (fun (a : ι × κ → ℤˣ) p => a (π p.1, p.2)) (P.map fun ω p => ζ p ω)
      (P.map fun ω p => ζ p ω) := by
  have hA := aemeasurable_pivot_array k₀ hpiv fun q => (hlaw q).aemeasurable
  have hS : Measurable fun (a : ι × κ → ℤˣ) (p : ι × κ) => a (π p.1, p.2) := .of_discrete
  have := Measure.isFiniteMeasure_map (P.map fun ω p => ζ p ω)
    fun (a : ι × κ → ℤˣ) (p : ι × κ) => a (π p.1, p.2)
  refine ⟨hS, ext_iff_measureReal_singleton.2 fun x => ?_⟩
  set g : (ι × κ → ℤˣ) → ℝ := Set.indicator {x} 1
  have h := integral_comp_rowPerm_eq_of_pivot k₀ hpiv hind hlaw π g
  rw [← integral_map (f := fun a : ι × κ → ℤˣ => g fun p => a (π p.1, p.2)) hA .of_discrete,
    ← integral_map (f := g) hA .of_discrete,
    ← integral_map (f := g) (φ := fun (a : ι × κ → ℤˣ) p => a (π p.1, p.2)) hS.aemeasurable
      .of_discrete, integral_indicator_one .of_discrete, integral_indicator_one .of_discrete] at h
  exact h

section RandomMeasure

variable {X : Type*} [MeasurableSpace X] [Finite X] [MeasurableSingletonClass X]
  {Q : Measure (ι × κ → ℤˣ)} [IsFiniteMeasure Q] {ν : (ι × κ → ℤˣ) → Measure X}
  [∀ a, IsFiniteMeasure (ν a)]

omit [Fintype κ] in
/-- **Symmetry among sites for a random measure.** Let the law `Q` of the pattern matrix `a` be
invariant under permutations of the sites, and let a permutation `π` of the sites of `a` change the
measure `ν a` to its image under a map `T π`. If `Θ i a x` is equivariant,
`Θ i (a (π ·, ·)) (T π x) = Θ (π i) a x`, then the mean of the average of `Θ` over the sites is the
mean of `Θ i₀` at any site `i₀`. For a Gibbs measure and one or two replicas, `T π` permutes the
coordinates of the configurations. -/
theorem integral_integral_sum_site_eq [Finite κ]
    (hQ : ∀ π : Equiv.Perm ι,
      MeasurePreserving (fun (a : ι × κ → ℤˣ) p => a (π p.1, p.2)) Q Q)
    {T : Equiv.Perm ι → X → X} (hν : ∀ π a, ν (fun p => a (π p.1, p.2)) = (ν a).map (T π))
    (Θ : ι → (ι × κ → ℤˣ) → X → ℝ)
    (hΘ : ∀ (π : Equiv.Perm ι) i a x, Θ i (fun p => a (π p.1, p.2)) (T π x) = Θ (π i) a x)
    (i₀ : ι) :
    ∫ a, ∫ x, (Fintype.card ι : ℝ)⁻¹ * ∑ i, Θ i a x ∂ν a ∂Q = ∫ a, ∫ x, Θ i₀ a x ∂ν a ∂Q := by
  classical
  exact integral_integral_average_eq_of_measurePreserving (fun _ _ => .of_finite) .of_finite
    fun i => ⟨_, T (Equiv.swap i₀ i), hQ (Equiv.swap i₀ i), .of_discrete, hν _, fun a x => by
      rw [hΘ, Equiv.swap_apply_left]⟩

omit [Fintype κ] in
/-- **Symmetry among sites for two replicas of a random measure.** As
`integral_integral_sum_site_eq`, for a random measure `G a` on the configurations and an observable
of two independent replicas. -/
theorem integral_integral_prod_sum_site_eq [Finite κ]
    {G : (ι × κ → ℤˣ) → Measure (ι → ℤˣ)} [∀ a, IsFiniteMeasure (G a)]
    (hQ : ∀ π : Equiv.Perm ι,
      MeasurePreserving (fun (a : ι × κ → ℤˣ) p => a (π p.1, p.2)) Q Q)
    (hG : ∀ (π : Equiv.Perm ι) a, G (fun p => a (π p.1, p.2)) = (G a).map fun σ i => σ (π i))
    (Θ : ι → (ι × κ → ℤˣ) → (ι → ℤˣ) × (ι → ℤˣ) → ℝ)
    (hΘ : ∀ (π : Equiv.Perm ι) i a s, Θ i (fun p => a (π p.1, p.2))
      (fun j => s.1 (π j), fun j => s.2 (π j)) = Θ (π i) a s) (i₀ : ι) :
    ∫ a, ∫ s, (Fintype.card ι : ℝ)⁻¹ * ∑ i, Θ i a s ∂(G a).prod (G a) ∂Q =
      ∫ a, ∫ s, Θ i₀ a s ∂(G a).prod (G a) ∂Q :=
  integral_integral_sum_site_eq (ν := fun a => (G a).prod (G a)) hQ
    (T := fun π s => (fun j => s.1 (π j), fun j => s.2 (π j)))
    (fun π a => by
      rw [hG, Measure.map_prod_map _ _ .of_discrete .of_discrete]
      rfl) Θ hΘ i₀

end RandomMeasure

/-- **Site averages, one replica.** For the pivot pattern array, a constant field, an observable
`Θ i η σ` that is equivariant under permutations of the sites (`Θ i (η (π ·)) (σ ∘ π) =
Θ (π i) η σ`) and any site `i₀`, `ν(N⁻¹ ∑ i, Θ i) = ν(Θ i₀)`. -/
theorem integral_integral_hopfieldGibbs_sum_site_eq (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ}
    (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    (β h : ℝ) (Θ : ι → (ι → κ → ℤˣ) → (ι → ℤˣ) → ℝ)
    (hΘ : ∀ (π : Equiv.Perm ι) i η σ,
      Θ i (fun j k => η (π j) k) (fun j => σ (π j)) = Θ (π i) η σ) (i₀ : ι) :
    ∫ ω, ∫ σ, (Fintype.card ι : ℝ)⁻¹ * ∑ i, Θ i (fun l k => ζ (l, k) ω) σ
      ∂(Measure.count.tilted fun σ =>
      -hopfieldHamiltonian β (fun _ => h) (fun l k => ζ (l, k) ω) σ) ∂P =
    ∫ ω, ∫ σ, Θ i₀ (fun l k => ζ (l, k) ω) σ ∂(Measure.count.tilted fun σ =>
      -hopfieldHamiltonian β (fun _ => h) (fun l k => ζ (l, k) ω) σ) ∂P := by
  have hA := aemeasurable_pivot_array k₀ hpiv fun q => (hlaw q).aemeasurable
  have key := integral_integral_sum_site_eq (Q := P.map fun ω p => ζ p ω)
    (ν := fun a => Measure.count.tilted fun σ : ι → ℤˣ =>
      -hopfieldHamiltonian β (fun _ => h) (fun l k => a (l, k)) σ)
    (measurePreserving_rowPerm_map_pivot_array k₀ hpiv hind hlaw)
    (fun π a => hopfieldGibbs_rowPerm β (fun _ => h) (fun l k => a (l, k)) π)
    (fun i a => Θ i fun l k => a (l, k)) (fun π i a σ => hΘ π i (fun l k => a (l, k)) σ) i₀
  rwa [integral_map hA .of_discrete, integral_map hA .of_discrete] at key

/-- **Site averages, two replicas.** As `integral_integral_hopfieldGibbs_sum_site_eq` under the
product Gibbs measure. -/
theorem integral_integral_hopfieldGibbs_prod_sum_site_eq (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ}
    (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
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
  have hA := aemeasurable_pivot_array k₀ hpiv fun q => (hlaw q).aemeasurable
  have key := integral_integral_prod_sum_site_eq (Q := P.map fun ω p => ζ p ω)
    (G := fun a => Measure.count.tilted fun σ : ι → ℤˣ =>
      -hopfieldHamiltonian β (fun _ => h) (fun l k => a (l, k)) σ)
    (measurePreserving_rowPerm_map_pivot_array k₀ hpiv hind hlaw)
    (fun π a => hopfieldGibbs_rowPerm β (fun _ => h) (fun l k => a (l, k)) π)
    (fun i a => Θ i fun l k => a (l, k)) (fun π i a s => hΘ π i (fun l k => a (l, k)) s) i₀
  rwa [integral_map hA .of_discrete, integral_map hA .of_discrete] at key

/-- **Symmetry among sites, one replica.** For an observable as in
`integral_integral_hopfieldGibbs_sum_site_eq`, the disorder average of its Gibbs average does not
depend on the site `i`. -/
theorem integral_integral_hopfieldGibbs_site_eq (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ}
    (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    (β h : ℝ) (Θ : ι → (ι → κ → ℤˣ) → (ι → ℤˣ) → ℝ)
    (hΘ : ∀ (π : Equiv.Perm ι) i η σ,
      Θ i (fun j k => η (π j) k) (fun j => σ (π j)) = Θ (π i) η σ) (i j : ι) :
    ∫ ω, ∫ σ, Θ i (fun l k => ζ (l, k) ω) σ ∂(Measure.count.tilted fun σ =>
      -hopfieldHamiltonian β (fun _ => h) (fun l k => ζ (l, k) ω) σ) ∂P =
    ∫ ω, ∫ σ, Θ j (fun l k => ζ (l, k) ω) σ ∂(Measure.count.tilted fun σ =>
      -hopfieldHamiltonian β (fun _ => h) (fun l k => ζ (l, k) ω) σ) ∂P :=
  (integral_integral_hopfieldGibbs_sum_site_eq k₀ hpiv hind hlaw β h Θ hΘ i).symm.trans
    (integral_integral_hopfieldGibbs_sum_site_eq k₀ hpiv hind hlaw β h Θ hΘ j)

/-- **Symmetry among sites, two replicas.** As `integral_integral_hopfieldGibbs_site_eq`, for an
equivariant observable of two replicas averaged under the product Gibbs measure. -/
theorem integral_integral_hopfieldGibbs_prod_site_eq (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ}
    (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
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
      -hopfieldHamiltonian β (fun _ => h) (fun l k => ζ (l, k) ω) σ)) ∂P :=
  (integral_integral_hopfieldGibbs_prod_sum_site_eq k₀ hpiv hind hlaw β h Θ hΘ i).symm.trans
    (integral_integral_hopfieldGibbs_prod_sum_site_eq k₀ hpiv hind hlaw β h Θ hΘ j)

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

/-- **Talagrand (4.174).** For the pivot pattern array, a constant field and
any site `i₀`, `μ = ν(m_{k₀}(σ)) = ν(σ_{i₀})`. -/
theorem integral_integral_hopfieldGibbs_pivot_eq (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ}
    (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    (β h : ℝ) (i₀ : ι) :
    ∫ ω, ∫ σ, hopfieldMagnetization (fun l k => ζ (l, k) ω) σ k₀ ∂(Measure.count.tilted fun σ =>
      -hopfieldHamiltonian β (fun _ => h) (fun l k => ζ (l, k) ω) σ) ∂P =
    ∫ ω, ∫ σ, ((σ i₀ : ℤ) : ℝ) ∂(Measure.count.tilted fun σ =>
      -hopfieldHamiltonian β (fun _ => h) (fun l k => ζ (l, k) ω) σ) ∂P := by
  have key := integral_integral_hopfieldGibbs_sum_site_eq k₀ hpiv hind hlaw β h
    (fun i _ σ => ((σ i : ℤ) : ℝ)) (fun _ _ _ _ => rfl) i₀
  refine Eq.trans ?_ key
  refine integral_congr_ae (ae_of_all _ fun ω => integral_congr_ae (ae_of_all _ fun σ => ?_))
  simp only [hopfieldMagnetization_apply, hpiv, Units.val_one, Int.cast_one, one_mul]

/-- **Talagrand (4.175).** Under the hypotheses of `integral_integral_hopfieldGibbs_pivot_eq`,
`q = ν(R_{1,2}) = ν(σ¹_{i₀} σ²_{i₀})`, with `R_{1,2} = N⁻¹ ∑ i, σ¹_i σ²_i`. -/
theorem integral_integral_hopfieldGibbs_overlap_eq (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ}
    (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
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
  integral_integral_hopfieldGibbs_prod_sum_site_eq k₀ hpiv hind hlaw β h
    (fun i _ s => ((s.1 i : ℤ) : ℝ) * ((s.2 i : ℤ) : ℝ)) (fun _ _ _ _ => rfl) i₀

omit [Fintype ι] in
/-- The number of patterns other than `k₀`. -/
theorem card_filter_ne_eq [DecidableEq κ] (k₀ : κ) :
    ((Finset.univ.filter (· ≠ k₀)).card : ℝ) = Fintype.card κ - 1 := by
  rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Nat.cast_sub (Fintype.card_pos_iff.2 ⟨k₀⟩), Nat.cast_one]

/-- The noise overlap `∑_{k ≠ k₀} m_k(σ) m_k(τ)` is the average of
`σ_i ∑_{k ≠ k₀} η_{i,k} m_k(τ)` over the sites `i`. -/
private theorem sum_magnetization_mul_eq_sum_site [DecidableEq κ] (k₀ : κ) (η : ι → κ → ℤˣ)
    (σ τ : ι → ℤˣ) :
    ∑ k ∈ Finset.univ.filter (· ≠ k₀), hopfieldMagnetization η σ k * hopfieldMagnetization η τ k =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, ((σ i : ℤ) : ℝ) * ∑ k ∈ Finset.univ.filter (· ≠ k₀),
        (((η i k : ℤˣ) : ℤ) : ℝ) * hopfieldMagnetization η τ k := by
  simp only [hopfieldMagnetization_mul_eq_sum_site, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

/-- The term of the site `i₀` in `sum_magnetization_mul_eq_sum_site`, with the site `i₀` taken out
of the magnetizations. -/
private theorem spin_mul_sum_magnetization_eq [DecidableEq ι] [DecidableEq κ] (k₀ : κ)
    (η : ι → κ → ℤˣ) (σ τ : ι → ℤˣ) (i₀ : ι) :
    ((σ i₀ : ℤ) : ℝ) * ∑ k ∈ Finset.univ.filter (· ≠ k₀),
        (((η i₀ k : ℤˣ) : ℤ) : ℝ) * hopfieldMagnetization η τ k =
      ((Fintype.card κ : ℝ) - 1) / Fintype.card ι * (((σ i₀ : ℤ) : ℝ) * ((τ i₀ : ℤ) : ℝ)) +
        ((σ i₀ : ℤ) : ℝ) * ∑ k ∈ Finset.univ.filter (· ≠ k₀), (((η i₀ k : ℤˣ) : ℤ) : ℝ) *
          ((Fintype.card ι : ℝ)⁻¹ * ∑ i ∈ Finset.univ.filter (· ≠ i₀),
            (((η i k : ℤˣ) : ℤ) : ℝ) * ((τ i : ℤ) : ℝ)) := by
  have h (k : κ) : (((η i₀ k : ℤˣ) : ℤ) : ℝ) * hopfieldMagnetization η τ k =
      ((τ i₀ : ℤ) : ℝ) / Fintype.card ι + (((η i₀ k : ℤˣ) : ℤ) : ℝ) * ((Fintype.card ι : ℝ)⁻¹ *
        ∑ i ∈ Finset.univ.filter (· ≠ i₀), (((η i k : ℤˣ) : ℤ) : ℝ) * ((τ i : ℤ) : ℝ)) := by
    rw [hopfieldMagnetization_eq_add_site η τ k i₀]
    linear_combination ((τ i₀ : ℤ) : ℝ) / Fintype.card ι *
      Int.cast_units_mul_self (R := ℝ) (η i₀ k)
  simp only [h, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, card_filter_ne_eq]
  ring

/-- **Talagrand (4.176).** Under the hypotheses of `integral_integral_hopfieldGibbs_pivot_eq`,
`ρ = ν(∑_{k ≠ k₀} m_k²) = (M - 1) / N + ν(σ_{i₀} ∑_{k ≠ k₀} η_{i₀,k} n_k(σ))`, with
`n_k(σ) = N⁻¹ ∑_{i ≠ i₀} η_{i,k} σ_i`. -/
theorem integral_integral_hopfieldGibbs_offPivotSq_eq [DecidableEq ι] [DecidableEq κ] (k₀ : κ)
    {ζ : ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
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
  have key := integral_integral_hopfieldGibbs_sum_site_eq k₀ hpiv hind hlaw β h
    (fun i η σ => ((σ i : ℤ) : ℝ) * ∑ k ∈ Finset.univ.filter (· ≠ k₀),
      (((η i k : ℤˣ) : ℤ) : ℝ) * hopfieldMagnetization η σ k)
    (fun π i η σ => by simp only [hopfieldMagnetization_rowPerm]) i₀
  have hint := integrable_comp_pivot_array k₀ hpiv (fun q => (hlaw q).aemeasurable) (P := P)
    fun a => ∫ σ, ((σ i₀ : ℤ) : ℝ) * ∑ k ∈ Finset.univ.filter (· ≠ k₀), ((a (i₀, k) : ℤ) : ℝ) *
        ((Fintype.card ι : ℝ)⁻¹ * ∑ i ∈ Finset.univ.filter (· ≠ i₀),
          ((a (i, k) : ℤ) : ℝ) * ((σ i : ℤ) : ℝ))
      ∂(Measure.count.tilted fun σ => -hopfieldHamiltonian β (fun _ => h) (fun l k => a (l, k)) σ)
  have e (ω : Ω) (σ : ι → ℤˣ) :=
    spin_mul_sum_magnetization_eq k₀ (fun l k => ζ (l, k) ω) σ σ i₀
  simp only [← sum_magnetization_mul_eq_sum_site, e, ← sq, Int.units_cast_sq, mul_one] at key
  rw [key]
  simp_rw [integral_add (integrable_const _) Integrable.of_finite, integral_const,
    probReal_univ, one_smul]
  rw [integral_add (integrable_const _) hint, integral_const, probReal_univ, one_smul]

/-- **Talagrand (4.177).** Under the hypotheses of `integral_integral_hopfieldGibbs_pivot_eq`,
`r = ν(∑_{k ≠ k₀} m_k(σ¹) m_k(σ²)) = (M - 1) / N · ν(σ¹_{i₀} σ²_{i₀}) +
ν(σ¹_{i₀} ∑_{k ≠ k₀} η_{i₀,k} n_k(σ²))`. -/
theorem integral_integral_hopfieldGibbs_offPivotOverlap_eq [DecidableEq ι] [DecidableEq κ] (k₀ : κ)
    {ζ : ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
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
  have key := integral_integral_hopfieldGibbs_prod_sum_site_eq k₀ hpiv hind hlaw β h
    (fun i η s => ((s.1 i : ℤ) : ℝ) * ∑ k ∈ Finset.univ.filter (· ≠ k₀),
      (((η i k : ℤˣ) : ℤ) : ℝ) * hopfieldMagnetization η s.2 k)
    (fun π i η s => by simp only [hopfieldMagnetization_rowPerm]) i₀
  have hint (Φ : (ι × κ → ℤˣ) → (ι → ℤˣ) × (ι → ℤˣ) → ℝ) :=
    integrable_comp_pivot_array k₀ hpiv (fun q => (hlaw q).aemeasurable) (P := P) fun a =>
      ∫ s, Φ a s ∂((Measure.count.tilted fun σ =>
        -hopfieldHamiltonian β (fun _ => h) (fun l k => a (l, k)) σ).prod
        (Measure.count.tilted fun σ =>
        -hopfieldHamiltonian β (fun _ => h) (fun l k => a (l, k)) σ))
  have e (ω : Ω) (s : (ι → ℤˣ) × (ι → ℤˣ)) :=
    spin_mul_sum_magnetization_eq k₀ (fun l k => ζ (l, k) ω) s.1 s.2 i₀
  simp only [← sum_magnetization_mul_eq_sum_site, e] at key
  rw [key]
  simp_rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul]
  rw [integral_add ((hint fun _ s => ((s.1 i₀ : ℤ) : ℝ) * ((s.2 i₀ : ℤ) : ℝ)).const_mul _)
    (hint fun a s => ((s.1 i₀ : ℤ) : ℝ) * ∑ k ∈ Finset.univ.filter (· ≠ k₀),
      ((a (i₀, k) : ℤ) : ℝ) * ((Fintype.card ι : ℝ)⁻¹ *
        ∑ i ∈ Finset.univ.filter (· ≠ i₀), ((a (i, k) : ℤ) : ℝ) * ((s.2 i : ℤ) : ℝ))),
    integral_const_mul]

end SpinGlasses
