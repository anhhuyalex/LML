/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.SpinIndependence
public import LeanMachineLearning.ForMathlib.Combinatorics.ClauseTupleComparison
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiCoordinateMaps
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.MapPrecompInvariant
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaTransport

/-!
# Exchangeability of the sites of the diluted model

Talagrand's proof of Theorem 6.7.8 uses the "symmetry among sites" (6.199), (6.207): the law of the
Gibbs measure of the diluted model is invariant under permutations of the sites. A permutation `π`
of the sites relabels the clauses (`clauseEquiv`), but the sorted order of the relabelled clause
`π I` differs from the relabelled sorted order of `I` by a permutation `slotPerm π I` of the `p`
slots (`comp_orderEmbOfFin_clauseEquiv`), so the equivariance holds only if the law of the marks
`θ` is invariant under permutations of the slots (the counterexample `θ(x₁, x₂) = -a|x₁|` is in
Remark `rem:sg-tal:errata-6220-symmetry`).

The hypothesis is the coupling form `MarkLawSymmetric`: for every permutation `ρ` of the slots
there is a `ν`-preserving map `Φ` of the marks with `θ (Φ t) = θ t ∘ ρ`. It implies the function
law form `ν.map (t ↦ θ t ∘ ρ) = ν.map θ` (`MarkLawSymmetric.map_eq`), and the converse holds on the
canonical model of the marks `T' = ((Fin p → X) → ℝ)`, `θ' = id`, `ν' = ν.map θ`
(`markLawSymmetric_canonical`).

## Main declarations

* `SpinGlasses.clauseEquiv`, `SpinGlasses.slotPerm`: the action on the clauses and the slot
  permutation.
* `SpinGlasses.permuteDisorder`: the relabelled disorder, with the marks of every clause
  transported; `SpinGlasses.measurePreserving_permuteDisorder` and
  `SpinGlasses.dilutedGibbs_permuteDisorder` are its two properties.
* `SpinGlasses.MarkLawSymmetric`: the symmetry hypothesis on the marks.
* `SpinGlasses.MarkLawSymmetric.exists_measurePreserving_dilutedGibbs`: equivariance of the
  disorder and the Gibbs measure.
* `SpinGlasses.MarkLawSymmetric.map_map_eval_dilutedGibbs_eq`: the law of the Gibbs marginal of one
  site does not depend on the site (the law `μ_N` of the book).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Function
open scoped NNReal

namespace SpinGlasses

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {p : ℕ}

/-- The action of a permutation of the sites on the clauses (the `p`-subsets of the sites). -/
def clauseEquiv (π : Equiv.Perm ι) :
    {I : Finset ι // I.card = p} ≃ {I : Finset ι // I.card = p} :=
  (Equiv.finsetCongr π).subtypeEquiv fun I => by
    simp [Equiv.finsetCongr_apply]

omit [Fintype ι] [LinearOrder ι] in
/-- The relabelled clause is the image of the clause. -/
theorem coe_clauseEquiv (π : Equiv.Perm ι) (I : {I : Finset ι // I.card = p}) :
    (clauseEquiv π I).1 = I.1.map π.toEmbedding := rfl

omit [Fintype ι] in
/-- The increasing enumeration of the relabelled clause is the relabelled increasing enumeration
of the clause up to a permutation of the `p` slots. -/
theorem exists_perm_comp_orderEmbOfFin_clauseEquiv (π : Equiv.Perm ι)
    (I : {I : Finset ι // I.card = p}) :
    ∃ ρ : Equiv.Perm (Fin p), π ∘ I.1.orderEmbOfFin I.2 =
      (clauseEquiv π I).1.orderEmbOfFin (clauseEquiv π I).2 ∘ ρ := by
  refine Finset.exists_perm_orderEmbOfFin_comp (clauseEquiv π I).2 ?_ fun k => ?_
  · exact π.injective.comp (I.1.orderEmbOfFin I.2).injective
  · rw [coe_clauseEquiv]
    exact Finset.mem_map_of_mem _ (Finset.orderEmbOfFin_mem _ _ _)

/-- The permutation of the `p` slots that compares the increasing enumeration of the relabelled
clause with the relabelled enumeration. -/
noncomputable def slotPerm (π : Equiv.Perm ι) (I : {I : Finset ι // I.card = p}) :
    Equiv.Perm (Fin p) :=
  (exists_perm_comp_orderEmbOfFin_clauseEquiv π I).choose

omit [Fintype ι] in
/-- The defining property of `slotPerm`. -/
theorem comp_orderEmbOfFin_clauseEquiv (π : Equiv.Perm ι) (I : {I : Finset ι // I.card = p}) :
    π ∘ I.1.orderEmbOfFin I.2 =
      (clauseEquiv π I).1.orderEmbOfFin (clauseEquiv π I).2 ∘ slotPerm π I :=
  (exists_perm_comp_orderEmbOfFin_clauseEquiv π I).choose_spec

variable {T : Type*}

/-- Relabel the sites of a disorder by `π` and transport the marks of each clause `I` by
`Φ (slotPerm π I)`: the clause `π I` receives the count of `I` and the transported marks. -/
noncomputable def permuteDisorder (π : Equiv.Perm ι) (Φ : Equiv.Perm (Fin p) → T → T)
    (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) :
    {I : Finset ι // I.card = p} → ℕ × (ℕ → T) := fun J =>
  ((ω ((clauseEquiv π).symm J)).1,
    fun k => Φ (slotPerm π ((clauseEquiv π).symm J)) ((ω ((clauseEquiv π).symm J)).2 k))

/-- **The energy is equivariant under the relabelling of the sites**, when the marks are
transported by maps `Φ ρ` with `θ (Φ ρ t) = θ t ∘ ρ`. -/
theorem dilutedEnergy_permuteDisorder {X : Type*} (π : Equiv.Perm ι) {θ : T → (Fin p → X) → ℝ}
    (Φ : Equiv.Perm (Fin p) → T → T) (hΦ : ∀ ρ t s, θ (Φ ρ t) s = θ t (s ∘ ρ))
    (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) (σ : ι → X) :
    dilutedEnergy p θ (fun J => (permuteDisorder π Φ ω J).1)
        (fun J => (permuteDisorder π Φ ω J).2) (σ ∘ π.symm) =
      dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2) σ := by
  simp only [dilutedEnergy]
  rw [← (clauseEquiv π).sum_comp]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr (by simp [permuteDisorder]) fun k _ => ?_
  simp only [permuteDisorder, Equiv.symm_apply_apply, hΦ]
  congr 1
  funext m
  have := congrFun (comp_orderEmbOfFin_clauseEquiv π I) m
  simp only [comp_apply] at this ⊢
  rw [← this]
  simp

variable [MeasurableSpace T]

/-- **The relabelled disorder has the same law**, if the transports `Φ ρ` preserve the law of the
marks: the clauses are relabelled by `clauseEquiv π` (a measure preserving reindexing of the
independent clauses) and the marks of each clause are transported by a map preserving `ν`. -/
theorem measurePreserving_permuteDisorder (π : Equiv.Perm ι) (ν : Measure T)
    [IsProbabilityMeasure ν] (lam : ℝ≥0) {Φ : Equiv.Perm (Fin p) → T → T}
    (hΦ : ∀ ρ, MeasurePreserving (Φ ρ) ν ν) :
    MeasurePreserving (permuteDisorder π Φ) (dilutedDisorder ι p ν lam)
      (dilutedDisorder ι p ν lam) := by
  have hg : ∀ ρ : Equiv.Perm (Fin p), MeasurePreserving
      (fun a : ℕ × (ℕ → T) => (a.1, fun k : ℕ => Φ ρ (a.2 k)))
      ((poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))
      ((poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) := fun ρ => by
    have h2 : MeasurePreserving (fun (t : ℕ → T) (k : ℕ) => Φ ρ (t k))
        (Measure.infinitePi fun _ : ℕ => ν) (Measure.infinitePi fun _ : ℕ => ν) :=
      ⟨measurable_pi_iff.2 fun k => (hΦ ρ).measurable.comp (measurable_pi_apply k), by
        rw [Measure.infinitePi_map_pi (μ := fun _ : ℕ => ν) (f := fun _ => Φ ρ)
          (fun _ => (hΦ ρ).measurable)]
        simp only [(hΦ ρ).map_eq]⟩
    exact (MeasurePreserving.id (poissonMeasure lam)).prod h2
  exact measurePreserving_pi_reindex _ (clauseEquiv π) (B := ℕ × (ℕ → T))
    (f := fun I a => (a.1, fun k : ℕ => Φ (slotPerm π I) (a.2 k))) fun I => hg _

omit [MeasurableSpace T] in
/-- **The Gibbs measure is equivariant under the relabelling of the sites**, for an arbitrary
σ-finite reference measure `η` on the spin space: the tilted product measure of the relabelled
disorder is the image of the tilted product measure of the disorder under `σ ↦ σ ∘ π⁻¹`. -/
theorem tilted_pi_dilutedEnergy_permuteDisorder {X : Type*} [MeasurableSpace X] (η : Measure X)
    [SigmaFinite η] {θ : T → (Fin p → X) → ℝ} (π : Equiv.Perm ι)
    (Φ : Equiv.Perm (Fin p) → T → T) (hΦ : ∀ ρ t s, θ (Φ ρ t) s = θ t (s ∘ ρ))
    (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) :
    (Measure.pi fun _ : ι => η).tilted (dilutedEnergy p θ
        (fun J => (permuteDisorder π Φ ω J).1) (fun J => (permuteDisorder π Φ ω J).2)) =
      ((Measure.pi fun _ : ι => η).tilted
        (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))).map (fun σ => σ ∘ π.symm) := by
  have hmp : MeasurePreserving (MeasurableEquiv.arrowCongr' π (MeasurableEquiv.refl X))
      (Measure.pi fun _ : ι => η) (Measure.pi fun _ : ι => η) :=
    measurePreserving_comp_equiv_symm η π
  exact tilted_eq_map_of_comp_equiv (MeasurableEquiv.arrowCongr' π (MeasurableEquiv.refl X)) hmp
    (fun σ => dilutedEnergy_permuteDisorder π Φ hΦ ω σ)

omit [MeasurableSpace T] in
/-- The Gaussian case of `tilted_pi_dilutedEnergy_permuteDisorder`: the Gibbs measure of the
relabelled disorder is the image of the Gibbs measure under `σ ↦ σ ∘ π⁻¹`. -/
theorem dilutedGibbs_permuteDisorder {θ : T → (Fin p → ℝ) → ℝ}
    (π : Equiv.Perm ι) (Φ : Equiv.Perm (Fin p) → T → T) (hΦ : ∀ ρ t s, θ (Φ ρ t) s = θ t (s ∘ ρ))
    (w : ℝ≥0) (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) :
    dilutedGibbs p θ w (permuteDisorder π Φ ω) =
      (dilutedGibbs p θ w ω).map (fun σ => σ ∘ π.symm) :=
  tilted_pi_dilutedEnergy_permuteDisorder (gaussianReal 0 w) π Φ hΦ ω

/-- **The law of the marks is invariant under permutations of the slots** (the symmetry among the
sites that the book uses in (6.199) without stating it): for every permutation `ρ` of the `p`
slots there is a `ν`-preserving map `Φ` of the marks with `θ (Φ t) = θ t ∘ ρ`. -/
def MarkLawSymmetric {X : Type*} (p : ℕ) (θ : T → (Fin p → X) → ℝ) (ν : Measure T) : Prop :=
  ∀ ρ : Equiv.Perm (Fin p), ∃ Φ : T → T, MeasurePreserving Φ ν ν ∧ ∀ t s, θ (Φ t) s = θ t (s ∘ ρ)

/-- The coupling form of the symmetry implies the function law form: `t ↦ θ t ∘ ρ` has the same
law as `θ`. -/
theorem MarkLawSymmetric.map_eq {X : Type*} {θ : T → (Fin p → X) → ℝ} {ν : Measure T}
    (h : MarkLawSymmetric p θ ν) (hθ : Measurable θ) (ρ : Equiv.Perm (Fin p)) :
    ν.map (fun t s => θ t (s ∘ ρ)) = ν.map θ := by
  obtain ⟨Φ, hΦ, hθΦ⟩ := h ρ
  have : (fun t s => θ t (s ∘ ρ)) = θ ∘ Φ := funext fun t => funext fun s => (hθΦ t s).symm
  rw [this, ← Measure.map_map hθ hΦ.measurable, hΦ.map_eq]

/-- **The function law form of the symmetry gives the coupling form on the canonical model**:
if `ν.map (t ↦ θ t ∘ ρ) = ν.map θ` for every permutation `ρ` of the slots, the marks `T' = ((Fin p
→ X) → ℝ)` with the law `ν.map θ` and the evaluation `θ' = id` satisfy `MarkLawSymmetric`. The
coupling form need not hold on the original `T` (see the plan, Pass 8b). -/
theorem markLawSymmetric_canonical {X : Type*} {θ : T → (Fin p → X) → ℝ} {ν : Measure T}
    (hθ : AEMeasurable θ ν) (h : ∀ ρ : Equiv.Perm (Fin p), ν.map (fun t s => θ t (s ∘ ρ)) =
      ν.map θ) :
    MarkLawSymmetric p (fun f : (Fin p → X) → ℝ => f) (ν.map θ) := fun ρ =>
  ⟨fun f s => f (s ∘ ρ), measurePreserving_precomp_map_of_map_eq hθ (· ∘ ρ) (h ρ),
    fun _ _ => rfl⟩

/-- **Equivariance of the disorder and of the Gibbs measure under the permutations of the
sites.** If the law of the marks is symmetric, then for every permutation `π` of the sites there
is a measure preserving map `Ψ` of the disorder such that the tilted product measure (with an
arbitrary σ-finite reference measure `η`) of `Ψ ω` is the image of that of `ω` under
`σ ↦ σ ∘ π⁻¹`. -/
theorem MarkLawSymmetric.exists_measurePreserving_tilted_pi {X : Type*} [MeasurableSpace X]
    {θ : T → (Fin p → X) → ℝ} {ν : Measure T} [IsProbabilityMeasure ν]
    (h : MarkLawSymmetric p θ ν) (η : Measure X) [SigmaFinite η] (π : Equiv.Perm ι) (lam : ℝ≥0) :
    ∃ Ψ : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) →
        ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)),
      MeasurePreserving Ψ (dilutedDisorder ι p ν lam) (dilutedDisorder ι p ν lam) ∧
      ∀ ω, (Measure.pi fun _ : ι => η).tilted (dilutedEnergy p θ (fun I => (Ψ ω I).1)
          (fun I => (Ψ ω I).2)) = ((Measure.pi fun _ : ι => η).tilted
          (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))).map (fun σ => σ ∘ π.symm) := by
  choose Φ hΦm hΦ using h
  exact ⟨permuteDisorder π Φ, measurePreserving_permuteDisorder π ν lam hΦm,
    tilted_pi_dilutedEnergy_permuteDisorder η π Φ hΦ⟩

/-- The Gaussian case of `MarkLawSymmetric.exists_measurePreserving_tilted_pi`: equivariance of the
disorder and of the Gibbs measure `dilutedGibbs` under the permutations of the sites. -/
theorem MarkLawSymmetric.exists_measurePreserving_dilutedGibbs {θ : T → (Fin p → ℝ) → ℝ}
    {ν : Measure T} [IsProbabilityMeasure ν] (h : MarkLawSymmetric p θ ν) (π : Equiv.Perm ι)
    (lam w : ℝ≥0) :
    ∃ Ψ : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) →
        ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)),
      MeasurePreserving Ψ (dilutedDisorder ι p ν lam) (dilutedDisorder ι p ν lam) ∧
      ∀ ω, dilutedGibbs p θ w (Ψ ω) = (dilutedGibbs p θ w ω).map (fun σ => σ ∘ π.symm) :=
  h.exists_measurePreserving_tilted_pi (gaussianReal 0 w) π lam

/-- The Gibbs marginal of a fixed site is a measurable function of the disorder (no integrability
of the energy is needed: `Measure.measurable_tilted`). -/
theorem measurable_map_eval_dilutedGibbs {θ : T → (Fin p → ℝ) → ℝ} {w : ℝ≥0}
    (hθm : Measurable (uncurry θ)) (x : ι) :
    Measurable fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      (dilutedGibbs p θ w ω).map (fun σ => σ x) :=
  (Measure.measurable_map _ (measurable_pi_apply x)).comp
    (Measure.measurable_tilted _ (measurable_dilutedEnergy_prod_disorder hθm))

/-- **The law `μ_N` of the Gibbs marginal of one site does not depend on the site.** Under the
symmetry of the marks, the random probability measure `(dilutedGibbs ω).map (σ ↦ σ x)` has the same
law for every site `x`. -/
theorem MarkLawSymmetric.map_map_eval_dilutedGibbs_eq {θ : T → (Fin p → ℝ) → ℝ} {ν : Measure T}
    [IsProbabilityMeasure ν] (h : MarkLawSymmetric p θ ν) (hθm : Measurable (uncurry θ))
    (lam w : ℝ≥0) (x x' : ι) :
    (dilutedDisorder ι p ν lam).map (fun ω => (dilutedGibbs p θ w ω).map (fun σ => σ x')) =
      (dilutedDisorder ι p ν lam).map (fun ω => (dilutedGibbs p θ w ω).map (fun σ => σ x)) := by
  obtain ⟨Ψ, hΨ, hG⟩ := h.exists_measurePreserving_dilutedGibbs (Equiv.swap x x') lam w
  have hκ := measurable_map_eval_dilutedGibbs (w := w) hθm x'
  have : (fun ω => (dilutedGibbs p θ w (Ψ ω)).map (fun σ => σ x')) =
      fun ω => (dilutedGibbs p θ w ω).map (fun σ => σ x) := funext fun ω => by
    have hf : Measurable (fun σ : ι → ℝ => σ ∘ (Equiv.swap x x').symm) :=
      measurable_pi_iff.2 fun i => measurable_pi_apply ((Equiv.swap x x').symm i)
    rw [hG, Measure.map_map (measurable_pi_apply x') hf]
    congr 1
    funext σ
    simp [Function.comp_apply]
  calc (dilutedDisorder ι p ν lam).map (fun ω => (dilutedGibbs p θ w ω).map (fun σ => σ x'))
      = ((dilutedDisorder ι p ν lam).map Ψ).map
          (fun ω => (dilutedGibbs p θ w ω).map (fun σ => σ x')) := by rw [hΨ.map_eq]
    _ = _ := by
        rw [Measure.map_map hκ hΨ.measurable]
        exact congrArg (fun f => (dilutedDisorder ι p ν lam).map f) this

end SpinGlasses
