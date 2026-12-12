/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousSpinTransportLimit
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.DilutedPressureOrderIso
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEquivariance
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiCoordinateMaps

/-!
# Relabelling the sites of the diluted model by an order isomorphism

The diluted model on a finite linearly ordered set of sites reads the spins of a clause in
increasing order, so an order isomorphism `e : κ ≃o κ'` carries the model on `κ` to the model on
`κ'`: the disorder relabelled along the clauses has the same law, the energy and the Gibbs measure
are transported by `σ ↦ σ ∘ e⁻¹`, the Gibbs density of the spin `i` is that of the spin `e i`,
and the law `μ_N` of the site density (`siteLaw`) of `i` in `κ` is that of `e i` in `κ'`. This
identifies the system of the sites outside the cavity site, a subtype, with any other copy.

## Main declarations

* `SpinGlasses.dilutedEnergy_comp_clause_orderIso`
* `SpinGlasses.tilted_pi_dilutedEnergy_comp_clause_orderIso`
* `SpinGlasses.gibbsSiteDensity_comp_clause_orderIso`
* `SpinGlasses.measurePreserving_comp_clause_orderIso`
* `SpinGlasses.siteLaw_eq_of_orderIso`
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real Function
open scoped NNReal

namespace SpinGlasses

variable {T X : Type*} {p : ℕ} {κ κ' : Type*} [LinearOrder κ] [LinearOrder κ'] [Fintype κ]
  [Fintype κ']

omit [Fintype κ] [Fintype κ'] in
/-- An order isomorphism of the sites relabels the `p`-clauses. -/
theorem card_map_orderIso (e : κ ≃o κ') (I : {I : Finset κ // I.card = p}) :
    (I.1.map e.toEquiv.toEmbedding).card = p := by
  simp [I.2]

/-- **The energy is transported by an order isomorphism of the sites.** For a disorder `ω'` on
the clauses of `κ'`, the energy on `κ` of the relabelled disorder `I ↦ ω' (e I)` at `σ` is the
energy on `κ'` of `ω'` at `σ ∘ e⁻¹`. -/
theorem dilutedEnergy_comp_clause_orderIso (e : κ ≃o κ') (θ : T → (Fin p → X) → ℝ)
    (ω' : {I : Finset κ' // I.card = p} → ℕ × (ℕ → T)) (σ : κ → X) :
    dilutedEnergy p θ (fun I => (ω' ⟨I.1.map e.toEquiv.toEmbedding, card_map_orderIso e I⟩).1)
        (fun I => (ω' ⟨I.1.map e.toEquiv.toEmbedding, card_map_orderIso e I⟩).2) σ =
      dilutedEnergy p θ (fun I => (ω' I).1) (fun I => (ω' I).2) (σ ∘ e.symm) := by
  let cl : {I : Finset κ // I.card = p} ≃ {I : Finset κ' // I.card = p} :=
    { toFun := fun I => ⟨I.1.map e.toEquiv.toEmbedding, card_map_orderIso e I⟩
      invFun := fun I => ⟨I.1.map e.symm.toEquiv.toEmbedding, card_map_orderIso e.symm I⟩
      left_inv := fun I => by ext x; simp
      right_inv := fun I => by ext x; simp }
  rw [dilutedEnergy, dilutedEnergy]
  refine Eq.trans ?_ (Equiv.sum_comp cl (fun I' : {I : Finset κ' // I.card = p} =>
    ∑ j ∈ range (ω' I').1, θ ((ω' I').2 j) ((σ ∘ e.symm) ∘ I'.1.orderEmbOfFin I'.2)))
  refine sum_congr rfl fun I _ => sum_congr rfl fun j _ => ?_
  have h := orderEmbOfFin_map_orderIso e I
  change θ ((ω' (cl I)).2 j) (σ ∘ I.1.orderEmbOfFin I.2) =
    θ ((ω' (cl I)).2 j) ((σ ∘ e.symm) ∘ (I.1.map e.toEquiv.toEmbedding).orderEmbOfFin _)
  rw [h]
  exact congrArg _ (funext fun x => by simp)

variable [MeasurableSpace X]

/-- **The Gibbs measure is transported by an order isomorphism of the sites.** -/
theorem tilted_pi_dilutedEnergy_comp_clause_orderIso (η : Measure X) [SigmaFinite η]
    (e : κ ≃o κ') (θ : T → (Fin p → X) → ℝ)
    (ω' : {I : Finset κ' // I.card = p} → ℕ × (ℕ → T)) :
    ((Measure.pi fun _ : κ => η).tilted (dilutedEnergy p θ
        (fun I => (ω' ⟨I.1.map e.toEquiv.toEmbedding, card_map_orderIso e I⟩).1)
        (fun I => (ω' ⟨I.1.map e.toEquiv.toEmbedding, card_map_orderIso e I⟩).2))).map
        (fun σ => σ ∘ e.symm) =
      (Measure.pi fun _ : κ' => η).tilted (dilutedEnergy p θ (fun I => (ω' I).1)
        (fun I => (ω' I).2)) := by
  have hmp : MeasurePreserving (MeasurableEquiv.arrowCongr' e.toEquiv (MeasurableEquiv.refl X))
      (Measure.pi fun _ : κ => η) (Measure.pi fun _ : κ' => η) :=
    measurePreserving_comp_equiv_symm η e.toEquiv
  have h := map_tilted_measurableEquiv (MeasurableEquiv.arrowCongr' e.toEquiv
    (MeasurableEquiv.refl X)) hmp (e := dilutedEnergy p θ
      (fun I => (ω' ⟨I.1.map e.toEquiv.toEmbedding, card_map_orderIso e I⟩).1)
      (fun I => (ω' ⟨I.1.map e.toEquiv.toEmbedding, card_map_orderIso e I⟩).2))
  refine h.trans (congrArg _ (funext fun τ => ?_))
  rw [Function.comp_apply, dilutedEnergy_comp_clause_orderIso]
  congr 1
  funext k
  simp [MeasurableEquiv.arrowCongr', Equiv.arrowCongr']
  rfl

/-- **The Gibbs density of a spin is transported by an order isomorphism of the sites:** the
density of `σ_i` for the relabelled disorder is the density of `σ_{e i}` for `ω'`. -/
theorem gibbsSiteDensity_comp_clause_orderIso (η : Measure X) [IsProbabilityMeasure η]
    (e : κ ≃o κ') {θ : T → (Fin p → X) → ℝ} {Sθ : T → ℝ} (hθm : ∀ t, Measurable (θ t))
    (hθ : ∀ t x, θ t x ≤ Sθ t) (ω' : {I : Finset κ' // I.card = p} → ℕ × (ℕ → T)) (i : κ) :
    gibbsSiteDensity p θ η
        (fun I => (ω' ⟨I.1.map e.toEquiv.toEmbedding, card_map_orderIso e I⟩).1)
        (fun I => (ω' ⟨I.1.map e.toEquiv.toEmbedding, card_map_orderIso e I⟩).2) i =
      gibbsSiteDensity p θ η (fun I => (ω' I).1) (fun I => (ω' I).2) (e i) := by
  have hc : Measurable fun σ : κ → X => σ ∘ e.symm :=
    measurable_pi_iff.2 fun k => measurable_pi_apply (e.symm k)
  refine eq_of_withDensity_ofReal_eq (gibbsSiteDensity_mem η _ _ hθm hθ i).1
    (gibbsSiteDensity_mem η _ _ hθm hθ (e i)).1 ?_
  rw [← map_tilted_dilutedEnergy_eq_withDensity η _ _ hθm hθ,
    ← map_tilted_dilutedEnergy_eq_withDensity η _ _ hθm hθ,
    ← tilted_pi_dilutedEnergy_comp_clause_orderIso η e θ ω',
    Measure.map_map (measurable_pi_apply _) hc]
  congr 1
  funext σ
  simp

/-- **The disorder relabelled along the clauses has the same law.** -/
theorem measurePreserving_comp_clause_orderIso [MeasurableSpace T] (e : κ ≃o κ')
    (ν : Measure T) [IsProbabilityMeasure ν] (lam : ℝ≥0) :
    MeasurePreserving (fun (ω' : {I : Finset κ' // I.card = p} → ℕ × (ℕ → T)) I =>
        ω' ⟨I.1.map e.toEquiv.toEmbedding, card_map_orderIso e I⟩)
      (dilutedDisorder κ' p ν lam) (dilutedDisorder κ p ν lam) := by
  let cl : {I : Finset κ // I.card = p} ≃ {I : Finset κ' // I.card = p} :=
    { toFun := fun I => ⟨I.1.map e.toEquiv.toEmbedding, card_map_orderIso e I⟩
      invFun := fun I => ⟨I.1.map e.symm.toEquiv.toEmbedding, card_map_orderIso e.symm I⟩
      left_inv := fun I => by ext x; simp
      right_inv := fun I => by ext x; simp }
  exact measurePreserving_pi_reindex ((poissonMeasure lam).prod
    (Measure.infinitePi fun _ : ℕ => ν)) cl.symm (f := fun _ => id)
    fun _ => MeasurePreserving.id _

/-- **The law `μ_N` of the site density is invariant under an order isomorphism of the
sites:** `siteLaw` of the site `i` of `κ` is `siteLaw` of the site `e i` of `κ'`. -/
theorem siteLaw_eq_of_orderIso [MeasurableSpace T] {q : ℕ} (η : Measure X)
    [IsProbabilityMeasure η] [MeasurableSpace (Lp ℝ 1 η)] [BorelSpace (Lp ℝ 1 η)]
    [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)] (e : κ ≃o κ')
    {θ : T → (Fin (q + 1) → X) → ℝ} {Sθ : T → ℝ} (hθm : Measurable (uncurry θ))
    (hθ : ∀ t x, θ t x ≤ Sθ t) (ν : Measure T) [IsProbabilityMeasure ν] (lam : ℝ≥0) (i : κ) :
    siteLaw[η, θ, ν, lam, i] = siteLaw[η, θ, ν, lam, e i] := by
  have hθm' : ∀ t, Measurable (θ t) := fun t => hθm.comp measurable_prodMk_left
  have hY : Measurable fun ω : {I : Finset κ // I.card = q + 1} → ℕ × (ℕ → T) =>
      gibbsSiteDensity (q + 1) θ η (fun I => (ω I).1) (fun I => (ω I).2) i :=
    (measurable_pi_apply i).comp (measurable_gibbsSiteDensity η hθm hθ)
  rw [← (measurePreserving_comp_clause_orderIso (p := q + 1) e ν lam).map_eq,
    Measure.map_map hY (measurePreserving_comp_clause_orderIso e ν lam).measurable]
  congr 1
  funext ω'
  exact gibbsSiteDensity_comp_clause_orderIso η e hθm' hθ ω' i

end SpinGlasses
