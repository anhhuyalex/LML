/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSymmetricPressure
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.UniformClauseModel
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp

/-!
# The free energy of the diluted model only depends on the number of sites

The diluted model on a finite linearly ordered set of sites `ι` reads the spins of a clause `I`
in increasing order. An order isomorphism `e : ι ≃o ι'` therefore carries the model on `ι` to the
model on `ι'`, and `dilutedPressure` depends on `ι` only through `Fintype.card ι`. This identifies
the system of the sites outside a removed site, which lives on a subtype, with the system on
`Fin (N - 1)` of Lemma 6.4.10.

## Main declarations

* `SpinGlasses.dilutedEnergy_comp_clause_orderIso`: the energy is transported along an order
  isomorphism of the sites.
* `SpinGlasses.dilutedPressure_eq_of_orderIso`: invariance under an order isomorphism of sites.
* `SpinGlasses.dilutedPressure_eq_fin`: `p_N` on `ι` is `p_N` on `Fin (Fintype.card ι)`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace SpinGlasses

variable {T S : Type*} [MeasurableSpace T] [Fintype S] {p : ℕ} {ι ι' : Type*} [Fintype ι]
  [LinearOrder ι] [Fintype ι'] [LinearOrder ι']

omit [Fintype ι] [Fintype ι'] in
/-- **An order isomorphism of sites maps the `p`-clauses of `ι` to the `p`-clauses of `ι'`,
preserving the increasing enumeration of a clause.** -/
theorem orderEmbOfFin_map_orderIso (e : ι ≃o ι') (I : {I : Finset ι // I.card = p}) :
    ((I.1.map e.toEquiv.toEmbedding).orderEmbOfFin (by simp [I.2]) : Fin p → ι') =
      e ∘ I.1.orderEmbOfFin I.2 := by
  symm
  refine Finset.orderEmbOfFin_unique (by simp [I.2]) (fun x => ?_) ?_
  · simp
  · exact e.strictMono.comp (I.1.orderEmbOfFin I.2).strictMono

omit [MeasurableSpace T] [Fintype S] [Fintype ι] [Fintype ι'] in
/-- An order isomorphism of the sites relabels the `p`-clauses. -/
theorem card_map_orderIso (e : ι ≃o ι') (I : {I : Finset ι // I.card = p}) :
    (I.1.map e.toEquiv.toEmbedding).card = p := by
  simp [I.2]

omit [MeasurableSpace T] [Fintype S] in
/-- **The energy is transported by an order isomorphism of the sites.** For a disorder `ω'` on
the clauses of `ι'`, the energy on `ι` of the relabelled disorder `I ↦ ω' (e I)` at `σ` is the
energy on `ι'` of `ω'` at `σ ∘ e⁻¹`. The spins `S` may be any type. -/
theorem dilutedEnergy_comp_clause_orderIso (e : ι ≃o ι') (θ : T → (Fin p → S) → ℝ)
    (ω' : {I : Finset ι' // I.card = p} → ℕ × (ℕ → T)) (σ : ι → S) :
    dilutedEnergy p θ (fun I => (ω' ⟨I.1.map e.toEquiv.toEmbedding, card_map_orderIso e I⟩).1)
        (fun I => (ω' ⟨I.1.map e.toEquiv.toEmbedding, card_map_orderIso e I⟩).2) σ =
      dilutedEnergy p θ (fun I => (ω' I).1) (fun I => (ω' I).2) (σ ∘ e.symm) := by
  let cl := clauseEquiv (p := p) e.toEquiv
  rw [dilutedEnergy, dilutedEnergy]
  refine Eq.trans ?_ (Equiv.sum_comp cl (fun I' : {I : Finset ι' // I.card = p} =>
    ∑ j ∈ range (ω' I').1, θ ((ω' I').2 j) ((σ ∘ e.symm) ∘ I'.1.orderEmbOfFin I'.2)))
  refine sum_congr rfl fun I _ => sum_congr rfl fun j _ => ?_
  change θ ((ω' (cl I)).2 j) (σ ∘ I.1.orderEmbOfFin I.2) =
    θ ((ω' (cl I)).2 j) ((σ ∘ e.symm) ∘ (I.1.map e.toEquiv.toEmbedding).orderEmbOfFin _)
  rw [orderEmbOfFin_map_orderIso e I]
  exact congrArg _ (funext fun x => by simp)

/-- **`p_N(γ)` is invariant under an order isomorphism of the sites.** -/
theorem dilutedPressure_eq_of_orderIso (e : ι ≃o ι') (θ : T → (Fin p → S) → ℝ) (ν : Measure T)
    [IsProbabilityMeasure ν] (γ : ℝ) :
    dilutedPressure ι p θ ν γ = dilutedPressure ι' p θ ν γ := by
  have hcard : Fintype.card ι = Fintype.card ι' := Fintype.card_congr e.toEquiv
  let cl := clauseEquiv (p := p) e.toEquiv
  rw [dilutedPressure, dilutedPressure, hcard, ← Fintype.card_congr e.toEquiv,
    integral_pi_comp_equiv (μ := (poissonMeasure (γ / ((Fintype.card ι - 1).choose (p - 1) :
      ℝ)).toNNReal).prod (Measure.infinitePi fun _ : ℕ => ν)) cl]
  congr 2
  funext ω
  congr 1
  have hE : ∀ σ : ι → S, dilutedEnergy p θ (fun I => (ω (cl I)).1) (fun I => (ω (cl I)).2) σ =
      dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2) (σ ∘ e.symm) :=
    dilutedEnergy_comp_clause_orderIso e θ ω
  simp only [hE]
  exact Fintype.sum_equiv (e.toEquiv.arrowCongr (Equiv.refl S)) _ _ fun σ => rfl

/-- **`p_N(γ)` on any ordered set of `N` sites is `p_N(γ)` on `Fin N`.** -/
theorem dilutedPressure_eq_fin (θ : T → (Fin p → S) → ℝ) (ν : Measure T)
    [IsProbabilityMeasure ν] (γ : ℝ) {N : ℕ} (hN : Fintype.card ι = N) :
    dilutedPressure ι p θ ν γ = dilutedPressure (Fin N) p θ ν γ :=
  (dilutedPressure_eq_of_orderIso (Fintype.orderIsoFinOfCardEq ι hN) θ ν γ).symm

omit [Fintype ι'] [LinearOrder ι'] in
/-- The pressure can be computed with a single Poisson count of uniform clauses as in (6.4). -/
theorem dilutedPressure_eq_integral_uniformClauses [MeasurableSpace S] {θ : T → (Fin p → S) → ℝ}
    (hθ : Measurable (Function.uncurry θ)) (ν : Measure T) [IsProbabilityMeasure ν]
    (γ : ℝ) [Nonempty {I : Finset ι // I.card = p}] :
    dilutedPressure ι p θ ν γ =
      (Fintype.card ι : ℝ)⁻¹ * ∫ ω : ℕ × (ℕ → {I : Finset ι // I.card = p} × T),
        log (∑ σ : ι → S, exp (∑ j ∈ range ω.1,
          θ (ω.2 j).2 (σ ∘ (ω.2 j).1.1.orderEmbOfFin (ω.2 j).1.2)))
        ∂(poissonMeasure ((γ / ((Fintype.card ι - 1).choose (p - 1) : ℝ)).toNNReal *
          Fintype.card {I : Finset ι // I.card = p})).prod
          (Measure.infinitePi fun _ : ℕ => (uniformOn Set.univ).prod ν) := by
  let lam := (γ / ((Fintype.card ι - 1).choose (p - 1) : ℝ)).toNNReal
  have hm : Measurable (fun H : (ι → S) → ℝ => log (∑ σ, exp (H σ))) := by
    simpa only [one_mul] using measurable_log_sum_exp (fun σ : ι → S => measurable_pi_apply σ) 1
  unfold dilutedPressure
  congr 1
  exact ((identDistrib_energy_uniformClauses hθ ν lam).comp hm).integral_eq.symm

end SpinGlasses
