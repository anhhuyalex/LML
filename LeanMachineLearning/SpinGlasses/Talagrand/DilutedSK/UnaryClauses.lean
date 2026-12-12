/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiCoordinateMaps
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.Disorder

/-!
# Unary clauses: the diluted model with `p = 1` is a product measure

For clauses of a single site (`p = 1`, which the book allows), a clause is a site: the clauses are
the singletons `{i}`, the energy is a sum of functions of the single spins `σ i`, and the Gibbs
measure is the product of the one-site Gibbs measures. Hence every site observable that depends on
the disorder only through the clause `{i}` is an independent copy of one random variable.

## Main declarations

* `SpinGlasses.unaryClauseEquiv`: the sites are the clauses.
* `SpinGlasses.snoc_empty`: a spin appended to no spins.
* `SpinGlasses.map_dilutedDisorder_unary`: the law of the family of independent one-site
  observables `fun ω i => G (ω (unaryClauseEquiv ι i))` is a product measure.
* `SpinGlasses.dilutedEnergy_unary`, `SpinGlasses.tilted_pi_dilutedEnergy_unary`: the energy is a
  sum of one-site energies and the Gibbs measure is the product of the one-site Gibbs measures.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SpinGlasses

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The clauses of one site are the sites**: the singletons `{i}`. -/
noncomputable def unaryClauseEquiv (ι : Type*) : ι ≃ {I : Finset ι // I.card = 1} where
  toFun i := ⟨{i}, card_singleton i⟩
  invFun I := (Finset.card_eq_one.1 I.2).choose
  left_inv i := by
    have := (Finset.card_eq_one.1 (card_singleton i)).choose_spec
    simp
  right_inv I := Subtype.ext (Finset.card_eq_one.1 I.2).choose_spec.symm

omit [LinearOrder ι] in
/-- **Independent one-site observables.** If the observable at the site `i` is a measurable
function `G` of the clause `{i}` alone, the family of observables has the product law of the
image of the clause law `Po(lam) ⊗ ν^ℕ` under `G`. -/
theorem map_dilutedDisorder_unary {T Y : Type*} [MeasurableSpace T] [MeasurableSpace Y]
    (ν : Measure T) [IsProbabilityMeasure ν] (lam : ℝ≥0) {G : ℕ × (ℕ → T) → Y}
    (hG : Measurable G) :
    (dilutedDisorder ι 1 ν lam).map (fun ω i => G (ω (unaryClauseEquiv ι i))) =
      Measure.pi fun _ : ι =>
        ((poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).map G := by
  have h1 := (measurePreserving_comp_equiv_symm
    ((poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) (unaryClauseEquiv ι).symm)
  have hF : Measurable fun y : ι → ℕ × (ℕ → T) => fun i => G (y i) :=
    measurable_pi_iff.2 fun i => hG.comp (measurable_pi_apply i)
  have h2 : (fun ω i => G (ω (unaryClauseEquiv ι i))) =
      (fun y : ι → ℕ × (ℕ → T) => fun i => G (y i)) ∘
        fun (ω : {I : Finset ι // I.card = 1} → ℕ × (ℕ → T)) =>
          ω ∘ ⇑(unaryClauseEquiv ι).symm.symm :=
    rfl
  rw [dilutedDisorder_def, h2, ← Measure.map_map hF h1.measurable]
  rw [h1.map_eq]
  exact Measure.pi_map_pi (μ := fun _ : ι => (poissonMeasure lam).prod
    (Measure.infinitePi fun _ : ℕ => ν)) (f := fun _ => G) fun _ => hG.aemeasurable

/-- **A spin appended to no spins** is the constant vector of one spin. -/
theorem snoc_empty {X : Type*} (a : Fin 0 → X) (ε : X) :
    (Fin.snoc a ε : Fin (0 + 1) → X) = fun _ => ε :=
  funext fun k => by
    have : k = Fin.last 0 := Fin.ext (by omega)
    rw [this]
    exact Fin.snoc_last (α := fun _ => X) ε a

variable {T X : Type*}

/-- **The energy of unary clauses is a sum of one-site energies.** -/
theorem dilutedEnergy_unary (θ : T → (Fin 1 → X) → ℝ) (r : {I : Finset ι // I.card = 1} → ℕ)
    (t : {I : Finset ι // I.card = 1} → ℕ → T) (σ : ι → X) :
    dilutedEnergy 1 θ r t σ = ∑ i, ∑ j ∈ range (r (unaryClauseEquiv ι i)),
      θ (t (unaryClauseEquiv ι i) j) (fun _ => σ i) := by
  rw [dilutedEnergy, ← Equiv.sum_comp (unaryClauseEquiv ι)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  funext k
  exact congrArg σ (orderEmbOfFin_singleton i k)

/-- **The Gibbs measure of unary clauses is the product of the one-site Gibbs measures.** -/
theorem tilted_pi_dilutedEnergy_unary [MeasurableSpace X] (η : Measure X) [SigmaFinite η]
    (θ : T → (Fin 1 → X) → ℝ) (r : {I : Finset ι // I.card = 1} → ℕ)
    (t : {I : Finset ι // I.card = 1} → ℕ → T) :
    (Measure.pi fun _ : ι => η).tilted (dilutedEnergy 1 θ r t) =
      Measure.pi fun i => η.tilted fun x => ∑ j ∈ range (r (unaryClauseEquiv ι i)),
        θ (t (unaryClauseEquiv ι i) j) (fun _ => x) := by
  rw [Measure.pi_tilted]
  exact congrArg _ (funext fun σ => dilutedEnergy_unary θ r t σ)

end SpinGlasses
