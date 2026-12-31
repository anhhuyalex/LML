/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiCoordinateMaps
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.Disorder
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.MapProdInfinitePiComp
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostPartition
import LeanMachineLearning.ForMathlib.Probability.UniformOn
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSymmetricCost
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeProduct
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import TauCeti.MeasureTheory.Measure.Tilted

/-!
# Unary clauses: the diluted model with `p = 1` is a product measure

For clauses of a single site (`p = 1`, which the book allows), a clause is a site: the clauses are
the singletons `{i}`, the energy is a sum of functions of the single spins `σ i`, and the Gibbs
measure is the product of the one-site Gibbs measures. Hence every site observable that depends on
the disorder only through the clause `{i}` is an independent copy of one random variable.

For `p = 1` (`q = 0`) the cavity field `dilutedCavityField` of (6.51) does not depend on the cavity
means (there are no cavity sites), and the magnetizations of the sites are independent copies of
it. Hence for a fixed point `μ` of the operator `T_γ` (`γ = lam`) the law of the magnetizations is
exactly `μ^{⊗ ι}` and the transport cost to `μ^{⊗ A}` is zero: the case `p = 1` of Theorem 6.4.1,
which the book allows, is a direct product factorization and not a recursion.

## Main declarations

* `SpinGlasses.unaryClauseEquiv`: the sites are the clauses.
* `SpinGlasses.map_dilutedDisorder_unary`: the law of the family of independent one-site
  observables `fun ω i => G (ω (unaryClauseEquiv ι i))` is a product measure.
* `SpinGlasses.dilutedEnergy_unary`, `SpinGlasses.tilted_pi_dilutedEnergy_unary`: the energy is a
  sum of one-site energies and the Gibbs measure is the product of the one-site Gibbs measures.
* `SpinGlasses.dilutedCavityField_zero`: the field for `q = 0`.
* `SpinGlasses.magnetizationLaw_unary`: the law of the magnetizations is the product of the
  one-site law, which is `dilutedFieldOperator θ ν lam μ` for every `μ`.
* `SpinGlasses.replicaSymmetricCost_unary`: `replicaSymmetricCost θ ν γ N k = 0` for `q = 0`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SpinGlasses

section ProductMeasure

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The clauses of one site are the sites**: the singletons `{i}`. -/
noncomputable def unaryClauseEquiv (ι : Type*) : ι ≃ {I : Finset ι // I.card = 1} where
  toFun i := ⟨{i}, card_singleton i⟩
  invFun I := (Finset.card_eq_one.1 I.property).choose
  left_inv i := by
    have := (Finset.card_eq_one.1 (card_singleton i)).choose_spec
    simp
  right_inv I := Subtype.ext (Finset.card_eq_one.1 I.property).choose_spec.symm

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

end ProductMeasure

section IsingSpins

variable {T : Type*} [MeasurableSpace T]

omit [MeasurableSpace T] in
/-- **The field (6.51) without cavity sites** (`p = 1`) is the one-site magnetization
`∑ ε e^{E ε} / ∑ e^{E ε}`; it does not depend on the cavity means. -/
theorem dilutedCavityField_zero (θ : T → (Fin 1 → ℤˣ) → ℝ) (r : ℕ) (t : ℕ → T)
    (X : ℕ × ℕ → ℝ) :
    dilutedCavityField (q := 0) θ r t X =
      (∑ ε : ℤˣ, ((ε : ℤ) : ℝ) * Real.exp (∑ j : Fin r, θ (t j) fun _ => ε)) /
        ∑ ε : ℤˣ, Real.exp (∑ j : Fin r, θ (t j) fun _ => ε) := by
  simp [dilutedCavityField, Fin.snoc_zero]

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

omit [MeasurableSpace T] in
/-- **The magnetization of a site with unary clauses** is the field of its own clause. -/
theorem integral_tilted_dilutedEnergy_unary (θ : T → (Fin 1 → ℤˣ) → ℝ)
    (ω : {I : Finset ι // I.card = 1} → ℕ × (ℕ → T)) (i : ι) :
    ∫ σ : ι → ℤˣ, ((σ i : ℤ) : ℝ) ∂(Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)).tilted
        (dilutedEnergy 1 θ (fun I => (ω I).1) (fun I => (ω I).2)) =
      dilutedCavityField (q := 0) θ (ω (unaryClauseEquiv ι i)).1 (ω (unaryClauseEquiv ι i)).2
        (fun _ => 0) := by
  rw [tilted_pi_dilutedEnergy_unary, dilutedCavityField_zero]
  have hp : ∀ k : ι, IsProbabilityMeasure ((uniformOn (Set.univ : Set ℤˣ)).tilted fun x =>
      ∑ j ∈ range (ω (unaryClauseEquiv ι k)).1,
        θ ((ω (unaryClauseEquiv ι k)).2 j) fun _ => x) :=
    fun k => isProbabilityMeasure_tilted Integrable.of_finite
  refine ((measurePreserving_eval (α := fun _ : ι => ℤˣ) _
    i).integral_comp_of_aestronglyMeasurable (g := fun x : ℤˣ => ((x : ℤ) : ℝ))
      (measurable_of_finite _).aestronglyMeasurable).trans ?_
  rw [integral_tilted_eq_div, integral_units_uniformOn_eq, integral_units_uniformOn_eq]
  simp only [smul_eq_mul, sum_units_int, Finset.sum_range]
  rw [mul_div_mul_left _ _ (inv_ne_zero two_ne_zero)]

/-- **The one-site field is measurable in the clause.** -/
theorem measurable_dilutedCavityField_zero {θ : T → (Fin 1 → ℤˣ) → ℝ}
    (hθ : ∀ x, Measurable fun t => θ t x) :
    Measurable fun b : ℕ × (ℕ → T) => dilutedCavityField (q := 0) θ b.1 b.2 fun _ => 0 :=
  measurable_from_prod_countable_right fun r =>
    measurable_dilutedCavityField_of_fixed hθ (t := fun t : ℕ → T => t)
      (X := fun _ => fun _ => 0) (fun j => measurable_pi_apply j) (fun _ => measurable_const) r

/-- **The operator `T_γ` of (6.52) does not depend on `μ` for `q = 0`**: it is the law of the
one-site field of a clause. -/
theorem dilutedFieldOperator_zero {θ : T → (Fin 1 → ℤˣ) → ℝ}
    (hθ : ∀ x, Measurable fun t => θ t x) (ν : Measure T) [IsProbabilityMeasure ν] (lam : ℝ≥0)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    dilutedFieldOperator (q := 0) θ ν lam μ = ((poissonMeasure lam).prod
      (Measure.infinitePi fun _ : ℕ => ν)).map
        fun b : ℕ × (ℕ → T) => dilutedCavityField (q := 0) θ b.1 b.2 fun _ => 0 := by
  have hG := measurable_dilutedCavityField_zero hθ
  have h := Measure.map_prod_prod_comp_fst (poissonMeasure lam) (Measure.infinitePi fun _ : ℕ => ν)
    (Measure.infinitePi fun _ : ℕ × ℕ => μ) hG
  rw [dilutedFieldOperator, ← h]
  refine congrArg (fun F => Measure.map F _) (funext fun p => ?_)
  rw [dilutedCavityField_zero, dilutedCavityField_zero]

/-- **The law of the magnetizations of unary clauses is a product measure**, the one-site law being
`dilutedFieldOperator θ ν lam μ` (which does not depend on `μ` when `q = 0`). -/
theorem magnetizationLaw_unary {θ : T → (Fin 1 → ℤˣ) → ℝ}
    (hθ : ∀ x, Measurable fun t => θ t x) (ν : Measure T) [IsProbabilityMeasure ν] (lam : ℝ≥0)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    magnetizationLaw 0 (ι := ι) θ ν lam =
      Measure.pi fun _ : ι => dilutedFieldOperator (q := 0) θ ν lam μ := by
  have hG := measurable_dilutedCavityField_zero hθ
  rw [magnetizationLaw]
  have h : (fun (ω : {I : Finset ι // I.card = 0 + 1} → ℕ × (ℕ → T)) (i : ι) =>
      ∫ σ, ((σ i : ℤ) : ℝ) ∂(Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)).tilted
        (dilutedEnergy (0 + 1) θ (fun I => (ω I).1) (fun I => (ω I).2))) =
      fun ω i => dilutedCavityField (q := 0) θ (ω (unaryClauseEquiv ι i)).1
        (ω (unaryClauseEquiv ι i)).2 fun _ => 0 :=
    funext fun ω => funext fun i => integral_tilted_dilutedEnergy_unary θ ω i
  rw [h, map_dilutedDisorder_unary ν lam hG]
  exact congrArg _ (funext fun _ => (dilutedFieldOperator_zero hθ ν lam μ).symm)

/-- **Theorem 6.4.1 for `p = 1` (unary clauses)**: the replica-symmetric cost `c γ N k` vanishes.
Every fixed point `μ` of `T_γ` equals the one-site law, which is the law of each magnetization,
so the magnetizations of the `N` sites are exactly i.i.d. with law `μ`. No condition (6.62) and no
slot-symmetry of the law of `θ` is needed. -/
theorem replicaSymmetricCost_unary {θ : T → (Fin 1 → ℤˣ) → ℝ}
    (hθm : Measurable (Function.uncurry θ)) (ν : Measure T) [IsProbabilityMeasure ν]
    (γ : ℝ≥0) (N k : ℕ) : replicaSymmetricCost (q := 0) θ ν γ N k = 0 := by
  refine le_antisymm (Real.sSup_le ?_ le_rfl) (replicaSymmetricCost_nonneg γ N k)
  rintro x ⟨ι, _, _, -, lam, hlam, A, -, μ, hμp, -, hfix, rfl⟩
  have hl : lam = γ := by
    rw [Nat.choose_zero_right, Nat.cast_one, mul_one] at hlam
    exact_mod_cast hlam
  subst hl
  have hθ : ∀ x, Measurable fun t => θ t x := fun x =>
    hθm.comp (measurable_id.prodMk measurable_const)
  rw [magnetizationLaw_unary hθ ν lam μ, hfix,
    transportCost_self_of_diag _ (fun x => by simp) _]
  rfl

end IsingSpins

end SpinGlasses
