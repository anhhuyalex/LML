/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.MapProdInfinitePiComp
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostPartition
public import LeanMachineLearning.ForMathlib.Probability.UniformOn
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSymmetricCost
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.UnaryClauses

/-!
# Unary clauses, Ising spins: the magnetizations are independent

For `p = 1` (`q = 0`) the cavity field `dilutedCavityField` of (6.51) does not depend on the cavity
means (there are no cavity sites), and the magnetizations of the sites are independent copies of
it. Hence for a fixed point `μ` of the operator `T_γ` (`γ = lam`) the law of the magnetizations is
exactly `μ^{⊗ ι}` and the transport cost to `μ^{⊗ A}` is zero: the case `p = 1` of Theorem 6.4.1,
which the book allows, is a direct product factorization and not a recursion.

## Main declarations

* `SpinGlasses.dilutedCavityField_zero`: the field for `q = 0`.
* `SpinGlasses.magnetizationLaw_unary`: the law of the magnetizations is the product of the
  one-site law, which is `dilutedFieldOperator θ ν lam μ` for every `μ`.
* `SpinGlasses.replicaSymmetricCost_unary`: `replicaSymmetricCost θ ν γ N k = 0` for `q = 0`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SpinGlasses

variable {T : Type*} [MeasurableSpace T]

omit [MeasurableSpace T] in
/-- **The field (6.51) without cavity sites** (`p = 1`) is the one-site magnetization
`∑ ε e^{E ε} / ∑ e^{E ε}`; it does not depend on the cavity means. -/
theorem dilutedCavityField_zero (θ : T → (Fin 1 → ℤˣ) → ℝ) (r : ℕ) (t : ℕ → T)
    (X : ℕ × ℕ → ℝ) :
    dilutedCavityField (q := 0) θ r t X =
      (∑ ε : ℤˣ, ((ε : ℤ) : ℝ) * Real.exp (∑ j : Fin r, θ (t j) fun _ => ε)) /
        ∑ ε : ℤˣ, Real.exp (∑ j : Fin r, θ (t j) fun _ => ε) := by
  simp [dilutedCavityField, snoc_empty]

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
  rw [← integral_map (φ := fun σ : ι → ℤˣ => σ i) (f := fun x : ℤˣ => ((x : ℤ) : ℝ))
    (measurable_pi_apply i).aemeasurable (measurable_of_finite _).aestronglyMeasurable,
    (measurePreserving_eval _ i).map_eq, integral_tilted_eq_div,
    integral_units_uniformOn_eq, integral_units_uniformOn_eq]
  have hsum : ∀ f : ℤˣ → ℝ, ∑ ε, f ε = f 1 + f (-1) := fun f => by
    have huniv : (univ : Finset ℤˣ) = {1, -1} := by ext u; simp [Int.units_eq_one_or]
    rw [huniv, Finset.sum_pair (by decide)]
  simp only [smul_eq_mul, hsum, Finset.sum_range]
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

omit [MeasurableSpace T] in
/-- **The recursion `A (n + 1) = A₀ + c A n` of Theorem 6.4.1 keeps `A` nonnegative.** -/
theorem nonneg_of_recursion {A : ℕ → ℝ} {A₀ c : ℝ} (hA₀ : 0 ≤ A₀) (hc : 0 ≤ c) (h0 : A 0 = A₀)
    (hs : ∀ n, A (n + 1) = A₀ + c * A n) (n : ℕ) : 0 ≤ A n := by
  induction n with
  | zero => rwa [h0]
  | succ n ih => rw [hs]; positivity

end SpinGlasses
