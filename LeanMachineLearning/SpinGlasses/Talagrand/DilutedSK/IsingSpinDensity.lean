/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.SpinDensity
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousMarkLawCanonical
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeProduct
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousSiteDensity
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSymmetricCost
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCost
import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePiProdAe
import LeanMachineLearning.ForMathlib.Probability.UniformOn
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousSpinFixedPoints

/-!
# Ising spins as a case of the general spin space

The results of Section 6.6 hold for every spin space `(α, η)` and describe the Gibbs law of a spin
by its density `Y_i ∈ L¹(η)`. For the signs with the uniform law, a probability density is
`s ↦ 1 + m s` with `m ∈ [-1, 1]` its mean (`MeasureTheory.spinDensity`), and `m ↦ 1 + m s` is an
isometry. Under this identification

* the random density (6.137) is the density of the random mean (6.51)
  (`fieldAt_spinDensity_eq`), so the operator `T_γ` of Section 6.6 is the operator `T_γ` of
  Section 6.3 (`continuousSpinOperator_map_spinDensity`);
* the Gibbs densities have the magnetizations as means (`map_siteDensityLaw_eq_magnetizationLaw`);
* the cost `D(N, γ, k)` of Section 6.4 is at most the one of Section 6.6
  (`replicaSymmetricCost_le_continuousSpinCost`).

Hence the estimates of Section 6.4 for the magnetizations are cases of those of Section 6.6; Lemma
6.4.7 is proved here in this way, and Theorem 6.4.1 in `ReplicaSymmetricSolution`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Sections 6.3, 6.4 and 6.6.
-/

@[expose] public section

open TauCeti

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal SpinDensity

namespace SpinGlasses

local notation "η₀" => (uniformOn (Set.univ : Set ℤˣ))

variable {T : Type*} {q : ℕ} {θ : T → (Fin (q + 1) → ℤˣ) → ℝ} {Sθ : T → ℝ}

/-- **The random density (6.137) for Ising spins is the density of the random mean (6.51).** -/
theorem fieldAt_spinDensity_eq (hθ : ∀ t x, |θ t x| ≤ Sθ t) (r : ℕ) (t : ℕ → T) {X : ℕ × ℕ → ℝ}
    (hX : ∀ i, |X i| ≤ 1) :
    fieldAt[η₀, θ, q, r, t, fun i => spinDensity (X i)] =
      spinDensity (dilutedCavityField θ r t X) := by
  have hθm : ∀ t, Measurable (θ t) := fun _ => measurable_of_finite _
  have h0 := fun i => (spinDensity_mem (hX i)).1
  have h1 := fun i => (spinDensity_mem (hX i)).2
  rw [eq_spinDensity (continuousSpinField_mem hθm hθ r t h0 h1).2]
  congr 1
  have hf := ae_uniformOn_units_iff.1 (coeFn_normalizedProductAverage (η := η₀)
    (measurable_cavityWeight hθm r t) (fun _ _ => Real.exp_pos _)
    (fun σ ε => cavityWeight_le hθ r t σ ε)
    (X := fun i : Fin r × Fin q => spinDensity (X (Prod.map Fin.val Fin.val i)))
    (fun _ => h0 _) fun _ => h1 _)
  simp only [hf, withDensity_spinDensity (hX _), integral_pi_spinLaw fun i => hX _,
    integral_units_uniformOn_eq, dilutedCavityField, sum_units_int, Units.val_one,
    Units.val_neg, Int.cast_one, Int.cast_neg, smul_eq_mul, mul_add, sum_add_distrib]
  simp only [neg_mul, one_mul, mul_neg, sum_neg_distrib, ← mul_add, ← sub_eq_add_neg]
  have key : ∀ a b d : ℝ, 2⁻¹ * (a / (2⁻¹ * d)) - 2⁻¹ * (b / (2⁻¹ * d)) = (a - b) / d :=
    fun a b d => by ring
  exact key _ _ _

section Measures

variable [MeasurableSpace T]

/-- The law of the densities of random means in `[-1, 1]` is concentrated on the densities. -/
theorem map_spinDensity_mem {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1) :
    μ.map spinDensity {f | 0 ≤ᵐ[η₀] f ∧ ∫ s, f s ∂η₀ = 1} = 1 := by
  rw [Measure.map_apply isometry_spinDensity.continuous.measurable
    (measurableSet_setOf_ae_nonneg_integral_eq_one η₀)]
  exact le_antisymm prob_le_one (hμ.symm.le.trans
    (measure_mono fun _ hx => spinDensity_mem (abs_le.2 hx)))

/-- **For Ising spins the operator `T_γ` of Section 6.6 is the operator `T_γ` of Section 6.3**, up
to the identification of a mean with its density. -/
theorem continuousSpinOperator_map_spinDensity (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T) [IsProbabilityMeasure ν] (γ : ℝ≥0)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1) :
    continuousSpinOperator η₀ θ ν γ (μ.map spinDensity) =
      (dilutedFieldOperator θ ν γ μ).map spinDensity := by
  have hd := isometry_spinDensity.continuous.measurable
  have hg : MeasurePreserving (fun (x : ℕ × ℕ → ℝ) i => spinDensity (x i))
      (Measure.infinitePi fun _ => μ) (Measure.infinitePi fun _ => μ.map spinDensity) :=
    ⟨by fun_prop, Measure.infinitePi_map_pi (μ := fun _ => μ) (f := fun _ => spinDensity)
      fun _ => hd⟩
  have hG := (MeasurePreserving.id (poissonMeasure γ)).prod
    ((MeasurePreserving.id (Measure.infinitePi fun _ : ℕ => ν)).prod hg)
  have hae := aemeasurable_continuousSpinField (η := η₀) hθm hθ ν γ (μ.map spinDensity)
    (map_spinDensity_mem hμ)
  have hfield : (dilutedFieldOperator θ ν γ μ).map spinDensity = _ := Measure.map_map hd
    (measurable_dilutedCavityField hθm measurable_fst (by fun_prop) (by fun_prop))
  rw [hfield, continuousSpinOperator, ← hG.map_eq,
    AEMeasurable.map_map_of_aemeasurable (hG.map_eq ▸ hae) hG.measurable.aemeasurable]
  refine Measure.map_congr ?_
  filter_upwards [Measure.ae_forall_mem_prod_prod_infinitePi (ι := ℕ × ℕ) (poissonMeasure γ)
    (Measure.infinitePi fun _ : ℕ => ν) μ measurableSet_Icc hμ] with p hp
  exact fieldAt_spinDensity_eq hθ p.1 p.2.1 fun i => abs_le.2 (hp i)

/-- The means of a family of functions in `L¹` are measurable. -/
theorem measurable_integral_units_mul_apply {κ : Type*} :
    Measurable fun (f : κ → Lp ℝ 1 η₀) i => ∫ s : ℤˣ, ((s : ℤ) : ℝ) * f i s ∂η₀ :=
  measurable_pi_iff.2 fun i =>
    lipschitzWith_integral_units_mul.continuous.measurable.comp (measurable_pi_apply i)

/-- **The means of the Gibbs densities are the magnetizations.** -/
theorem map_siteDensityLaw_eq_magnetizationLaw (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T) (lam : ℝ≥0) (ι : Type*) [Fintype ι]
    [LinearOrder ι] :
    (siteDensityLaw η₀ θ ν lam ι).map (fun f i => ∫ s : ℤˣ, ((s : ℤ) : ℝ) * f i s ∂η₀) =
      magnetizationLaw q θ ν lam := by
  have hθ' : ∀ t x, θ t x ≤ Sθ t := fun t x => le_of_abs_le (hθ t x)
  rw [siteDensityLaw, magnetizationLaw, Measure.map_map measurable_integral_units_mul_apply
    (measurable_gibbsSiteDensity η₀ hθm hθ')]
  refine congrArg (fun F => Measure.map F _) (funext fun ω => funext fun i => ?_)
  exact integral_mul_gibbsSiteDensity η₀ _ _ (fun _ => measurable_of_finite _) hθ'
    (measurable_of_finite _) (M := 1) (fun _ => Int.abs_units_cast_le_one _) i

/-- **Means are closer than densities.** For laws `L`, `L'` of families of functions in `L¹`, the
`ℓ¹` transport cost between the laws of the means is at most that between `L` and `L'`. -/
theorem transportCost_map_integral_units_mul_le {κ : Type*} (A : Finset κ)
    (L L' : Measure (κ → Lp ℝ 1 η₀)) :
    transportCost (fun z : (κ → ℝ) × (κ → ℝ) => ∑ i ∈ A, edist (z.1 i) (z.2 i))
      (L.map fun f i => ∫ s : ℤˣ, ((s : ℤ) : ℝ) * f i s ∂η₀)
      (L'.map fun f i => ∫ s : ℤˣ, ((s : ℤ) : ℝ) * f i s ∂η₀) ≤
    transportCost (fun z : (κ → Lp ℝ 1 η₀) × (κ → Lp ℝ 1 η₀) => ∑ i ∈ A, edist (z.1 i) (z.2 i))
      L L' := by
  have hM := measurable_integral_units_mul_apply (κ := κ)
  refine (transportCost_map_le hM.aemeasurable hM.aemeasurable _).trans (transportCost_mono fun z =>
    sum_le_sum fun i _ => ?_)
  simpa using lipschitzWith_integral_units_mul (z.1 i) (z.2 i)

/-- The means of independent densities `spinDensity m`, `m ~ μ`, are independent of law `μ`. -/
theorem map_pi_map_spinDensity {κ : Type*} [Fintype κ] (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (Measure.pi fun _ : κ => μ.map spinDensity).map
      (fun f i => ∫ s : ℤˣ, ((s : ℤ) : ℝ) * f i s ∂η₀) = Measure.pi fun _ : κ => μ := by
  have hd := isometry_spinDensity.continuous.measurable
  have hm := lipschitzWith_integral_units_mul.continuous.measurable
  have h : (μ.map spinDensity).map (fun f => ∫ s : ℤˣ, ((s : ℤ) : ℝ) * f s ∂η₀) = μ := by
    rw [Measure.map_map hm hd]
    simp only [Function.comp_def, integral_units_mul_spinDensity, Measure.map_id']
  have : SigmaFinite ((μ.map spinDensity).map
      fun f => ∫ s : ℤˣ, ((s : ℤ) : ℝ) * f s ∂η₀) := by rw [h]; infer_instance
  exact (Measure.pi_map_pi (μ := fun _ : κ => μ.map spinDensity)
    (f := fun _ f => ∫ s : ℤˣ, ((s : ℤ) : ℝ) * f s ∂η₀) fun _ => hm.aemeasurable).trans
      (by simp only [h])

end Measures

variable [MeasurableSpace T]

/-- **The cost of Section 6.4 is at most the cost of Section 6.6 for Ising spins.** -/
theorem replicaSymmetricCost_le_continuousSpinCost
    (hθm : Measurable (Function.uncurry θ)) (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T)
    [IsProbabilityMeasure ν] (γ : ℝ≥0) (N k : ℕ) :
    replicaSymmetricCost θ ν γ N k ≤ continuousSpinCost η₀ θ ν γ N k := by
  refine Real.sSup_le ?_ (continuousSpinCost_nonneg γ N k)
  rintro x ⟨ι, _, _, hN, lam, hlam, A, hA, μ, hμp, hμ, hfix, rfl⟩
  have hμ' := map_spinDensity_mem hμ
  have hfix' : continuousSpinOperator η₀ θ ν γ (μ.map spinDensity) = μ.map spinDensity := by
    rw [continuousSpinOperator_map_spinDensity hθm hθ ν γ hμ, hfix]
  refine (ENNReal.toReal_mono (ne_top_of_le_ne_top (by finiteness)
    (transportCost_siteDensityLaw_le hθm (fun t x => le_of_abs_le (hθ t x)) ν lam ι A _ hμ'))
    ?_).trans (toReal_transportCost_le_continuousSpinCost hθm hθ hN hlam hA hμ' hfix')
  rw [← map_siteDensityLaw_eq_magnetizationLaw hθm hθ, ← map_pi_map_spinDensity μ]
  exact transportCost_map_integral_units_mul_le A _ _

/-- **Lemma 6.4.7, in the form with the rate difference `δ`.** Let `μ'` be the fixed point of
`T_γ` and `μ` that of `T_{γ + δ}`, both probability measures concentrated on `[-1, 1]`, and let
`γ + δ` satisfy (6.52). Then the `k`-fold products of `T_{γ + δ} μ'` and of `μ` are at transport
cost at most `2 k δ` for the `ℓ¹` cost `∑ i, |x i - y i|` of (6.68). -/
theorem transportCost_pi_dilutedFieldOperator_le
    (hθm : Measurable (Function.uncurry θ)) (hθ : ∀ t x, |θ t x| ≤ Sθ t) (hSm : Measurable Sθ)
    (ν : Measure T) [IsProbabilityMeasure ν] (γ δ : ℝ≥0)
    (hint : Integrable (fun t => Sθ t * Real.exp (2 * Sθ t)) ν)
    (h : 4 * (γ + δ : ℝ≥0) * (q + 1) * ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν ≤ 1)
    {μ μ' : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1) (hμ' : μ' (Set.Icc (-1 : ℝ) 1) = 1)
    (hfix : dilutedFieldOperator θ ν (γ + δ) μ = μ) (hfix' : dilutedFieldOperator θ ν γ μ' = μ')
    (κ : Type*) [Fintype κ] :
    transportCost (fun z : (κ → ℝ) × (κ → ℝ) => ∑ i, edist (z.1 i) (z.2 i))
      (Measure.pi fun _ : κ => dilutedFieldOperator θ ν (γ + δ) μ')
      (Measure.pi fun _ : κ => μ) ≤ Fintype.card κ * (2 * δ) := by
  rw [← map_pi_map_spinDensity (dilutedFieldOperator θ ν (γ + δ) μ'), ← map_pi_map_spinDensity μ]
  refine (transportCost_map_integral_units_mul_le univ _ _).trans ?_
  rw [← continuousSpinOperator_map_spinDensity hθm hθ ν _ hμ']
  exact transportCost_pi_continuousSpinOperator_le hθm hθ hSm ν γ δ hint h
    (map_spinDensity_mem hμ) (map_spinDensity_mem hμ')
    (by rw [continuousSpinOperator_map_spinDensity hθm hθ ν _ hμ, hfix])
    (by rw [continuousSpinOperator_map_spinDensity hθm hθ ν _ hμ', hfix']) κ

/-- **Lemma 6.4.7 (6.96).** Under the rate comparison `N δ ≤ k p γ` of (6.75), where `p = q + 1`
and `γ = γ_- + δ` is the rate of the `N`-site system, the transport cost between the `k`-fold
products (over any index type with `k` elements) of `T_γ(μ_-)` and of `μ_γ` is at most
`2 k² p γ / N` (the book has the constant `4`, because its (6.75) loses a factor `2`). -/
theorem transportCost_pi_dilutedFieldOperator_le_div
    (hθm : Measurable (Function.uncurry θ)) (hθ : ∀ t x, |θ t x| ≤ Sθ t) (hSm : Measurable Sθ)
    (ν : Measure T) [IsProbabilityMeasure ν] (γ δ : ℝ≥0)
    (hint : Integrable (fun t => Sθ t * Real.exp (2 * Sθ t)) ν)
    (h : 4 * (γ + δ : ℝ≥0) * (q + 1) * ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν ≤ 1)
    {μ μ' : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1) (hμ' : μ' (Set.Icc (-1 : ℝ) 1) = 1)
    (hfix : dilutedFieldOperator θ ν (γ + δ) μ = μ) (hfix' : dilutedFieldOperator θ ν γ μ' = μ')
    (k N : ℕ) (κ : Type*) [Fintype κ] (hκ : Fintype.card κ = k) (hN : 0 < N)
    (hδ : (N : ℝ) * δ ≤ k * (q + 1) * ((γ + δ : ℝ≥0) : ℝ)) :
    transportCost (fun z : (κ → ℝ) × (κ → ℝ) => ∑ i, edist (z.1 i) (z.2 i))
      (Measure.pi fun _ : κ => dilutedFieldOperator θ ν (γ + δ) μ')
      (Measure.pi fun _ : κ => μ) ≤
        ENNReal.ofReal (2 * k ^ 2 * (q + 1) * ((γ + δ : ℝ≥0) : ℝ) / N) := by
  rw [← map_pi_map_spinDensity (dilutedFieldOperator θ ν (γ + δ) μ'), ← map_pi_map_spinDensity μ]
  refine (transportCost_map_integral_units_mul_le univ _ _).trans ?_
  rw [← continuousSpinOperator_map_spinDensity hθm hθ ν _ hμ']
  exact transportCost_pi_continuousSpinOperator_le_div hθm hθ hSm ν γ δ hint h
    (map_spinDensity_mem hμ) (map_spinDensity_mem hμ')
    (by rw [continuousSpinOperator_map_spinDensity hθm hθ ν _ hμ, hfix])
    (by rw [continuousSpinOperator_map_spinDensity hθm hθ ν _ hμ', hfix']) k N κ hκ hN hδ

end SpinGlasses
