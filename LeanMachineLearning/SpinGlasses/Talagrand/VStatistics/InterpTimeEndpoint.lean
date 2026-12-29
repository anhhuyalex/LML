/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiSnoc
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.ProductTiltedMarginal
import LeanMachineLearning.ForMathlib.Probability.Gibbs.SiteSymmetry
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.GaussianFieldSplit
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathEndpoints
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityModel
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpTimeDerivativeIntegrated
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import TauCeti.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpTimeDerivative

/-!
# Section 5.5, free energy: the terminal endpoint `t = 1` of the interpolating smart path

Talagrand, *Spin Glasses* Vol. I, Section 5.5, (5.86)--(5.87). At `t = 1` the auxiliary Gaussian
spins and the last field drop out of the smart path, so the smart path of the effective energy
with the external spin law (`InterpTimeDerivative`) is the Gibbs measure of the `(N+1)`-spin
interpolating system with its Gaussian layer integrated out (`InterpMarginal`). This identifies
the right-hand side `ν_{1,s}` of the Grönwall bounds with the interpolating average `ν_s`.

* `integral_pi_smartPathFieldEnergy_one_extSpin`: the `t = 1` endpoint with the external spin law
  (the case `b = 0` is `integral_pi_smartPathFieldEnergy_one`);
* `integral_integral_pi_smartPathFieldEnergy_one_extSpin_eq`: the same after the average over the
  smart-path disorder `(g, a, y)` (the case `b = 0` is
  `integral_integral_pi_smartPathFieldEnergy_one_eq`);
* `integral_integral_integral_pi_interpEffective_one_eq`: `ν_{1,s}(F) = ν_s(F)`, the average over
  `(z, z')` of the `t = 1` smart-path averages equals the spin-only replica average of
  the interpolating Gibbs law, averaged over `ω = ((g, z), z')`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function
open scoped NNReal SpinGlasses.InterpTimeNotation

namespace SpinGlasses

/-- **The endpoint `t = 1` with the external field.** A spin-only replica average at `t = 1`
with the external spin law `extSpin[N, b]` equals the Gibbs average of the `(N + 1)`-spin system
with the energy `∑_i τ_i b_i + V((N+1)^{-1/2} ∑_i g_{k,i} τ_i)`. (The case `b = 0` is
`integral_pi_smartPathFieldEnergy_one`, whose proof is followed.) -/
theorem integral_pi_smartPathFieldEnergy_one_extSpin {N M : ℕ} {R : Type*} [Fintype R]
    (V : (Fin M → ℝ) → ℝ) (b : Fin (N + 1) → ℝ)
    (g : Fin M → Fin (N + 1) → ℝ) (y : ℝ) (F : (R → Fin (N + 1) → ℤˣ) → ℝ) :
    ∫ x : R → SmartPathState N M,
      F (fun r => Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (x r).1.1 (x r).1.2)
      ∂(Measure.pi fun _ : R => (smartBase[extSpin[N, b], M]).tilted
        (smartPathFieldEnergy V 1 ((fun k i => g k i.castSucc, fun k => g k (Fin.last N)), y))) =
    ∫ σ : R → Fin (N + 1) → ℤˣ, F σ ∂(Measure.pi fun _ : R =>
      (Measure.count : Measure (Fin (N + 1) → ℤˣ)).tilted
      (fun τ : Fin (N + 1) → ℤˣ => (∑ i, ((τ i : ℤ) : ℝ) * b i) +
        V fun k => (Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g k i * ((τ i : ℤ) : ℝ))) := by
  let e : ((Fin N → ℤˣ) × ℤˣ) ≃ (Fin (N + 1) → ℤˣ) :=
    (MeasurableEquiv.finSuccProd ℤˣ N).symm.toEquiv
  have he (σ : (Fin N → ℤˣ) × ℤˣ) : e σ = Fin.snoc σ.1 σ.2 :=
    MeasurableEquiv.finSuccProd_symm_apply N σ
  let H : (Fin (N + 1) → ℤˣ) → ℝ := fun τ => (∑ i, ((τ i : ℤ) : ℝ) * b i) +
    V fun k => (Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g k i * ((τ i : ℤ) : ℝ)
  have hreindex := integral_pi_count_tilted_equiv (R := R) e H F
  refine Eq.trans ?_ hreindex.symm
  set ω : SmartPathDisorder N M := ((fun k i => g k i.castSucc, fun k => g k (Fin.last N)), y)
  have hH : (fun σ => H (e σ)) = fun σ => (∑ i : Fin (N + 1),
      (((Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (Prod.fst σ) (Prod.snd σ) i : ℤˣ) : ℤ) : ℝ) *
        b i) + V fun k => smartPathFieldNoAux 1 ω (σ, 0) k := by
    funext σ
    dsimp only [H]
    rw [he]
    congr 2
    funext k
    simpa only [smartPathFieldNoAux, div_one, one_div, Real.sqrt_inv, Nat.cast_add,
      Nat.cast_one] using normalized_constraint_field_snoc σ.1 σ.2 (g k)
  have hEn : smartPathFieldEnergy V 1 ω = fun x : SmartPathState N M =>
      V fun k => smartPathFieldNoAux 1 ω (x.1, 0) k := by
    funext x
    simp [smartPathFieldEnergy_eq, smartPathField_eq, smartPathFieldNoAux_eq]
  rw [hH, tilted_smartBase_extSpin b, hEn]
  have := integral_pi_tilted_prod_comp_fst (μ := (Measure.count : Measure (PerceptronSpin N)))
    (ν := Measure.pi fun _ : Fin M => gaussianReal 0 1) (R := R)
    (E₁ := fun σ : PerceptronSpin N => (∑ i : Fin (N + 1), (((Fin.snoc (α := fun _ : Fin (N + 1) =>
      ℤˣ) (Prod.fst σ) (Prod.snd σ) i : ℤˣ) : ℤ) : ℝ) * b i) +
        V fun k => smartPathFieldNoAux 1 ω (σ, 0) k)
    Integrable.of_finite (f := fun σ : R → PerceptronSpin N => F (fun r => e (σ r)))
    (measurable_of_finite _)
  simpa only [he] using this


/-- **The terminal identity `ν_1 = ν` with the external field, at fixed `b`.** For `Pold` the
standard Gaussian old couplings and any `v`, the quenched `t = 1` smart-path average with the
external spin law is the average over the Gaussian matrix `g` of the `(N + 1)`-spin Gibbs average
with the energy `∑_i τ_i b_i + V((N+1)^{-1/2} ∑_i g_{k,i} τ_i)`. -/
theorem integral_integral_pi_smartPathFieldEnergy_one_extSpin_eq {N M : ℕ} {R : Type*}
    [Fintype R] (V : (Fin M → ℝ) → ℝ) (b : Fin (N + 1) → ℝ) (v : ℝ≥0)
    (F : (R → Fin (N + 1) → ℤˣ) → ℝ) :
    ∫ ω, ∫ x : R → SmartPathState N M,
        F (fun r => Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (x r).1.1 (x r).1.2)
        ∂(Measure.pi fun _ : R => (smartBase[extSpin[N, b], M]).tilted
          (smartPathFieldEnergy V 1 ω))
        ∂smartPathDisorder
          (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1) v =
      ∫ g : Fin M → Fin (N + 1) → ℝ, ∫ σ : R → Fin (N + 1) → ℤˣ, F σ
        ∂(Measure.pi fun _ : R =>
          (Measure.count : Measure (Fin (N + 1) → ℤˣ)).tilted
            fun τ : Fin (N + 1) → ℤˣ => (∑ i, ((τ i : ℤ) : ℝ) * b i) +
              V fun k => (Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g k i * ((τ i : ℤ) : ℝ))
        ∂(Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) := by
  simp_rw [smartPathFieldEnergy_one_eq V]
  exact (integral_smartPathDisorder_eq_integral_pi v fun ga => ∫ x : R → SmartPathState N M,
    F (fun r => Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (x r).1.1 (x r).1.2)
    ∂(Measure.pi fun _ : R => (smartBase[extSpin[N, b], M]).tilted
      (smartPathFieldEnergy V 1 (ga, 0)))).trans
    (integral_congr_ae (ae_of_all _ fun g =>
      integral_pi_smartPathFieldEnergy_one_extSpin V b g 0 F))

/-- The replica average of the `(N + 1)`-spin interpolating system, as a function of the disorder
`(g, z, z')`, is integrable for the product Gaussian law. -/
private theorem integrable_integral_pi_count_tilted_interpEff {N M : ℕ} {R : Type*} [Fintype R]
    {V : (Fin M → ℝ) → ℝ} (hV : Measurable V) (q r s : ℝ) (F : (R → Fin (N + 1) → ℤˣ) → ℝ)
    {P : Measure ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ) × (Fin (N + 1) → ℝ))}
    [IsFiniteMeasure P] :
    Integrable (fun w => ∫ σ, F σ ∂(Measure.pi fun _ : R =>
      (Measure.count : Measure (Fin (N + 1) → ℤˣ)).tilted fun τ => (∑ i, ((τ i : ℤ) : ℝ) *
        (Real.sqrt (1 - s) * w.2.2 i * Real.sqrt r)) + interpEff[M, V, q, s, w.2.1] fun k =>
          (Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, w.1 k i * ((τ i : ℤ) : ℝ))) P := by
  refine integrable_integral_pi_count_tilted_det (R := R) (P := P)
    (g := fun (τ : Fin (N + 1) → ℤˣ) w => (∑ i, ((τ i : ℤ) : ℝ) *
      (Real.sqrt (1 - s) * w.2.2 i * Real.sqrt r)) + interpEff[M, V, q, s, w.2.1] fun k =>
        (Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, w.1 k i * ((τ i : ℤ) : ℝ))
    (fun τ => (Measurable.add (by fun_prop) ?_).aemeasurable) F
  exact (measurable_interpEff hV q s).comp (by fun_prop :
    Measurable fun w : (Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ) × (Fin (N + 1) → ℝ) =>
      (w.2.1, fun k => (Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, w.1 k i * ((τ i : ℤ) : ℝ)))

/-- **The terminal identity `ν_{1,s} = ν_s` for the interpolating system.** The quenched
`t = 1` smart-path average with the external spin law, averaged over `z`, `z'` (with
`b_i = √(1-s) z'_i √r`) and the smart-path disorder `(g, a, y)`, is the spin-only replica average
of the interpolating Gibbs law of `interpEnergy` (5.87) on the state `(σ, ξ)`, averaged over
`ω = ((g, z), z')`. For two replicas this is the `𝔼ᵢ` average. -/
theorem integral_integral_integral_pi_interpEffective_one_eq {N M : ℕ} {R : Type*} [Fintype R]
    {V : (Fin M → ℝ) → ℝ} (hV : Measurable V) {B : ℝ} (hB : ∀ S, V S ≤ B) (q r s : ℝ)
    (v : ℝ≥0) (F : (R → Fin (N + 1) → ℤˣ) → ℝ) :
    ∫ p : (Fin M → ℝ) × (Fin (N + 1) → ℝ), ∫ ω, ∫ x : R → SmartPathState N M,
        F (fun r => Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (x r).1.1 (x r).1.2)
        ∂(Measure.pi fun _ : R => (smartBase[extSpin[N, fun i =>
            Real.sqrt (1 - s) * p.2 i * Real.sqrt r], M]).tilted
          (smartPathFieldEnergy interpEff[M, V, q, s, p.1] 1 ω))
        ∂smartPathDisorder
          (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1) v
      ∂((Measure.pi fun _ : Fin M => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)) =
      ∫ ω, ∫ x : R → InterpState N M, F (fun i => (x i).1)
        ∂(Measure.pi fun _ : R => (interpBase N M).tilted (interpEnergy N M V q r s ω))
        ∂interpDisorderLaw N M := by
  have hint := integrable_integral_pi_count_tilted_interpEff hV q r s F
    (P := (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
      ((Measure.pi fun _ : Fin M => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)))
  simp_rw [fun p : (Fin M → ℝ) × (Fin (N + 1) → ℝ) =>
    integral_integral_pi_smartPathFieldEnergy_one_extSpin_eq interpEff[M, V, q, s, p.1]
      (fun i => Real.sqrt (1 - s) * p.2 i * Real.sqrt r) v F]
  refine (integral_prod_symm _ hint).symm.trans
    (((measurePreserving_prodAssoc _ _ _).integral_comp' _).symm.trans
      (integral_congr_ae (ae_of_all _ fun ω => ?_)))
  beta_reduce
  rw [integral_pi_tilted_interpEnergy_marginal hV hB q r s ω F]
  simp only [MeasurableEquiv.prodAssoc, MeasurableEquiv.coe_mk, Equiv.prodAssoc_apply, mul_assoc]

end SpinGlasses
