/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpCavityPath
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpTimeDerivative

/-!
# Section 5.5, free energy: marginals of the interpolating cavity

Talagrand, *Spin Glasses* Vol. I, Section 5.5. The extended state of the interpolating cavity
(`cavityFieldVecBg` of `InterpCavityPath`) carries the Gaussian layer `ξ̂`. Integrating it out
(`InterpMarginal`) shows that every observable of the smart-path state `(σ, ξ₀)` has the same
Gibbs average under the interpolating cavity as under the smart-path Gibbs law of an effective
field energy; at `ψ = φ` this effective energy is the one of the interpolating system of
`InterpTimeDerivative` (`interpEff`).

* `exists_cos_sin_eq_sqrt`: the background angle `φ` with `cos φ = √s`, `sin φ = √(1-s)`;
* `SmartPathFieldPotential.cavityBgEffective`: the effective energy of the cavity is a field energy
  with the constants `(B, D, D₂ + D²)`;
* `integral_pi_tilted_cavityFieldEnergyBg_marginal`: the marginalization, for any finite spin law;
* `integral_pi_tilted_cavityFieldEnergyBg_self_marginal`: at `ψ = φ` the marginal is the smart-path
  Gibbs law of `interpEff[M, V, q, s, z]`, the system of Proposition 5.2.2 for the interpolating
  system.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function
open scoped SpinGlasses.InterpTimeNotation

namespace SpinGlasses

variable {N M : ℕ}

/-- For `0 ≤ s ≤ 1` the background angle `φ = arccos √s` of the interpolating system
(`√s S + √(1-s) θ = cos φ S + sin φ θ`) lies in `[0, π/2]`. -/
theorem exists_cos_sin_eq_sqrt {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    ∃ φ : ℝ, φ ∈ Set.Icc 0 (Real.pi / 2) ∧ Real.cos φ = Real.sqrt s ∧
      Real.sin φ = Real.sqrt (1 - s) := by
  have h1 : Real.sqrt s ≤ 1 := Real.sqrt_le_one.2 hs₁
  refine ⟨Real.arccos (Real.sqrt s), ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.2
    (Real.sqrt_nonneg _)⟩, Real.cos_arccos (by linarith [Real.sqrt_nonneg s]) h1, ?_⟩
  rw [Real.sin_arccos, Real.sq_sqrt hs₀]

/-- The coefficients `cos α_k` of the interpolating cavity are at most `1` in absolute value. -/
theorem abs_cavityBgCoeff_le (J : Finset (Fin M)) (φ ψ : ℝ) (k : Fin M) :
    |Real.cos (if k ∈ J then ψ else φ)| ≤ 1 := Real.abs_cos_le_one _

/-- The auxiliary field `ξ̂ ↦ Θ(ξ̂)` of the interpolating cavity is measurable. -/
theorem measurable_cavityBgShift (J : Finset (Fin M)) (q φ ψ : ℝ) (z : Fin M → ℝ) :
    Measurable fun (ξ : Fin M → ℝ) (k : Fin M) =>
      Real.sin (if k ∈ J then ψ else φ) * (Real.sqrt q * z k + Real.sqrt (1 - q) * ξ k) :=
  measurable_pi_iff.2 fun k => (((measurable_pi_apply k).const_mul _).const_add _).const_mul _

/-- **The effective energy of the interpolating cavity is a field energy** with the constants
`(B, D, D₂ + D²)`, for every removed set `J`, angles `φ`, `ψ` and every `q`, `z`. -/
theorem SmartPathFieldPotential.cavityBgEffective {V : (Fin M → ℝ) → ℝ}
    {V' V'' : Fin M → (Fin M → ℝ) → ℝ} {B D D₂ : ℝ}
    (hV : SmartPathFieldPotential V V' V'' B D D₂) (J : Finset (Fin M)) (q φ ψ : ℝ)
    (z : Fin M → ℝ) :
    ∃ V'e V''e : Fin M → (Fin M → ℝ) → ℝ,
      SmartPathFieldPotential (effectiveFieldEnergy V (fun k => Real.cos (if k ∈ J then ψ else φ))
        (fun (ξ : Fin M → ℝ) k =>
          Real.sin (if k ∈ J then ψ else φ) * (Real.sqrt q * z k + Real.sqrt (1 - q) * ξ k))
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)) V'e V''e B D (D₂ + D ^ 2) :=
  ⟨_, _, hV.effective (ν := Measure.pi fun _ : Fin M => gaussianReal 0 1)
    (abs_cavityBgCoeff_le J φ ψ) (measurable_cavityBgShift J q φ ψ z)⟩

/-- **The `(σ, ξ₀)` marginal of the interpolating cavity Gibbs law is a smart-path Gibbs law.**
At fixed disorder `ω` and fixed `z`, replica averages of observables of the smart-path states
under the Gibbs law of `cavityFieldEnergyBg` (base law `ρ ⊗ γ^M ⊗ γ^M` with any finite spin law
`ρ`) equal those under the smart-path Gibbs law of the effective field energy
`effectiveFieldEnergy V c Θ ν` with the cavity coefficients `c_k = cos α_k`,
`Θ_k = sin α_k θ_k`. -/
theorem integral_pi_tilted_cavityFieldEnergyBg_marginal {R F : Type*} [Fintype R]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ]
    {V : (Fin M → ℝ) → ℝ} (hVm : Measurable V) {B : ℝ} (hB : ∀ S, V S ≤ B)
    (J : Finset (Fin M)) (t q φ ψ : ℝ) (ω : SmartPathDisorder N M) (z : Fin M → ℝ)
    {f : (R → SmartPathState N M) → F}
    (hf : AEStronglyMeasurable f (Measure.pi fun _ : R => (smartBase[ρ, M]).tilted
      (smartPathFieldEnergy (effectiveFieldEnergy V (fun k => Real.cos (if k ∈ J then ψ else φ))
        (fun (ξ : Fin M → ℝ) k =>
          Real.sin (if k ∈ J then ψ else φ) * (Real.sqrt q * z k + Real.sqrt (1 - q) * ξ k))
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)) t ω))) :
    (∫ x : R → SmartPathState N M × (Fin M → ℝ), f (fun r => (x r).1)
      ∂(Measure.pi fun _ : R => ((smartBase[ρ, M]).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergyBg V J t q φ ψ ω z))) =
      ∫ a, f a ∂(Measure.pi fun _ : R => (smartBase[ρ, M]).tilted
        (smartPathFieldEnergy (effectiveFieldEnergy V (fun k => Real.cos (if k ∈ J then ψ else φ))
          (fun (ξ : Fin M → ℝ) k =>
            Real.sin (if k ∈ J then ψ else φ) * (Real.sqrt q * z k + Real.sqrt (1 - q) * ξ k))
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)) t ω)) := by
  have hS₀ : Measurable fun (a : SmartPathState N M) (j : Fin M) => smartPathField t ω a j :=
    measurable_pi_iff.2 fun k => by
      simp only [smartPathField_eq, smartPathFieldNoAux_eq]
      fun_prop
  have hD : Measurable fun a : SmartPathState N M =>
      ((a.1.2 : ℤ) : ℝ) * Real.sqrt (1 - t) * ω.2 := by fun_prop
  have e : cavityFieldEnergyBg V J t q φ ψ ω z = fun p : SmartPathState N M × (Fin M → ℝ) =>
      ((p.1.1.2 : ℤ) : ℝ) * Real.sqrt (1 - t) * ω.2 + V fun j =>
        Real.cos (if j ∈ J then ψ else φ) * smartPathField t ω p.1 j +
          Real.sin (if j ∈ J then ψ else φ) * (Real.sqrt q * z j + Real.sqrt (1 - q) * p.2 j) :=
    rfl
  have hDle : ∃ M₀ : ℝ, ∀ a : SmartPathState N M,
      ((a.1.2 : ℤ) : ℝ) * Real.sqrt (1 - t) * ω.2 ≤ M₀ := ⟨Real.sqrt (1 - t) * |ω.2|, fun a => by
    calc ((a.1.2 : ℤ) : ℝ) * Real.sqrt (1 - t) * ω.2
        ≤ |((a.1.2 : ℤ) : ℝ) * Real.sqrt (1 - t) * ω.2| := le_abs_self _
      _ = Real.sqrt (1 - t) * |ω.2| := by
        rw [abs_mul, abs_mul, Int.abs_units_cast_eq_one, one_mul,
          abs_of_nonneg (Real.sqrt_nonneg _)]⟩
  obtain ⟨M₀, hM₀⟩ := hDle
  rw [e]
  exact integral_pi_tilted_add_effectiveFieldEnergy (smartBase[ρ, M])
    (Measure.pi fun _ : Fin M => gaussianReal 0 1) hD hM₀ hVm hB
    (measurable_cavityBgShift J q φ ψ z) hS₀ hf

/-- At `ψ = φ` the effective energy of the interpolating cavity is `interpEff` (`c = √s`,
`Θ = √(1-s) θ`) of the interpolating system, whenever `cos φ = √s` and `sin φ = √(1-s)`. -/
theorem effectiveFieldEnergy_bg_self_eq_interpEff (V : (Fin M → ℝ) → ℝ) (J : Finset (Fin M))
    (q φ s : ℝ) (z : Fin M → ℝ) (hc : Real.cos φ = Real.sqrt s)
    (hs : Real.sin φ = Real.sqrt (1 - s)) :
    effectiveFieldEnergy V (fun k => Real.cos (if k ∈ J then φ else φ))
      (fun (ξ : Fin M → ℝ) k =>
        Real.sin (if k ∈ J then φ else φ) * (Real.sqrt q * z k + Real.sqrt (1 - q) * ξ k))
      (Measure.pi fun _ : Fin M => gaussianReal 0 1) = interpEff[M, V, q, s, z] := by
  simp only [ite_self, hc, hs]

/-- **The `(σ, ξ₀)` marginal of the interpolating system is the smart path of `interpEff`.** At
`ψ = φ` (`cos φ = √s`, `sin φ = √(1-s)`) the Gibbs law of `cavityFieldEnergyBg` is the interpolating
Gibbs law `ν_{t,s}`, and its smart-path marginal is the Gibbs law of `interpEff[M, V, q, s, z]`
of `InterpTimeDerivative` (with the spin law `ρ`, e.g. `extSpin[N, b]`). -/
theorem integral_pi_tilted_cavityFieldEnergyBg_self_marginal {R F : Type*} [Fintype R]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ]
    {V : (Fin M → ℝ) → ℝ} (hVm : Measurable V) {B : ℝ} (hB : ∀ S, V S ≤ B)
    (J : Finset (Fin M)) (t q φ s : ℝ) (hc : Real.cos φ = Real.sqrt s)
    (hs : Real.sin φ = Real.sqrt (1 - s)) (ω : SmartPathDisorder N M) (z : Fin M → ℝ)
    {f : (R → SmartPathState N M) → F}
    (hf : AEStronglyMeasurable f (Measure.pi fun _ : R => (smartBase[ρ, M]).tilted
      (smartPathFieldEnergy interpEff[M, V, q, s, z] t ω))) :
    (∫ x : R → SmartPathState N M × (Fin M → ℝ), f (fun r => (x r).1)
      ∂(Measure.pi fun _ : R => ((smartBase[ρ, M]).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergyBg V J t q φ φ ω z))) =
      ∫ a, f a ∂(Measure.pi fun _ : R => (smartBase[ρ, M]).tilted
        (smartPathFieldEnergy interpEff[M, V, q, s, z] t ω)) := by
  have e := effectiveFieldEnergy_bg_self_eq_interpEff V J q φ s z hc hs
  rw [integral_pi_tilted_cavityFieldEnergyBg_marginal hVm hB J t q φ φ ω z (by rw [e]; exact hf), e]

end SpinGlasses
