/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiUnique
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldEnergyNotation
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpCavityMarginal
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpCavityPath
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpMarginal

/-!
# Notation for the interpolating cavity (Propositions 5.5.1 and 5.5.2)

Talagrand, *Spin Glasses* Vol. I, Section 5.5.  The statements of Proposition 5.5.1, (5.69),
(5.70), (5.76) and Proposition 5.5.2, (5.77), for the interpolating system are nested integrals over
the extended Gibbs laws of `cavityFieldEnergyBg` and over the smart-path Gibbs laws of the effective
energy of the interpolating system.  These scoped notations (`open scoped
SpinGlasses.FieldEnergyNotation`) shorten them; every variable bound and every parameter is an
explicit argument.

* `𝔼νBg⟨F⟩[p, σ; ρ, R, V, J, t, q, φ, ψ, P]`: the quenched replica average of `F` over the extended
  Gibbs law of `cavityFieldEnergyBg V J t q φ ψ` with the spin law `ρ` (the book's `ν_{t,ψ}(F)`
  for the cavity with background angle `φ`);
* `𝔼ρ⟨F⟩[p, σ; ρ, R, W, t, P]`: the same for the smart-path Gibbs law of the `z`-dependent field
  energy `W z` (for `W z = bgEff[M, V, q, φ, z]` the spin marginal of the interpolating system);
* `Rov[N, σ, q]`: the overlap `R₁₂ - q` of two replicas of the spins over `N + 1` sites;
* `bgEff[M, V, q, φ, z]`: the effective field energy of the background fields
  `cos φ S_k + sin φ θ_k`, `θ_k = √q z_k + √(1-q) ξ̂_k`, obtained by integrating `ξ̂` out.

The case `φ = 0` of the effective energy is `V` itself (`bgEff_zero`), and the average of a
`z`-independent smart-path energy does not depend on the average over `z`
(`integral_integral_pi_tilted_smartPathFieldEnergy_zero_angle`).  At `ψ = φ` the spin marginal of
the extended Gibbs law is the smart-path law of `bgEff`
(`integral_integral_pi_tilted_cavityFieldEnergyBg_self_marginal_spin`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function

namespace SpinGlasses.FieldEnergyNotation

/-- `𝔼νBg⟨F⟩[p, σ; ρ, R, V, J, t, q, φ, ψ, P]` is the quenched average over `p = (ω, z)` (law `P`)
of the `R`-replica average of `F` over the extended Gibbs law of `cavityFieldEnergyBg V J t q φ ψ`
with the spin law `ρ`: angle `ψ` on the removed constraints `J`, background angle `φ` off `J`. -/
scoped macro "𝔼νBg⟨" F:term "⟩[" p:ident ", " σ:ident "; " ρ:term ", " R:term ", " V:term ", "
    J:term ", " t:term ", " q:term ", " φ:term ", " ψ:term ", " P:term "]" : term =>
  `(∫ $p:ident, ∫ $σ:ident : $R → SmartPathState _ _ × (Fin _ → ℝ), $F
    ∂(Measure.pi fun _ : $R => ((smartBase[$ρ, _]).prod
      (Measure.pi fun _ : Fin _ => gaussianReal 0 1)).tilted
        (cavityFieldEnergyBg $V $J $t $q $φ $ψ ($p).1 ($p).2)) ∂$P)

/-- `𝔼ρ⟨F⟩[p, σ; ρ, R, W, t, P]` is the quenched average over `p = (ω, z)` (law `P`) of the
`R`-replica average of `F` over the smart-path Gibbs law with spin law `ρ` of the field energy
`W z` (a `z`-dependent field energy; for `W z = bgEff[M, V, q, φ, z]` this is the spin marginal of
the interpolating cavity). -/
scoped macro "𝔼ρ⟨" F:term "⟩[" p:ident ", " σ:ident "; " ρ:term ", " R:term ", " W:term ", "
    t:term ", " P:term "]" : term =>
  `(∫ $p:ident, ∫ $σ:ident : $R → SmartPathState _ _, $F
    ∂(Measure.pi fun _ : $R => (smartBase[$ρ, _]).tilted
      (smartPathFieldEnergy ($W ($p).2) $t ($p).1)) ∂$P)

/-- The overlap `R₁₂ - q` of two replicas of the spins `(σ_{<N}, σ_N)`, over `N + 1` sites. -/
scoped notation "Rov[" N ", " σ ", " q "]" =>
  ((∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) +
    (((σ 0).2 : ℤ) : ℝ) * (((σ 1).2 : ℤ) : ℝ)) / ((N : ℝ) + 1) - q

/-- The effective field energy of the cavity at the background angle `φ` (any real `φ`):
`c_k = cos φ`, `Θ_k = sin φ (√q z_k + √(1-q) ξ̂_k)`, `ξ̂` integrated out against `γ^M`.  For
`cos φ = √s` it is `interpEff` of the interpolating system
(`effectiveFieldEnergy_bg_self_eq_interpEff`). -/
scoped notation "bgEff[" M ", " V ", " q ", " φ ", " z "]" =>
  effectiveFieldEnergy V (fun _ : Fin M => Real.cos φ)
    (fun (ξ : Fin M → ℝ) (k : Fin M) => Real.sin φ * (Real.sqrt q * z k + Real.sqrt (1 - q) * ξ k))
    (Measure.pi fun _ : Fin M => gaussianReal 0 1)

end SpinGlasses.FieldEnergyNotation

namespace SpinGlasses

open scoped FieldEnergyNotation

/-- Without the background angle (`φ = 0`) the effective energy is the energy itself: the fields
are the smart-path fields and the auxiliary Gaussian layer is not seen. -/
theorem bgEff_zero {M : ℕ} (V : (Fin M → ℝ) → ℝ) (q : ℝ) (z S : Fin M → ℝ) :
    bgEff[M, V, q, 0, z] S = V S := by
  simp [effectiveFieldEnergy]

/-- At `φ = 0` the effective energy is independent of `z`, so the quenched average over
`p = (ω, z)` of a smart-path average of the effective energy is the average over `ω` of the
smart-path average of `V`. -/
theorem integral_integral_pi_tilted_smartPathFieldEnergy_zero_angle {N M : ℕ} {R : Type*}
    [Fintype R] {ρ : Measure (PerceptronSpin N)} (V : (Fin M → ℝ) → ℝ) (q t : ℝ)
    (F : SmartPathDisorder N M → (R → SmartPathState N M) → ℝ)
    (P : Measure (SmartPathDisorder N M)) [SFinite P] :
    𝔼ρ⟨F p.1 σ⟩[p, σ; ρ, R, fun z => bgEff[M, V, q, 0, z], t,
        P.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] =
      ∫ ω, ∫ σ : R → SmartPathState N M, F ω σ ∂(Measure.pi fun _ : R =>
        (smartBase[ρ, M]).tilted (smartPathFieldEnergy V t ω)) ∂P := by
  have e : ∀ z : Fin M → ℝ, bgEff[M, V, q, 0, z] = V := fun z => funext (bgEff_zero V q z)
  simp only [e]
  rw [integral_fun_fst (μ := P) (ν := Measure.pi fun _ : Fin M => gaussianReal 0 1)
    (fun ω => ∫ σ : R → SmartPathState N M, F ω σ ∂(Measure.pi fun _ : R =>
      (smartBase[ρ, M]).tilted (smartPathFieldEnergy V t ω)))]
  simp

/-- **One replica.** The quenched average over the one-replica product of the extended Gibbs laws
of `cavityFieldEnergyBg` is the quenched average over the extended Gibbs law itself. -/
theorem integral_integral_nuBg_fin_one {N M : ℕ} (ρ : Measure (PerceptronSpin N))
    (V : (Fin M → ℝ) → ℝ) (J : Finset (Fin M)) (t q φ ψ : ℝ)
    (G : SmartPathDisorder N M × (Fin M → ℝ) → SmartPathState N M × (Fin M → ℝ) → ℝ)
    (P : Measure (SmartPathDisorder N M × (Fin M → ℝ))) :
    𝔼νBg⟨G p (σ 0)⟩[p, σ; ρ, Fin 1, V, J, t, q, φ, ψ, P] =
      𝔼Bg⟨G p a⟩[p, a; ρ, V, J, t, q, φ, ψ, P] :=
  integral_congr_ae (ae_of_all _ fun p => integral_pi_unique _ (G p))

/-- **The smart path is the extended system at `φ = 0` with the counting measure.** The quenched
smart-path Gibbs average of an observable `F` of the disorder and of the fields `S_{k,t}` is the
average over the extended Gibbs law of the cavity without removed constraints, background angle `0`
and spin law the counting measure: the extra layer `ξ̂` of the extended state does not enter the
energy. -/
theorem integral_integral_smartPath_eq_cavityBg {N M : ℕ} (V : (Fin M → ℝ) → ℝ) (t q : ℝ)
    (F : (Fin M → ℝ) → ℝ) (P : Measure (SmartPathDisorder N M)) [SFinite P] :
    𝔼⟨F (smartPathField t ω x)⟩[ω, x; V, t, P] =
      𝔼Bg⟨F (cavityFieldVecBg ∅ t q 0 0 p.1 p.2 a)⟩[p, a; Measure.count, V, ∅, t, q, 0, 0,
        P.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] := by
  have hE (p : SmartPathDisorder N M × (Fin M → ℝ)) :
      cavityFieldEnergyBg V ∅ t q 0 0 p.1 p.2 = cavityFieldEnergy V ∅ t q 0 p.1 p.2 :=
    funext fun x => (cavityFieldEnergy_eq_bg _ _ t q 0 p.1 p.2 x).symm
  have h (p : SmartPathDisorder N M × (Fin M → ℝ)) :
      ∫ a : SmartPathState N M × (Fin M → ℝ), F (cavityFieldVecBg ∅ t q 0 0 p.1 p.2 a)
          ∂(((smartBase[Measure.count, M]).prod (Measure.pi fun _ : Fin M =>
            gaussianReal 0 1)).tilted (cavityFieldEnergyBg V ∅ t q 0 0 p.1 p.2)) =
        ∫ x, F (smartPathField t p.1 x)
          ∂((smartPathBase N M).tilted (smartPathFieldEnergy V t p.1)) := by
    simp only [← cavityFieldVec_eq_bg, hE, cavityFieldVec_zero]
    rw [← integral_pi_unique (ι := Unit), ← integral_pi_unique (ι := Unit)
      ((smartPathBase N M).tilted (smartPathFieldEnergy V t p.1))]
    exact integral_pi_tilted_cavityFieldEnergy_zero (R := Unit) V ∅ t q p.1 p.2
      fun σ => F (smartPathField t p.1 (σ default))
  simp only [h]
  rw [integral_fun_fst (μ := P) (ν := Measure.pi fun _ : Fin M => gaussianReal 0 1)
    fun ω => ∫ x, F (smartPathField t ω x)
      ∂((smartPathBase N M).tilted (smartPathFieldEnergy V t ω))]
  simp

/-- **The spin marginal at `ψ = φ`, quenched.** For an observable of the spins of the replicas,
the average over the extended Gibbs law of `cavityFieldEnergyBg V J t q φ φ` is the smart-path
average of the effective energy `bgEff`. -/
theorem integral_integral_pi_tilted_cavityFieldEnergyBg_self_marginal_spin {N M : ℕ} {R : Type*}
    [Fintype R]
    {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] {V : (Fin M → ℝ) → ℝ}
    (hVm : Measurable V) {B : ℝ} (hB : ∀ S, V S ≤ B) (J : Finset (Fin M)) (t q φ : ℝ)
    (P : Measure (SmartPathDisorder N M × (Fin M → ℝ)))
    (F : (R → PerceptronSpin N) → ℝ) :
    𝔼νBg⟨F (fun r => (σ r).1.1)⟩[p, σ; ρ, R, V, J, t, q, φ, φ, P] =
      𝔼ρ⟨F (fun r => (σ r).1)⟩[p, σ; ρ, R, fun z => bgEff[M, V, q, φ, z], t, P] := by
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  have h := integral_pi_tilted_cavityFieldEnergyBg_marginal (R := R) (ρ := ρ) hVm hB J t q φ φ
    p.1 p.2 (f := fun a : R → SmartPathState N M => F (fun r => (a r).1))
    ((measurable_of_finite F).comp (measurable_pi_iff.2 fun r =>
      measurable_fst.comp (measurable_pi_apply r))).aestronglyMeasurable
  simpa only [ite_self] using h

end SpinGlasses
