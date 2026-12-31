/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaTwoCavity
import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedBlockSplit
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityBgNotation
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityInterpolation
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointDerivative
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import TauCeti.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPoint
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProdFactorization
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityModel

/-!
# The endpoint `s = 0` of the interpolation of Proposition 5.5.1

Talagrand, *Spin Glasses* Vol. I, Section 5.5, proof of Proposition 5.5.1, (5.73)--(5.74).
At `s = 0` the interpolating energy `interpFieldEnergy … 0` is the smart-path energy of the deleted
system plus the decoupled tilt `∑_{j ∈ J} γ(θ_j)`, `θ_j = √q z_j + √(1 - q) ξ̂_j`, so the average
`ν_{t,0}` factors into the deleted Gibbs average and an average in `(z, ξ̂)`.

* `SpinGlasses.integral_integral_pi_tilted_interp_zero_spin`: for an observable of the spins only,
  `ψ(0) = E⟨f⟩_{t,~}`, the easy half of (5.73);
* `SpinGlasses.integral_integral_pi_tilted_interp_zero_mulBg`: the endpoint factorizes for a product
  `f(spins) · G(z, ξ̂)`, with a background angle off `J` and any finite spin law; the statements
  `…_spinBg` (`G = 1`) and `…_pairTripleBg` (`G = α² B₀`) are its cases;
* `SpinGlasses.integral_integral_pi_tilted_interp_zero_pairTriple`: for the observable
  `α² B₀ f` of (5.36), `ψ(0) = r* E⟨f⟩_{t,~}` with `r*` of (5.67); the `(z, ξ̂)` average is computed
  by `MeasureTheory.integral_integral_pi_tilted_pi_two_cavity` and the derivative
  `γ' = α ∫∫ w(·, θ) d(tilted)` of (5.68),
  `hasDerivAt_of_tiltedFieldOperator_fixedPoint_pairPotential`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal SpinGlasses.FieldEnergyNotation

namespace SpinGlasses

section Endpoint

variable {N M : ℕ}

/-- **`ψ(0)` for an observable of the spins only (the easy half of (5.73)): the `ν_{t,0}`-average at
`s = 0` equals `E⟨f⟩_{t,~}`.** The energy is a sum of a smart-path energy of the deleted system and
a tilt in `(z, ξ̂)`; the second factor integrates to `1` because the tilt of a bounded energy is a
probability measure. From `cavityFieldEnergy_interpFieldEnergy_zero` and the model-free
`integral_pi_tilted_prod_add_comp_fst`. -/
theorem integral_integral_pi_tilted_interp_zero_spin {R : Type*} [Fintype R] {u : ℝ → ℝ → ℝ}
    {c : ℝ} {γ : ℝ → ℝ} (hγ : Measurable γ) {B : ℝ} (hγb : ∀ y, |γ y| ≤ B) (J : Finset (Fin M))
    (t q : ℝ) (v : ℝ≥0) {Pold : Measure (Fin M → Fin N → ℝ)} [SFinite Pold]
    (f : (R → PerceptronSpin N) → ℝ) :
    𝔼ν⟨f (fun r => (σ r).1.1)⟩[p, σ; R, interpFieldEnergy c u γ J 0, J, t, q, Real.pi / 2,
        (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] =
      𝔼ᴿ⟨f (fun r => (σ r).1)⟩[ω, σ; R, VK[c, u, Jᶜ], t, smartPathDisorder Pold v] := by
  have hkey : ∀ p : SmartPathDisorder N M × (Fin M → ℝ),
      ∫ σ : R → SmartPathState N M × (Fin M → ℝ), f (fun r => (σ r).1.1)
        ∂(Measure.pi fun _ : R => ((smartPathBase N M).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
            (cavityFieldEnergy (interpFieldEnergy c u γ J 0) J t q (Real.pi / 2) p.1 p.2)) =
      ∫ σ : R → SmartPathState N M, f (fun r => (σ r).1)
        ∂(Measure.pi fun _ : R => (smartPathBase N M).tilted
          (smartPathFieldEnergy (VK[c, u, Jᶜ]) t p.1)) := fun p => by
    have hE : cavityFieldEnergy (interpFieldEnergy c u γ J 0) J t q (Real.pi / 2) p.1 p.2 =
        fun x => smartPathFieldEnergy (VK[c, u, Jᶜ]) t p.1 x.1 +
          ∑ j ∈ J, γ (√q * p.2 j + √(1 - q) * x.2 j) :=
      funext fun x => cavityFieldEnergy_interpFieldEnergy_zero t q p.1 p.2 x
    rw [hE]
    have hprob : IsProbabilityMeasure ((Measure.pi fun _ : Fin M => gaussianReal 0 1).tilted
        fun b : Fin M → ℝ => ∑ j ∈ J, γ (√q * p.2 j + √(1 - q) * b j)) :=
      isProbabilityMeasure_tilted_of_ae_le (C := J.card * B)
        (Finset.measurable_sum _ fun j _ => hγ.comp (by fun_prop)).aemeasurable
        (ae_of_all _ fun b => (Finset.sum_le_card_nsmul _ _ B fun j _ =>
          (le_abs_self _).trans (hγb _)).trans (by simp))
    exact integral_pi_tilted_prod_add_comp_fst
      (μ := smartPathBase N M) (ν := Measure.pi fun _ : Fin M => gaussianReal 0 1)
      (smartPathFieldEnergy (VK[c, u, Jᶜ]) t p.1)
      (fun b : Fin M → ℝ => ∑ j ∈ J, γ (√q * p.2 j + √(1 - q) * b j))
      (fun a : R → SmartPathState N M => f (fun r => (a r).1))
  have : SFinite (smartPathDisorder Pold v) := by
    rw [smartPathDisorder_eq]; infer_instance
  simp only [hkey]
  exact (integral_fun_fst (μ := smartPathDisorder Pold v)
    (ν := Measure.pi fun _ : Fin M => gaussianReal 0 1)
    (fun ω => ∫ σ : R → SmartPathState N M, f (fun r => (σ r).1)
      ∂(Measure.pi fun _ : R => (smartPathBase N M).tilted
        (smartPathFieldEnergy (VK[c, u, Jᶜ]) t ω)))).trans (by rw [probReal_univ, one_smul])

/-- **The `(z, ξ̂)` factor of (5.73)--(5.74) is `r*`.** For a fixed point `γ` of Lemma 5.4.2 at
density `α`, three distinct removed constraints `k₀, k₁, k₂ ∈ J` and two distinct replicas, the
average over `z` of the replica average of
`α² w(θ^{r₁}_{k₀}, θ^{r₁}_{k₁}) w(θ^{r₂}_{k₀}, θ^{r₂}_{k₂})` (`θ^r_k = √q z_k + √(1 - q) b_{r,k}`)
under the decoupled tilt `∑_{j ∈ J} γ(θ_j)` is the number
`r* = E (E_ξ γ'(θ) e^{γ(θ)} / E_ξ e^{γ(θ)})²` of (5.67). The two-cavity computation
`integral_integral_pi_tilted_pi_two_cavity` and `α g = γ'` of (5.68). -/
theorem integral_integral_pi_tilted_pairTriple_eq {R : Type*} [Fintype R] {u w w₁ : ℝ → ℝ → ℝ}
    {D : ℝ} (hu : PairPotential u w w₁ D) {α : ℝ} {γ : ℝ → ℝ} {q : ℝ}
    (hγfix : ∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
      (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y)
    {J : Finset (Fin M)} {k₀ k₁ k₂ : Fin M} (hk₀ : k₀ ∈ J) (hk₁ : k₁ ∈ J)
    (hk₂ : k₂ ∈ J) (h01 : k₀ ≠ k₁) (h02 : k₀ ≠ k₂) (h12 : k₁ ≠ k₂) {r₁ r₂ : R} (hr : r₁ ≠ r₂) :
    ∫ z : Fin M → ℝ, ∫ b : R → Fin M → ℝ, α ^ 2 *
        (w (√q * z k₀ + √(1 - q) * b r₁ k₀) (√q * z k₁ + √(1 - q) * b r₁ k₁) *
          w (√q * z k₀ + √(1 - q) * b r₂ k₀) (√q * z k₂ + √(1 - q) * b r₂ k₂))
        ∂(Measure.pi fun _ : R => (Measure.pi fun _ : Fin M => gaussianReal 0 1).tilted
            fun b : Fin M → ℝ => ∑ j ∈ J, γ (√q * z j + √(1 - q) * b j))
        ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1) =
      ∫ z, (∫ ξ, deriv γ (√q * z + √(1 - q) * ξ)
          ∂((gaussianReal 0 1).tilted fun ξ => γ (√q * z + √(1 - q) * ξ))) ^ 2
        ∂(gaussianReal 0 1) := by
  have hθ : Measurable fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2 := by fun_prop
  have hγm := measurable_of_tiltedFieldOperator_fixedPoint_pairPotential hu hθ hγfix
  have hγb : ∀ y, |γ y| ≤ |α| * D := fun y => by
    have h1 := abs_tiltedFieldOperator_le (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
      (θ := fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) (α := 1) zero_le_one hu.abs_le γ y
    rw [hγfix y]
    have h2 : tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y = α *
        tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
          (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) 1 u γ y := by
      simp [tiltedFieldOperator_def]
    rw [h2, abs_mul]
    exact mul_le_mul_of_nonneg_left (by simpa using h1) (abs_nonneg _)
  simp_rw [integral_const_mul]
  rw [integral_integral_pi_tilted_pi_two_cavity (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
    (θ := fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) hθ hγm hγb hu.measurable_partial
    hu.abs_partial_le hk₀ hk₁ hk₂ h01 h02 h12 hr, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [← mul_pow, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  dsimp only
  rw [(hasDerivAt_of_tiltedFieldOperator_fixedPoint_pairPotential (μ := gaussianReal 0 1)
    (ν := gaussianReal 0 1) (θ := fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) hu
    hθ hγfix _).deriv]

/-- **Gluing the removed block (fields off `J`).** Off `J` the field vector of the angle `π / 2`
on glued copies of `(z, ξ̂)` is the field vector at the background angle on the first copy. -/
theorem cavityFieldVecBg_glue_of_notMem {J : Finset (Fin M)} {k : Fin M} (hk : k ∉ J)
    (t q φ : ℝ) (ω : SmartPathDisorder N M) (z z'' : Fin M → ℝ) (a : SmartPathState N M)
    (ξ ξ'' : Fin M → ℝ) :
    cavityFieldVecBg J t q φ (Real.pi / 2) ω (fun i => if i ∈ J then z'' i else z i)
        (a, fun i => if i ∈ J then ξ'' i else ξ i) k =
      cavityFieldVecBg ∅ t q φ φ ω z (a, ξ) k := by
  simp [cavityFieldVecBg_def, hk]

/-- **Gluing the removed block (fields on `J`).** On `J` the field vector of the angle `π / 2` on
glued copies of `(z, ξ̂)` is the fresh field `θ_j = √q z''_j + √(1 - q) ξ̂''_j` of the second
copy. -/
theorem cavityFieldVecBg_glue_of_mem {J : Finset (Fin M)} {j : Fin M} (hj : j ∈ J)
    (t q φ : ℝ) (ω : SmartPathDisorder N M) (z z'' : Fin M → ℝ) (a : SmartPathState N M)
    (ξ ξ'' : Fin M → ℝ) :
    cavityFieldVecBg J t q φ (Real.pi / 2) ω (fun i => if i ∈ J then z'' i else z i)
        (a, fun i => if i ∈ J then ξ'' i else ξ i) j = √q * z'' j + √(1 - q) * ξ'' j := by
  simp [cavityFieldVecBg_def, hj]


/-- **At `ψ = π / 2` the interpolating cavity energy at `s = 0` splits along two glued copies of
`(z, ξ̂)`.** Take the removed constraints `J` and the background angle `φ`.  When the fields and
the auxiliary Gaussians are glued from two copies, `(z, ξ̂)` off `J` and `(z'', ξ̂'')` on `J`, the
energy `cavityFieldEnergyBg (interpFieldEnergy … 0) J t q φ (π/2)` is the energy of the deleted
system `VK[c, u, Jᶜ]` at the background angle `φ` plus the decoupled tilt `∑_{j ∈ J} γ(θ''_j)`.
This is the background-angle form of `cavityFieldEnergy_interpFieldEnergy_zero` (5.73). -/
theorem cavityFieldEnergyBg_interpFieldEnergy_zero_glue {c : ℝ} {u : ℝ → ℝ → ℝ} {γ : ℝ → ℝ}
    {J : Finset (Fin M)} (t q φ : ℝ) (ω : SmartPathDisorder N M) (z z'' : Fin M → ℝ)
    (a : SmartPathState N M) (ξ ξ'' : Fin M → ℝ) :
    cavityFieldEnergyBg (interpFieldEnergy c u γ J 0) J t q φ (Real.pi / 2) ω
        (fun i => if i ∈ J then z'' i else z i) (a, fun i => if i ∈ J then ξ'' i else ξ i) =
      cavityFieldEnergyBg (VK[c, u, Jᶜ]) ∅ t q φ φ ω z (a, ξ) +
        ∑ j ∈ J, γ (√q * z'' j + √(1 - q) * ξ'' j) := by
  have hK := fun k (hk : k ∈ Jᶜ) => cavityFieldVecBg_glue_of_notMem (Finset.mem_compl.1 hk)
    t q φ ω z z'' a ξ ξ''
  have hJ := fun j (hj : j ∈ J) => cavityFieldVecBg_glue_of_mem hj t q φ ω z z'' a ξ ξ''
  rw [cavityFieldEnergyBg_def, cavityFieldEnergyBg_def, interpFieldEnergy_zero, add_assoc]
  congr 2
  · exact congrArg (c / 2 * ·) (Finset.sum_congr rfl fun k₁ hk₁ => Finset.sum_congr rfl
      fun k₂ hk₂ => by rw [hK k₁ hk₁, hK k₂ (Finset.mem_of_mem_erase hk₂)])
  · exact Finset.sum_congr rfl fun j hj => by rw [hJ j hj]

/-- **The endpoint at `s = 0` factorizes, with background angle and spin law (5.73).** At `ψ = π/2`,
`s = 0`, the average of the product of an observable `f` of the spins and an observable `G(z, ξ̂)`
of the auxiliary Gaussians of the removed block `J` is the product of two averages: that of `f` over
the smart path of the effective energy `bgEff[M, VK, q, φ, z]` of the deleted system at the
background angle `φ`, and that of `G` over the tilt `∑_{j ∈ J} γ(θ_j)`,
`θ_j = √q z_j + √(1 - q) ξ̂_j`. The energy splits along two glued copies of `(z, ξ̂)`
(`cavityFieldEnergyBg_interpFieldEnergy_zero_glue`), and the `Jᶜ`-block is the marginalization
`integral_pi_tilted_cavityFieldEnergyBg_marginal`. -/
theorem integral_integral_pi_tilted_interp_zero_mulBg {R : Type*} [Fintype R] {u : ℝ → ℝ → ℝ}
    {c D : ℝ} (hum : Measurable (uncurry u)) (hub : ∀ x y, |u x y| ≤ D) {γ : ℝ → ℝ}
    (hγ : Measurable γ) {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] {J : Finset (Fin M)}
    (t q φ : ℝ) {P : Measure (SmartPathDisorder N M)} [SFinite P] (f : (R → PerceptronSpin N) → ℝ)
    {G : (Fin M → ℝ) → (R → Fin M → ℝ) → ℝ} (hG : Measurable (uncurry G))
    (hGJ : ∀ z z' b b', (∀ j ∈ J, z j = z' j) → (∀ r, ∀ j ∈ J, b r j = b' r j) →
      G z b = G z' b') :
    𝔼νBg⟨f (fun r => (σ r).1.1) * G p.2 (fun r => (σ r).2)⟩[p, σ; ρ, R,
        interpFieldEnergy c u γ J 0, J, t, q, φ, Real.pi / 2,
        P.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] =
      𝔼ρ⟨f (fun r => (σ r).1)⟩[p, σ; ρ, R, fun z => bgEff[M, VK[c, u, Jᶜ], q, φ, z], t,
        P.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] *
      ∫ z, ∫ b, G z b ∂(Measure.pi fun _ : R => (Measure.pi fun _ : Fin M =>
          gaussianReal 0 1).tilted fun b => ∑ j ∈ J, γ (√q * z j + √(1 - q) * b j))
        ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1) := by
  have hVm : Measurable (VK[c, u, Jᶜ] : (Fin M → ℝ) → ℝ) :=
    measurable_pairFieldSum hum c Jᶜ measurable_pi_apply
  have hVb : ∀ S : Fin M → ℝ, VK[c, u, Jᶜ] S ≤ |c| / 2 * (Jᶜ.card : ℝ) ^ 2 * D := fun S =>
    (le_abs_self _).trans (abs_pairFieldSum_le hub Jᶜ S)
  have hfm : Measurable fun r : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (R → SmartPathState N M × (Fin M → ℝ)) => f fun i => (r.2 i).1.1 :=
    (measurable_of_finite f).comp (by fun_prop)
  have hF := measurable_integral_pi_tilted (ι := R)
    (μ := (smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (E := fun p x => cavityFieldEnergyBg (VK[c, u, Jᶜ]) ∅ t q φ φ p.1 p.2 x)
    (measurable_cavityFieldEnergyBg (N := N) hVm ∅ t q φ φ) (G := fun _ σ => f fun r => (σ r).1.1)
    hfm
  have hGi := measurable_integral_pi_tilted (ι := R)
    (μ := Measure.pi fun _ : Fin M => gaussianReal 0 1)
    (E := fun z b => ∑ j ∈ J, γ (√q * z j + √(1 - q) * b j))
    (Finset.measurable_sum _ fun j _ => hγ.comp (by fun_prop)) (G := G) hG
  have hglue := integral_integral_pi_tilted_comp_glue (R := R) J (P₀ := P) (μα := smartBase[ρ, M])
    (ν := gaussianReal 0 1)
    (E := fun p x => cavityFieldEnergyBg (interpFieldEnergy c u γ J 0) J t q φ (Real.pi / 2)
      p.1 p.2 x)
    (E₁ := fun p x => cavityFieldEnergyBg (VK[c, u, Jᶜ]) ∅ t q φ φ p.1 p.2 x)
    (E₂ := fun z'' ξ'' => ∑ j ∈ J, γ (√q * z'' j + √(1 - q) * ξ'' j))
    (fun ω z z'' a ξ ξ'' => cavityFieldEnergyBg_interpFieldEnergy_zero_glue t q φ ω z z'' a ξ ξ'')
    (measurable_cavityFieldEnergyBg (measurable_interpFieldEnergy hum hγ 0) J t q φ (Real.pi / 2))
    (H := fun p σ => f (fun r => (σ r).1.1) * G p.2 fun r => (σ r).2)
    (hfm.mul (hG.comp (by fun_prop : Measurable fun r : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (R → SmartPathState N M × (Fin M → ℝ)) => (r.1.2, fun i => (r.2 i).2))))
  have hsplit := integral_integral_pi_tilted_prod_add_mul_comp_snd (Φ := id)
    (MeasurePreserving.id ((P.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1))) (I := R)
    (μ := (smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (ν := Measure.pi fun _ : Fin M => gaussianReal 0 1)
    (fun z a => cavityFieldEnergyBg (VK[c, u, Jᶜ]) ∅ t q φ φ z.1 z.2 a)
    (fun z b => ∑ j ∈ J, γ (√q * z j + √(1 - q) * b j))
    (fun a => f fun r => (a r).1.1) G hF.stronglyMeasurable.aestronglyMeasurable
    hGi.stronglyMeasurable.aestronglyMeasurable
  rw [← integral_integral_pi_tilted_cavityFieldEnergyBg_self_marginal_spin hVm hVb ∅ t q φ _ f,
    ← hsplit]
  refine hglue.trans (integral_congr_ae (ae_of_all _ fun p => integral_congr_ae (ae_of_all _
    fun σ => congrArg (f (fun r => (σ r).1.1.1) * ·) (hGJ _ _ _ _ (fun j hj => ite_eq_left hj)
      fun r j hj => ite_eq_left hj))))

/-- **`ψ(0)` for an observable of the spins only, with background angle and spin law (5.73).** The
`ν_{t,0}`-average at `ψ = π/2`, `s = 0` of an observable of the spins equals the quenched
smart-path average, with the spin law `ρ`, of the effective energy `bgEff[M, VK, q, φ, z]` of the
deleted system at the background angle `φ`.  This is
`integral_integral_pi_tilted_interp_zero_mulBg` with `G = 1`: the tilt of the removed block is a
probability measure. -/
theorem integral_integral_pi_tilted_interp_zero_spinBg {R : Type*} [Fintype R] {u : ℝ → ℝ → ℝ}
    {c D : ℝ} (hum : Measurable (uncurry u)) (hub : ∀ x y, |u x y| ≤ D) {γ : ℝ → ℝ}
    (hγ : Measurable γ) {B : ℝ} (hγb : ∀ y, |γ y| ≤ B) {ρ : Measure (PerceptronSpin N)}
    [IsFiniteMeasure ρ] (J : Finset (Fin M)) (t q φ : ℝ)
    {P : Measure (SmartPathDisorder N M)} [SFinite P] (f : (R → PerceptronSpin N) → ℝ) :
    𝔼νBg⟨f (fun r => (σ r).1.1)⟩[p, σ; ρ, R, interpFieldEnergy c u γ J 0, J, t, q, φ,
        Real.pi / 2, P.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] =
      𝔼ρ⟨f (fun r => (σ r).1)⟩[p, σ; ρ, R, fun z => bgEff[M, VK[c, u, Jᶜ], q, φ, z], t,
        P.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] := by
  have hprob (z : Fin M → ℝ) : IsProbabilityMeasure ((Measure.pi fun _ : Fin M =>
      gaussianReal 0 1).tilted fun b : Fin M → ℝ => ∑ j ∈ J, γ (√q * z j + √(1 - q) * b j)) :=
    isProbabilityMeasure_tilted_of_ae_le (C := J.card * B)
      (Finset.measurable_sum _ fun j _ => hγ.comp (by fun_prop)).aemeasurable
      (ae_of_all _ fun b => (Finset.sum_le_card_nsmul _ _ B fun j _ =>
        (le_abs_self _).trans (hγb _)).trans (by simp))
  simpa only [mul_one, integral_const, probReal_univ, one_smul] using
    integral_integral_pi_tilted_interp_zero_mulBg (c := c) (ρ := ρ) hum hub hγ (J := J) t q φ
      (P := P) f (G := fun _ _ => 1) measurable_const fun _ _ _ _ _ _ => rfl

/-- **`ψ(0) = r* · 𝔼ρ⟨f⟩`, (5.73)--(5.74), with background angle and spin law.** For a fixed point
`γ` of Lemma 5.4.2 at density `α` and `r* = E (E_ξ γ'(θ) e^{γ(θ)} / E_ξ e^{γ(θ)})²` of (5.67), the
`ν_{t,0}`-average at `ψ = π/2`, `s = 0` of `α² B₀ f` (with `B₀ = w(θ^{r₁}_{k₀}, θ^{r₁}_{k₁})
w(θ^{r₂}_{k₀}, θ^{r₂}_{k₂})` of (5.36), here `θ = cavityFieldVecBg J t q φ (π/2)` on `J`) is `r*`
times the smart-path average of `f` for the effective energy of the deleted system at the
background angle `φ`.  It is
`integral_integral_pi_tilted_interp_zero_mulBg` with `G = α² B₀`; the average of `G` is the
two-cavity computation `integral_integral_pi_tilted_pairTriple_eq`, with `α g = γ'` from (5.68). -/
theorem integral_integral_pi_tilted_interp_zero_pairTripleBg {R : Type*} [Fintype R]
    {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ} (hu : PairPotential u w w₁ D) {c α : ℝ} {γ : ℝ → ℝ}
    {q : ℝ}
    (hγfix : ∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
      (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y)
    {J : Finset (Fin M)} {k₀ k₁ k₂ : Fin M} (hk₀ : k₀ ∈ J) (hk₁ : k₁ ∈ J)
    (hk₂ : k₂ ∈ J) (h01 : k₀ ≠ k₁) (h02 : k₀ ≠ k₂) (h12 : k₁ ≠ k₂) {r₁ r₂ : R} (hr : r₁ ≠ r₂)
    (t φ : ℝ) {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ]
    {P : Measure (SmartPathDisorder N M)} [SFinite P] (f : (R → PerceptronSpin N) → ℝ) :
    𝔼νBg⟨α ^ 2 * (w (cavityFieldVecBg J t q φ (Real.pi / 2) p.1 p.2 (σ r₁) k₀)
              (cavityFieldVecBg J t q φ (Real.pi / 2) p.1 p.2 (σ r₁) k₁) *
            w (cavityFieldVecBg J t q φ (Real.pi / 2) p.1 p.2 (σ r₂) k₀)
              (cavityFieldVecBg J t q φ (Real.pi / 2) p.1 p.2 (σ r₂) k₂)) *
          f (fun r => (σ r).1.1)⟩[p, σ; ρ, R, interpFieldEnergy c u γ J 0, J, t, q, φ,
        Real.pi / 2, P.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] =
      (∫ z, (∫ ξ, deriv γ (√q * z + √(1 - q) * ξ)
          ∂((gaussianReal 0 1).tilted fun ξ => γ (√q * z + √(1 - q) * ξ))) ^ 2
        ∂(gaussianReal 0 1)) *
      𝔼ρ⟨f (fun r => (σ r).1)⟩[p, σ; ρ, R, fun z => bgEff[M, VK[c, u, Jᶜ], q, φ, z], t,
        P.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] := by
  have hw {a b : R × Fin M} : Measurable fun p : (Fin M → ℝ) × (R → Fin M → ℝ) =>
      w (√q * p.1 a.2 + √(1 - q) * p.2 a.1 a.2) (√q * p.1 b.2 + √(1 - q) * p.2 b.1 b.2) :=
    hu.measurable_partial.comp (by fun_prop : Measurable fun p : (Fin M → ℝ) × (R → Fin M → ℝ) =>
      (√q * p.1 a.2 + √(1 - q) * p.2 a.1 a.2, √q * p.1 b.2 + √(1 - q) * p.2 b.1 b.2))
  have h := integral_integral_pi_tilted_interp_zero_mulBg (c := c) (ρ := ρ) hu.measurable_uncurry
    hu.abs_le (measurable_of_tiltedFieldOperator_fixedPoint_pairPotential hu (by fun_prop) hγfix)
    (J := J) t q φ (P := P) f (G := fun z b =>
      α ^ 2 * (w (√q * z k₀ + √(1 - q) * b r₁ k₀) (√q * z k₁ + √(1 - q) * b r₁ k₁) *
        w (√q * z k₀ + √(1 - q) * b r₂ k₀) (√q * z k₂ + √(1 - q) * b r₂ k₂)))
    (((hw (a := (r₁, k₀)) (b := (r₁, k₁))).mul (hw (a := (r₂, k₀)) (b := (r₂, k₂)))).const_mul _)
    fun z z' b b' hz hb => by
      simp only [hz k₀ hk₀, hz k₁ hk₁, hz k₂ hk₂, hb _ k₀ hk₀, hb _ k₁ hk₁, hb _ k₂ hk₂]
  rw [integral_integral_pi_tilted_pairTriple_eq hu hγfix hk₀ hk₁ hk₂ h01 h02 h12 hr] at h
  rw [mul_comm, ← h]
  simp only [cavityFieldVecBg_pi_div_two hk₀, cavityFieldVecBg_pi_div_two hk₁,
    cavityFieldVecBg_pi_div_two hk₂, mul_comm (f _)]

/-- **`ψ(0) = r* E⟨f⟩_{t,~}`, (5.73)--(5.74).** For a fixed point `γ` of Lemma 5.4.2 at density `α`
and `r* = E (E_ξ γ'(θ) e^{γ(θ)} / E_ξ e^{γ(θ)})²` of (5.67), the `ν_{t,0}`-average at `s = 0` of
`α² B₀ f` is `r* E⟨f⟩_{t,~}`, for any finite family `R` of replicas with `r₁ ≠ r₂`.
This is the case `φ = 0`, `ρ = count` of
`integral_integral_pi_tilted_interp_zero_pairTripleBg`. -/
theorem integral_integral_pi_tilted_interp_zero_pairTriple {R : Type*} [Fintype R]
    {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotential u w w₁ D) {c α : ℝ} {γ : ℝ → ℝ} {q : ℝ}
    (hγfix : ∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
      (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y)
    {J : Finset (Fin M)} {k₀ k₁ k₂ : Fin M} (hk₀ : k₀ ∈ J) (hk₁ : k₁ ∈ J)
    (hk₂ : k₂ ∈ J) (h01 : k₀ ≠ k₁) (h02 : k₀ ≠ k₂) (h12 : k₁ ≠ k₂) {r₁ r₂ : R} (hr : r₁ ≠ r₂)
    (t : ℝ) (v : ℝ≥0) {Pold : Measure (Fin M → Fin N → ℝ)} [SFinite Pold]
    (f : (R → PerceptronSpin N) → ℝ) :
    𝔼ν⟨α ^ 2 * pairTripleWeight w J t q (Real.pi / 2) k₀ k₁ k₂ r₁ r₂ p σ *
          f (fun r => (σ r).1.1)⟩[p, σ; R, interpFieldEnergy c u γ J 0, J, t, q, Real.pi / 2,
        (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] =
      (∫ z, (∫ ξ, deriv γ (√q * z + √(1 - q) * ξ)
          ∂((gaussianReal 0 1).tilted fun ξ => γ (√q * z + √(1 - q) * ξ))) ^ 2
        ∂(gaussianReal 0 1)) *
      𝔼ᴿ⟨f (fun r => (σ r).1)⟩[ω, σ; R, VK[c, u, Jᶜ], t, smartPathDisorder Pold v] := by
  have : SFinite (smartPathDisorder Pold v) := by
    rw [smartPathDisorder_eq]; infer_instance
  have h := integral_integral_pi_tilted_interp_zero_pairTripleBg (c := c) (ρ := Measure.count) hu
    hγfix hk₀ hk₁ hk₂ h01 h02 h12 hr t 0 (P := smartPathDisorder Pold v) f
  have hE (p : SmartPathDisorder N M × (Fin M → ℝ)) :
      cavityFieldEnergy (interpFieldEnergy c u γ J 0) J t q (Real.pi / 2) p.1 p.2 =
        cavityFieldEnergyBg (interpFieldEnergy c u γ J 0) J t q 0 (Real.pi / 2) p.1 p.2 :=
    funext (cavityFieldEnergy_eq_bg _ J t q _ p.1 p.2)
  rw [integral_integral_pi_tilted_smartPathFieldEnergy_zero_angle (VK[c, u, Jᶜ]) q t
    (fun _ σ => f fun r => (σ r).1)] at h
  simp only [pairTripleWeight, cavityFieldVec_eq_bg, hE]
  exact h

end Endpoint

end SpinGlasses
