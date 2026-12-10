/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BoundedTilted
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaTwoCavity
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityInterpolationBasic
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointDerivative
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointSymmetry

/-!
# The endpoint `s = 0` of the interpolation of Proposition 5.5.1

Talagrand, *Spin Glasses* Vol. I, Section 5.5, proof of Proposition 5.5.1, (5.73)--(5.74).
At `s = 0` the interpolating energy `interpFieldEnergy … 0` is the smart-path energy of the deleted
system plus the decoupled tilt `∑_{j ∈ J} γ(θ_j)`, `θ_j = √q z_j + √(1 - q) ξ̂_j`, so the average
`ν_{t,0}` factors into the deleted Gibbs average and an average in `(z, ξ̂)`.

* `SpinGlasses.integral_integral_pi_tilted_interp_zero_spin`: for an observable of the spins only,
  `ψ(0) = E⟨f⟩_{t,~}`, the easy half of (5.73);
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

/-- **`ψ(0) = r* E⟨f⟩_{t,~}`, (5.73)--(5.74).** For a fixed point `γ` of Lemma 5.4.2 at density `α`
and `r* = E (E_ξ γ'(θ) e^{γ(θ)} / E_ξ e^{γ(θ)})²` of (5.67), the `ν_{t,0}`-average at `s = 0` of
`α² B₀ f` is `r* E⟨f⟩_{t,~}`, for any finite family `R` of replicas with `r₁ ≠ r₂`.
Proof: the energy splits into a spin part and a `(z, ξ̂)` part
(`integral_integral_pi_tilted_prod_add_mul_comp_snd`); the `(z, ξ̂)` factor is the two-cavity
computation `integral_integral_pi_tilted_pi_two_cavity` and `α g = γ'` is (5.68). -/
theorem integral_integral_pi_tilted_interp_zero_pairTriple {R : Type*} [Fintype R]
    {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotential u w w₁ D) {c α : ℝ} {γ : ℝ → ℝ} (hγm : Measurable γ) {q : ℝ}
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
  have hum : Measurable (uncurry u) := hu.measurable_uncurry
  have hwm : Measurable (uncurry w) := hu.measurable_partial
  have hθ : Measurable fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2 := by fun_prop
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
  -- the weight in terms of the removed fields
  have hθk : ∀ k ∈ J, ∀ (p : SmartPathDisorder N M × (Fin M → ℝ))
      (x : SmartPathState N M × (Fin M → ℝ)),
      cavityFieldVec J t q (Real.pi / 2) p.1 p.2 x k = √q * p.2 k + √(1 - q) * x.2 k :=
    fun k hk p x => by simp [cavityFieldVec_def, hk]
  obtain ⟨G, hG⟩ : ∃ G : (Fin M → ℝ) → (R → Fin M → ℝ) → ℝ, ∀ z b, G z b =
      α ^ 2 * (w (√q * z k₀ + √(1 - q) * b r₁ k₀) (√q * z k₁ + √(1 - q) * b r₁ k₁) *
        w (√q * z k₀ + √(1 - q) * b r₂ k₀) (√q * z k₂ + √(1 - q) * b r₂ k₂)) :=
    ⟨_, fun _ _ => rfl⟩
  have hB : ∀ (p : SmartPathDisorder N M × (Fin M → ℝ))
      (σ : R → SmartPathState N M × (Fin M → ℝ)),
      α ^ 2 * pairTripleWeight w J t q (Real.pi / 2) k₀ k₁ k₂ r₁ r₂ p σ *
        f (fun r => (σ r).1.1) =
      f (fun r => (σ r).1.1) * G p.2 (fun r => (σ r).2) := fun p σ => by
    rw [hG, pairTripleWeight, hθk k₀ hk₀, hθk k₁ hk₁, hθk k₀ hk₀, hθk k₂ hk₂]
    ring
  have hE : ∀ p : SmartPathDisorder N M × (Fin M → ℝ),
      cavityFieldEnergy (interpFieldEnergy c u γ J 0) J t q (Real.pi / 2) p.1 p.2 =
        fun x => smartPathFieldEnergy (VK[c, u, Jᶜ]) t p.1 x.1 +
          ∑ j ∈ J, γ (√q * p.2 j + √(1 - q) * x.2 j) := fun p =>
    funext fun x => cavityFieldEnergy_interpFieldEnergy_zero t q p.1 p.2 x
  -- measurability of the two averages
  have hVm : Measurable (VK[c, u, Jᶜ] : (Fin M → ℝ) → ℝ) :=
    (Finset.measurable_sum _ fun k₁ _ => Finset.measurable_sum _ fun k₂ _ =>
      hum.comp ((measurable_pi_apply k₁).prodMk (measurable_pi_apply k₂))).const_mul _
  have hEm := measurable_smartPathFieldEnergy (N := N) hVm t
  have hF : AEStronglyMeasurable (fun ω => ∫ a : R → SmartPathState N M,
      f (fun r => (a r).1) ∂(Measure.pi fun _ : R => (smartPathBase N M).tilted
        (smartPathFieldEnergy (VK[c, u, Jᶜ]) t ω))) (smartPathDisorder Pold v) :=
    (measurable_integral_pi_tilted (μ := smartPathBase N M)
      (E := fun ω a => smartPathFieldEnergy (VK[c, u, Jᶜ]) t ω a) hEm
      (G := fun ω σ => f (fun r => (σ r).1))
      ((measurable_of_finite f).comp (by fun_prop))).stronglyMeasurable.aestronglyMeasurable
  have hE₂m : Measurable fun p : (Fin M → ℝ) × (Fin M → ℝ) =>
      ∑ j ∈ J, γ (√q * p.1 j + √(1 - q) * p.2 j) :=
    Finset.measurable_sum _ fun j _ => hγm.comp (by fun_prop)
  have hGm : Measurable fun p : (Fin M → ℝ) × (R → Fin M → ℝ) => G p.1 p.2 := by
    simp only [hG]
    refine Measurable.const_mul (Measurable.mul ?_ ?_) _
    · exact hwm.comp ((by fun_prop : Measurable fun p : (Fin M → ℝ) × (R → Fin M → ℝ) =>
        √q * p.1 k₀ + √(1 - q) * p.2 r₁ k₀).prodMk
          (by fun_prop : Measurable fun p : (Fin M → ℝ) × (R → Fin M → ℝ) =>
        √q * p.1 k₁ + √(1 - q) * p.2 r₁ k₁))
    · exact hwm.comp ((by fun_prop : Measurable fun p : (Fin M → ℝ) × (R → Fin M → ℝ) =>
        √q * p.1 k₀ + √(1 - q) * p.2 r₂ k₀).prodMk
          (by fun_prop : Measurable fun p : (Fin M → ℝ) × (R → Fin M → ℝ) =>
        √q * p.1 k₂ + √(1 - q) * p.2 r₂ k₂))
  have hGint : AEStronglyMeasurable (fun z => ∫ b, G z b ∂(Measure.pi fun _ : R =>
      (Measure.pi fun _ : Fin M => gaussianReal 0 1).tilted fun b : Fin M → ℝ =>
        ∑ j ∈ J, γ (√q * z j + √(1 - q) * b j)))
      (Measure.pi fun _ : Fin M => gaussianReal 0 1) := by
    have h := measurable_integral_pi_tilted (μ := Measure.pi fun _ : Fin M => gaussianReal 0 1)
      (ι := R) (E := fun z b => ∑ j ∈ J, γ (√q * z j + √(1 - q) * b j)) hE₂m (G := G) hGm
    exact h.stronglyMeasurable.aestronglyMeasurable
  have hLHS : ∀ p : SmartPathDisorder N M × (Fin M → ℝ),
      (∫ σ : R → SmartPathState N M × (Fin M → ℝ),
        α ^ 2 * pairTripleWeight w J t q (Real.pi / 2) k₀ k₁ k₂ r₁ r₂ p σ *
          f (fun r => (σ r).1.1) ∂(Measure.pi fun _ : R => ((smartPathBase N M).prod
            (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
              (cavityFieldEnergy (interpFieldEnergy c u γ J 0) J t q (Real.pi / 2) p.1 p.2))) =
      ∫ σ : R → SmartPathState N M × (Fin M → ℝ),
        f (fun r => (σ r).1.1) * G p.2 (fun r => (σ r).2)
          ∂(Measure.pi fun _ : R => ((smartPathBase N M).prod
            (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
              fun x => smartPathFieldEnergy (VK[c, u, Jᶜ]) t p.1 x.1 +
                ∑ j ∈ J, γ (√q * p.2 j + √(1 - q) * x.2 j)) := fun p => by
    rw [hE p]
    exact integral_congr_ae (ae_of_all _ fun σ => hB p σ)
  have hmain := integral_integral_pi_tilted_prod_add_mul_comp_snd (Φ := id)
    (P := (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (η₁ := smartPathDisorder Pold v) (η₂ := Measure.pi fun _ : Fin M => gaussianReal 0 1)
    (MeasurePreserving.id _) (μ := smartPathBase N M)
    (ν := Measure.pi fun _ : Fin M => gaussianReal 0 1) (I := R)
    (fun z a => smartPathFieldEnergy (VK[c, u, Jᶜ]) t z a)
    (fun z b => ∑ j ∈ J, γ (√q * z j + √(1 - q) * b j))
    (fun a => f (fun r => (a r).1)) G hF hGint
  have hsecond : (∫ z, ∫ b, G z b ∂(Measure.pi fun _ : R =>
      (Measure.pi fun _ : Fin M => gaussianReal 0 1).tilted fun b : Fin M → ℝ =>
        ∑ j ∈ J, γ (√q * z j + √(1 - q) * b j)) ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1)) =
      ∫ z, (∫ ξ, deriv γ (√q * z + √(1 - q) * ξ)
          ∂((gaussianReal 0 1).tilted fun ξ => γ (√q * z + √(1 - q) * ξ))) ^ 2
        ∂(gaussianReal 0 1) := by
    simp_rw [hG, integral_const_mul]
    have h8 : (∫ z : Fin M → ℝ, ∫ b : R → Fin M → ℝ,
        w (√q * z k₀ + √(1 - q) * b r₁ k₀) (√q * z k₁ + √(1 - q) * b r₁ k₁) *
          w (√q * z k₀ + √(1 - q) * b r₂ k₀) (√q * z k₂ + √(1 - q) * b r₂ k₂)
        ∂(Measure.pi fun _ : R => (Measure.pi fun _ : Fin M => gaussianReal 0 1).tilted
            fun b : Fin M → ℝ => ∑ j ∈ J, γ (√q * z j + √(1 - q) * b j))
        ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1)) =
        ∫ z : ℝ, (∫ ξ : ℝ, (∫ z' : ℝ, ∫ ξ' : ℝ, w (√q * z + √(1 - q) * ξ) (√q * z' + √(1 - q) * ξ')
          ∂((gaussianReal 0 1).tilted fun ξ' => γ (√q * z' + √(1 - q) * ξ')) ∂(gaussianReal 0 1))
          ∂((gaussianReal 0 1).tilted fun ξ => γ (√q * z + √(1 - q) * ξ))) ^ 2
          ∂(gaussianReal 0 1) :=
      integral_integral_pi_tilted_pi_two_cavity (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
        (θ := fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) hθ hγm hγb hwm hu.abs_partial_le hk₀
        hk₁ hk₂ h01 h02 h12 hr
    rw [h8, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [← mul_pow, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    dsimp only
    rw [(hasDerivAt_of_tiltedFieldOperator_fixedPoint_pairPotential (μ := gaussianReal 0 1)
      (ν := gaussianReal 0 1) (θ := fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) hu
      (fun x => hum.comp (measurable_id.prodMk measurable_const)) hθ hγm hγfix _).deriv]
  refine (integral_congr_ae (ae_of_all _ hLHS)).trans (hmain.trans ?_)
  rw [hsecond, mul_comm]

end Endpoint

end SpinGlasses
