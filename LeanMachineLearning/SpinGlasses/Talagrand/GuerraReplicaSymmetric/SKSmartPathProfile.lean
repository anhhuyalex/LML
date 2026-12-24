/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp
public import LeanMachineLearning.SpinGlasses.Talagrand.GuerraReplicaSymmetric.SKSmartPath
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.InterpolationReplica
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.SpinGlasses.Talagrand.GuerraReplicaSymmetric.SKRandomField

/-!
# The free energy along the SK smart path

Along the trigonometric smart path `s ↦ cos s · X + sin s · Y + h` between the SK pair field `X`
and Guerra's cavity field `Y`, the normalized free energy `φ(s) = N⁻¹ 𝔼 log Z_s` is differentiable
with derivative `(β² / 2) sin s cos s (A(s) - (1 - q)²)`, where
`A(s) = 𝔼⟨(R₁,₂ - q)²⟩_s ≥ 0` is the expected squared overlap of two replicas.  The endpoints are
the SK free energy (`s = 0`) and the decoupled free energy `log 2 + 𝔼 log cosh (β √q z + h)`
(`s = π / 2`).  This profile is shared by Guerra's bound (Theorem 1.3.7) and the
Aizenman–Lebowitz–Ruelle formula (Theorem 1.4.10).

## Main declarations

* `ProbabilityTheory.integrable_log_cosh_affine_gaussianReal`.
* `SpinGlasses.exists_sk_smart_path_profile_site_field`: the profile for a deterministic field
  `hᵢ` that may depend on the site; `SpinGlasses.exists_sk_smart_path_profile` is the constant
  field.
* `SpinGlasses.exists_sk_smart_path_profile_random_field`: i.i.d. random fields of a law `μ` with a
  finite first moment, by averaging the site-field profile over the fields.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Sections 1.3-1.4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **The SK smart-path profile for a field depending on the site.**  For `N > 0`, `q ≥ 0` and
external fields `ηᵢ` there are functions `φ` (the normalized free energy along the smart path)
and `A` (the expected squared overlap along the smart path) with `φ 0` the SK free energy,
`φ (π/2) = N⁻¹ ∑ᵢ (log 2 + 𝔼 log cosh (β √q z + ηᵢ))` the decoupled free energy,
`φ' = (β²/2) sin cos (A - (1-q)²)` and `A ≥ 0`, where `A t` is the expectation over the two
disorders of the Gibbs average of `(R₁,₂ - q)²` for the smart-path energy at time `t`. -/
theorem exists_sk_smart_path_profile_site_field {N : ℕ} (hN : 0 < N) (β q : ℝ) (hq : 0 ≤ q)
    (η : Fin N → ℝ) :
    ∃ φ A : ℝ → ℝ,
      φ 0 = (N : ℝ)⁻¹ * ∫ g : FinPairs N → ℝ, Real.log (∑ σ : Fin N → ℤˣ,
        Real.exp ((Real.sqrt N)⁻¹ * β *
          (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
          ∑ i, η i * ((σ i : ℤ) : ℝ)))
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ∧
      φ (Real.pi / 2) = (N : ℝ)⁻¹ * ∑ i, (Real.log 2 +
        ∫ x : ℝ, Real.log (Real.cosh (β * Real.sqrt q * x + η i)) ∂(gaussianReal 0 1)) ∧
      (∀ t, HasDerivAt φ (β ^ 2 / 2 * Real.sin t * Real.cos t * (A t - (1 - q) ^ 2)) t) ∧
      (∀ t, 0 ≤ A t) ∧
      (∀ t, A t = ∫ ω : (FinPairs N → ℝ) × (Fin N → ℝ), ∫ σ : Fin 2 → (Fin N → ℤˣ),
          (((N : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))) - q) ^ 2
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a =>
            Real.cos t * ((Real.sqrt N)⁻¹ * β *
              ∑ p : FinPairs N, ω.1 p * ((a p.val.1 : ℤ) : ℝ) * ((a p.val.2 : ℤ) : ℝ)) +
            Real.sin t * (β * Real.sqrt q * ∑ i, ω.2 i * ((a i : ℤ) : ℝ)) +
            ∑ i, η i * ((a i : ℤ) : ℝ))
          ∂((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
            (Measure.pi fun _ : Fin N => gaussianReal 0 1))) ∧
      ∀ s, φ s = (N : ℝ)⁻¹ * ∫ ω : (FinPairs N → ℝ) × (Fin N → ℝ),
        Real.log (∑ σ : Fin N → ℤˣ,
          Real.exp (Real.cos s * ((Real.sqrt N)⁻¹ * β *
            ∑ p : FinPairs N, ω.1 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
            Real.sin s * (β * Real.sqrt q * ∑ i, ω.2 i * ((σ i : ℤ) : ℝ)) +
            ∑ i, η i * ((σ i : ℤ) : ℝ)))
        ∂((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin N => gaussianReal 0 1)) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨Pg, hPg⟩ : ∃ Pg : Measure (FinPairs N → ℝ),
      Pg = Measure.pi fun _ : FinPairs N => gaussianReal 0 1 := ⟨_, rfl⟩
  obtain ⟨Pz, hPz⟩ : ∃ Pz : Measure (Fin N → ℝ),
      Pz = Measure.pi fun _ : Fin N => gaussianReal 0 1 := ⟨_, rfl⟩
  have : IsProbabilityMeasure Pg := by rw [hPg]; infer_instance
  have : IsProbabilityMeasure Pz := by rw [hPz]; infer_instance
  -- the SK pair field and the cavity field on the product of the two disorders
  obtain ⟨F, G, hF, hG, hFm, hGm, hXG', hX0, hY0, h0, hCov'⟩ :=
    exists_sk_smart_path_fields hN β q hq (P := Pg.prod Pz) (by rw [hPg, hPz])
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hCov : ∀ σ τ, (N : ℝ)⁻¹ * ((∫ ω, F ω.1 σ * F ω.1 τ ∂(Pg.prod Pz) -
      ∫ ω, G ω.2 σ * G ω.2 τ ∂(Pg.prod Pz)) / 2) = β ^ 2 / 4 * ((((N : ℝ)⁻¹ *
        ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ))) - q) ^ 2 - q ^ 2 -
          (N : ℝ)⁻¹) := fun σ τ => by
    have := hCov' σ τ
    field_simp at this ⊢
    linarith
  -- the interpolation
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, ∀ s, φ s = (N : ℝ)⁻¹ * ∫ ω, Real.log (∑ σ : Fin N → ℤˣ,
      Real.exp (Real.cos s * F ω.1 σ + Real.sin s * G ω.2 σ + ∑ i, η i * ((σ i : ℤ) : ℝ)))
        ∂(Pg.prod Pz) := ⟨_, fun _ => rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : (Fin N → ℤˣ) → (Fin N → ℤˣ) → ℝ, ∀ σ τ,
      r σ τ = (N : ℝ)⁻¹ * ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ)) :=
    ⟨_, fun _ _ => rfl⟩
  have hdiag : ∀ σ, r σ σ = 1 := fun σ => by
    rw [hr]
    exact inv_mul_units_dotProduct_self (by simp) (by positivity) σ
  have hderiv : ∀ t, HasDerivAt φ (β ^ 2 / 2 * Real.sin t * Real.cos t *
      ∫ ω, ∫ p : (Fin N → ℤˣ) × (Fin N → ℤˣ), ((r p.1 p.2 - q) ^ 2 - (1 - q) ^ 2)
        ∂((Measure.count.tilted fun a => Real.cos t * F ω.1 a + Real.sin t * G ω.2 a +
          ∑ i, η i * ((a i : ℤ) : ℝ)).prod
          (Measure.count.tilted fun a => Real.cos t * F ω.1 a + Real.sin t * G ω.2 a +
            ∑ i, η i * ((a i : ℤ) : ℝ))) ∂(Pg.prod Pz)) t := fun t => by
    have := hasDerivAt_normalized_log_sum_exp_trig_of_covariance_difference
      (X := fun σ ω => F ω.1 σ) (Y := fun σ ω => G ω.2 σ) (P := Pg.prod Pz) (N := N) β q t r
      hXG' hX0 hY0 h0
      (by simpa only [hr] using hCov) hdiag (fun a => ∑ i, η i * ((a i : ℤ) : ℝ))
    rw [show φ = _ from funext hφ]
    exact this
  -- the remainder is the expected squared overlap
  obtain ⟨A, hA⟩ : ∃ A : ℝ → ℝ, ∀ t, A t = ∫ ω, ∫ σ : Fin 2 → (Fin N → ℤˣ),
      (r (σ 0) (σ 1) - q) ^ 2 ∂(Measure.pi fun _ : Fin 2 =>
        Measure.count.tilted fun a => Real.cos t * F ω.1 a + Real.sin t * G ω.2 a +
          ∑ i, η i * ((a i : ℤ) : ℝ)) ∂(Pg.prod Pz) := ⟨_, fun _ => rfl⟩
  have hAnn : ∀ t, 0 ≤ A t := fun t => by
    rw [hA]
    exact integral_nonneg fun ω => integral_nonneg fun σ => sq_nonneg _
  have hderiv' : ∀ t, HasDerivAt φ (β ^ 2 / 2 * Real.sin t * Real.cos t * (A t - (1 - q) ^ 2)) t :=
    fun t => by
      have hg : ∀ a, AEMeasurable (fun ω : (FinPairs N → ℝ) × (Fin N → ℝ) =>
          Real.cos t * F ω.1 a + Real.sin t * G ω.2 a + ∑ i, η i * ((a i : ℤ) : ℝ)) (Pg.prod Pz) :=
        fun a => ((((measurable_pi_apply a).comp hFm).comp measurable_fst).const_mul _ |>.add
          (((measurable_pi_apply a).comp hGm).comp measurable_snd |>.const_mul _)).add_const _
          |>.aemeasurable
      have hJint := integrable_integral_pi_count_tilted_det (R := Fin 2) (P := Pg.prod Pz)
        (g := fun a ω => Real.cos t * F ω.1 a + Real.sin t * G ω.2 a +
          ∑ i, η i * ((a i : ℤ) : ℝ)) hg (fun σ : Fin 2 → (Fin N → ℤˣ) => (r (σ 0) (σ 1) - q) ^ 2)
      have hin : ∀ ω : (FinPairs N → ℝ) × (Fin N → ℝ),
          ∫ p : (Fin N → ℤˣ) × (Fin N → ℤˣ), ((r p.1 p.2 - q) ^ 2 - (1 - q) ^ 2)
            ∂((Measure.count.tilted fun a => Real.cos t * F ω.1 a + Real.sin t * G ω.2 a +
              ∑ i, η i * ((a i : ℤ) : ℝ)).prod
              (Measure.count.tilted fun a => Real.cos t * F ω.1 a + Real.sin t * G ω.2 a +
                ∑ i, η i * ((a i : ℤ) : ℝ))) =
          (∫ σ : Fin 2 → (Fin N → ℤˣ), (r (σ 0) (σ 1) - q) ^ 2
            ∂(Measure.pi fun _ : Fin 2 =>
              Measure.count.tilted fun a => Real.cos t * F ω.1 a + Real.sin t * G ω.2 a +
                ∑ i, η i * ((a i : ℤ) : ℝ))) - (1 - q) ^ 2 := fun ω => by
        rw [integral_sub_const_of_isProbabilityMeasure _ _ _ Integrable.of_finite,
          integral_pi_fin_two _ (fun x y => (r x y - q) ^ 2),
          integral_prod _ Integrable.of_finite]
      have hA' : A t - (1 - q) ^ 2 = ∫ ω, ∫ p : (Fin N → ℤˣ) × (Fin N → ℤˣ),
          ((r p.1 p.2 - q) ^ 2 - (1 - q) ^ 2)
          ∂((Measure.count.tilted fun a => Real.cos t * F ω.1 a + Real.sin t * G ω.2 a +
            ∑ i, η i * ((a i : ℤ) : ℝ)).prod
            (Measure.count.tilted fun a => Real.cos t * F ω.1 a + Real.sin t * G ω.2 a +
              ∑ i, η i * ((a i : ℤ) : ℝ))) ∂(Pg.prod Pz) := by
        simp_rw [hin]
        rw [integral_sub_const_of_isProbabilityMeasure _ _ _ hJint, hA]
      rw [hA']
      exact hderiv t
  -- the endpoint `s = 0`
  have h0e : φ 0 = (N : ℝ)⁻¹ * ∫ g : FinPairs N → ℝ, Real.log (∑ σ : Fin N → ℤˣ,
      Real.exp ((Real.sqrt N)⁻¹ * β *
        (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
        ∑ i, η i * ((σ i : ℤ) : ℝ))) ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) := by
    rw [hφ]
    simp only [Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero]
    rw [integral_fun_fst (fun g : FinPairs N → ℝ => Real.log (∑ σ : Fin N → ℤˣ,
      Real.exp (F g σ + ∑ i, η i * ((σ i : ℤ) : ℝ)))), probReal_univ, one_smul, hPg]
    simp only [hF]
  -- the endpoint `s = π / 2`
  have hpi : φ (Real.pi / 2) = (N : ℝ)⁻¹ * ∑ i, (Real.log 2 +
      ∫ x : ℝ, Real.log (Real.cosh (β * Real.sqrt q * x + η i)) ∂(gaussianReal 0 1)) := by
    rw [hφ]
    simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_add]
    rw [integral_fun_snd (fun z : Fin N → ℝ => Real.log (∑ σ : Fin N → ℤˣ,
      Real.exp (G z σ + ∑ i, η i * ((σ i : ℤ) : ℝ)))), probReal_univ, one_smul, hPz]
    simp only [hG]
    rw [integral_log_sum_exp_site_field]
  refine ⟨φ, A, ?_, hpi, hderiv', hAnn, (fun t => ?_), fun s => ?_⟩
  · rw [← h0e]
  · rw [hA t]
    subst hPg hPz
    simp only [hF, hG, hr]
  · rw [hφ s]
    subst hPg hPz
    simp only [hF, hG]

/-- **The SK smart-path profile.**  For `N > 0`, `q ≥ 0` there are functions `φ` (the normalized
free energy along the smart path) and `A` (the expected squared overlap along the smart path)
with `φ 0` the SK free energy, `φ (π/2)` the decoupled free energy,
`φ' = (β²/2) sin cos (A - (1-q)²)` and `A ≥ 0`, where `A t` is the expectation over the two
disorders of the Gibbs average of `(R₁,₂ - q)²` for the smart-path energy at time `t`.  This is
the case `ηᵢ = h` of `exists_sk_smart_path_profile_site_field`. -/
theorem exists_sk_smart_path_profile {N : ℕ} (hN : 0 < N) (β h q : ℝ) (hq : 0 ≤ q) :
    ∃ φ A : ℝ → ℝ,
      φ 0 = (N : ℝ)⁻¹ * ∫ g : FinPairs N → ℝ, Real.log (∑ σ : Fin N → ℤˣ,
        Real.exp ((Real.sqrt N)⁻¹ * β *
          (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
          h * ∑ i, ((σ i : ℤ) : ℝ)))
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ∧
      φ (Real.pi / 2) = Real.log 2 +
        ∫ x : ℝ, Real.log (Real.cosh (β * Real.sqrt q * x + h)) ∂(gaussianReal 0 1) ∧
      (∀ t, HasDerivAt φ (β ^ 2 / 2 * Real.sin t * Real.cos t * (A t - (1 - q) ^ 2)) t) ∧
      (∀ t, 0 ≤ A t) ∧
      (∀ t, A t = ∫ ω : (FinPairs N → ℝ) × (Fin N → ℝ), ∫ σ : Fin 2 → (Fin N → ℤˣ),
          (((N : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))) - q) ^ 2
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a =>
            Real.cos t * ((Real.sqrt N)⁻¹ * β *
              ∑ p : FinPairs N, ω.1 p * ((a p.val.1 : ℤ) : ℝ) * ((a p.val.2 : ℤ) : ℝ)) +
            Real.sin t * (β * Real.sqrt q * ∑ i, ω.2 i * ((a i : ℤ) : ℝ)) +
            h * ∑ i, ((a i : ℤ) : ℝ))
          ∂((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
            (Measure.pi fun _ : Fin N => gaussianReal 0 1))) ∧
      ∀ s, φ s = (N : ℝ)⁻¹ * ∫ ω : (FinPairs N → ℝ) × (Fin N → ℝ),
        Real.log (∑ σ : Fin N → ℤˣ,
          Real.exp (Real.cos s * ((Real.sqrt N)⁻¹ * β *
            ∑ p : FinPairs N, ω.1 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
            Real.sin s * (β * Real.sqrt q * ∑ i, ω.2 i * ((σ i : ℤ) : ℝ)) +
            h * ∑ i, ((σ i : ℤ) : ℝ)))
        ∂((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin N => gaussianReal 0 1)) := by
  obtain ⟨φ, A, h0, hpi, hd, hA0, hA, hφ⟩ :=
    exists_sk_smart_path_profile_site_field hN β q hq fun _ => h
  refine ⟨φ, A, ?_, ?_, hd, hA0, fun t => ?_, fun s => ?_⟩
  · simpa only [← Finset.mul_sum] using h0
  · rw [hpi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_pos.2 hN).ne', one_mul]
  · simpa only [← Finset.mul_sum] using hA t
  · simpa only [← Finset.mul_sum] using hφ s

section RandomField

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- **The SK smart-path profile for a random external field.**  The fields `hᵢ` are i.i.d. of
law `μ` with a finite first moment and independent of the two Gaussian disorders.  Then the
normalized free energy `φ` along the smart path, averaged over the fields, starts at the SK free
energy, ends at `log 2 + 𝔼 log cosh (β √q z + h)`, and has derivative
`(β² / 2) sin cos (A - (1 - q)²)`, where `A t ≥ 0` is the expected squared overlap at time `t`.
For each value of the fields this is `exists_sk_smart_path_profile_site_field`; the derivative is
bounded uniformly in the fields, so it passes under their integral. -/
theorem exists_sk_smart_path_profile_random_field {N : ℕ} (hN : 0 < N) (β q : ℝ) (hq : 0 ≤ q)
    (hμ : Integrable (fun x => x) μ) :
    ∃ φ A : ℝ → ℝ,
      φ 0 = (N : ℝ)⁻¹ * ∫ ω : (Fin N → ℝ) × (FinPairs N → ℝ), Real.log (∑ σ : Fin N → ℤˣ,
        Real.exp ((√N)⁻¹ * β *
          ∑ p : FinPairs N, ω.2 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ) +
            ∑ i, ω.1 i * ((σ i : ℤ) : ℝ)))
        ∂((Measure.pi fun _ : Fin N => μ).prod
          (Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) ∧
      φ (Real.pi / 2) = Real.log 2 + ∫ p : ℝ × ℝ, Real.log (Real.cosh (β * √q * p.2 + p.1))
        ∂(μ.prod (gaussianReal 0 1)) ∧
      (∀ t, HasDerivAt φ (β ^ 2 / 2 * Real.sin t * Real.cos t * (A t - (1 - q) ^ 2)) t) ∧
      (∀ t, 0 ≤ A t) ∧
      (∀ t, A t = ∫ ω : (Fin N → ℝ) × ((FinPairs N → ℝ) × (Fin N → ℝ)),
          ∫ σ : Fin 2 → (Fin N → ℤˣ),
          (((N : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))) - q) ^ 2
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a =>
            Real.cos t * ((√N)⁻¹ * β *
              ∑ p : FinPairs N, ω.2.1 p * ((a p.val.1 : ℤ) : ℝ) * ((a p.val.2 : ℤ) : ℝ)) +
            Real.sin t * (β * √q * ∑ i, ω.2.2 i * ((a i : ℤ) : ℝ)) +
            ∑ i, ω.1 i * ((a i : ℤ) : ℝ))
          ∂((Measure.pi fun _ : Fin N => μ).prod
            ((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
              (Measure.pi fun _ : Fin N => gaussianReal 0 1)))) ∧
      ∀ s, φ s = (N : ℝ)⁻¹ * ∫ ω : (Fin N → ℝ) × ((FinPairs N → ℝ) × (Fin N → ℝ)),
        Real.log (∑ σ : Fin N → ℤˣ,
          Real.exp (Real.cos s * ((√N)⁻¹ * β *
            ∑ p : FinPairs N, ω.2.1 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
            Real.sin s * (β * √q * ∑ i, ω.2.2 i * ((σ i : ℤ) : ℝ)) +
            ∑ i, ω.1 i * ((σ i : ℤ) : ℝ)))
        ∂((Measure.pi fun _ : Fin N => μ).prod
          ((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
            (Measure.pi fun _ : Fin N => gaussianReal 0 1))) := by
  obtain ⟨Pμ, hPμ⟩ : ∃ P : Measure (Fin N → ℝ), P = Measure.pi fun _ : Fin N => μ := ⟨_, rfl⟩
  obtain ⟨Pg, hPg⟩ : ∃ Pg : Measure (FinPairs N → ℝ),
      Pg = Measure.pi fun _ : FinPairs N => gaussianReal 0 1 := ⟨_, rfl⟩
  obtain ⟨Pz, hPz⟩ : ∃ Pz : Measure (Fin N → ℝ),
      Pz = Measure.pi fun _ : Fin N => gaussianReal 0 1 := ⟨_, rfl⟩
  have : IsProbabilityMeasure Pμ := by rw [hPμ]; infer_instance
  have : IsProbabilityMeasure Pg := by rw [hPg]; infer_instance
  have : IsProbabilityMeasure Pz := by rw [hPz]; infer_instance
  -- the energy, the log-partition function and the squared overlap
  obtain ⟨E, hE⟩ : ∃ E : ℝ → (Fin N → ℝ) × ((FinPairs N → ℝ) × (Fin N → ℝ)) → (Fin N → ℤˣ) → ℝ,
      ∀ s ω a, E s ω a = Real.cos s * ((√N)⁻¹ * β *
          ∑ p : FinPairs N, ω.2.1 p * ((a p.val.1 : ℤ) : ℝ) * ((a p.val.2 : ℤ) : ℝ)) +
        Real.sin s * (β * √q * ∑ i, ω.2.2 i * ((a i : ℤ) : ℝ)) + ∑ i, ω.1 i * ((a i : ℤ) : ℝ) :=
    ⟨_, fun _ _ _ => rfl⟩
  have hE' (s : ℝ) ω : E s ω = fun a => Real.cos s * ((√N)⁻¹ * β *
      ∑ p : FinPairs N, ω.2.1 p * ((a p.val.1 : ℤ) : ℝ) * ((a p.val.2 : ℤ) : ℝ)) +
      Real.sin s * (β * √q * ∑ i, ω.2.2 i * ((a i : ℤ) : ℝ)) + ∑ i, ω.1 i * ((a i : ℤ) : ℝ) :=
    funext (hE s ω)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ → (Fin N → ℝ) × ((FinPairs N → ℝ) × (Fin N → ℝ)) → ℝ, ∀ t ω,
      Q t ω = ∫ σ : Fin 2 → (Fin N → ℤˣ),
        (((N : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))) - q) ^ 2
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (E t ω)) := ⟨_, fun _ _ => rfl⟩
  have hEm (s : ℝ) (a : Fin N → ℤˣ) : Measurable fun ω => E s ω a := by
    simp only [hE]
    fun_prop
  have hEi (s : ℝ) (a : Fin N → ℤˣ) : Integrable (fun ω => E s ω a) (Pμ.prod (Pg.prod Pz)) := by
    have hγ : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
      memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)
    have hg1 (p : FinPairs N) : Integrable
        (fun ω : (Fin N → ℝ) × ((FinPairs N → ℝ) × (Fin N → ℝ)) => ω.2.1 p)
        (Pμ.prod (Pg.prod Pz)) := by
      subst hPg
      exact ((integrable_comp_eval (μ := fun _ : FinPairs N => gaussianReal 0 1) (i := p)
        hγ).comp_fst _).comp_snd _
    have hz1 (i : Fin N) : Integrable
        (fun ω : (Fin N → ℝ) × ((FinPairs N → ℝ) × (Fin N → ℝ)) => ω.2.2 i)
        (Pμ.prod (Pg.prod Pz)) := by
      subst hPz
      exact ((integrable_comp_eval (μ := fun _ : Fin N => gaussianReal 0 1) (i := i)
        hγ).comp_snd _).comp_snd _
    have hη1 (i : Fin N) : Integrable
        (fun ω : (Fin N → ℝ) × ((FinPairs N → ℝ) × (Fin N → ℝ)) => ω.1 i)
        (Pμ.prod (Pg.prod Pz)) := by
      subst hPμ
      exact (integrable_comp_eval (μ := fun _ : Fin N => μ) (i := i) hμ).comp_fst _
    simp only [hE]
    exact (((integrable_finsetSum _ fun p _ => ((hg1 p).mul_const _).mul_const _).const_mul
      _).const_mul _ |>.add ((integrable_finsetSum _ fun i _ => (hz1 i).mul_const _).const_mul
        _ |>.const_mul _)).add (integrable_finsetSum _ fun i _ => (hη1 i).mul_const _)
  have hLint (s : ℝ) : Integrable (fun ω => Real.log (∑ σ, Real.exp (E s ω σ)))
      (Pμ.prod (Pg.prod Pz)) := integrable_log_sum_exp (hEi s)
  have hQint (t : ℝ) : Integrable (Q t) (Pμ.prod (Pg.prod Pz)) := by
    rw [show Q t = _ from funext (hQ t)]
    exact integrable_integral_pi_count_tilted_det (R := Fin 2) (fun a => (hEm t a).aemeasurable) _
  have hQ0 (t : ℝ) ω : 0 ≤ Q t ω := by
    rw [hQ]
    exact integral_nonneg fun σ => sq_nonneg _
  have hQle (t : ℝ) ω : Q t ω ≤ (1 + |q|) ^ 2 := by
    rw [hQ]
    refine (integral_mono Integrable.of_finite (integrable_const ((1 + |q|) ^ 2))
      fun σ => ?_).trans_eq (by simp)
    have hR := abs_inv_mul_units_dotProduct_le_one (c := N) (by simp) (σ 0) (σ 1)
    nlinarith [abs_le.1 hR, abs_nonneg q, le_abs_self q, neg_abs_le q]
  -- the profile for each value of the fields
  have hfib (η : Fin N → ℝ) := exists_sk_smart_path_profile_site_field hN β q hq η
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = β ^ 2 / 2 * ((1 + |q|) ^ 2 + (1 - q) ^ 2) := ⟨_, rfl⟩
  have hφ (s : ℝ) : (N : ℝ)⁻¹ * ∫ ω, Real.log (∑ σ, Real.exp (E s ω σ)) ∂(Pμ.prod (Pg.prod Pz)) =
      ∫ η, (N : ℝ)⁻¹ * ∫ ω, Real.log (∑ σ, Real.exp (E s (η, ω) σ)) ∂(Pg.prod Pz) ∂Pμ := by
    rw [integral_prod _ (hLint s), integral_const_mul]
  have hA (t : ℝ) : ∫ ω, Q t ω ∂(Pμ.prod (Pg.prod Pz)) =
      ∫ η, ∫ ω, Q t (η, ω) ∂(Pg.prod Pz) ∂Pμ := integral_prod _ (hQint t)
  have hderiv (t : ℝ) : HasDerivAt (fun s => ∫ η, (N : ℝ)⁻¹ *
      ∫ ω, Real.log (∑ σ, Real.exp (E s (η, ω) σ)) ∂(Pg.prod Pz) ∂Pμ)
      (∫ η, β ^ 2 / 2 * Real.sin t * Real.cos t *
        (∫ ω, Q t (η, ω) ∂(Pg.prod Pz) - (1 - q) ^ 2) ∂Pμ) t := by
    refine hasDerivAt_integral_of_norm_deriv_le_const (F := fun s η => (N : ℝ)⁻¹ *
        ∫ ω, Real.log (∑ σ, Real.exp (E s (η, ω) σ)) ∂(Pg.prod Pz))
      (F' := fun x η => β ^ 2 / 2 * Real.sin x * Real.cos x *
        (∫ ω, Q x (η, ω) ∂(Pg.prod Pz) - (1 - q) ^ 2)) M
      (fun s => ((hLint s).integral_prod_left.const_mul _).aestronglyMeasurable)
      ((hLint t).integral_prod_left.const_mul _) (ae_of_all _ fun η x => ?_)
      (ae_of_all _ fun η x => ?_)
    · have h0 : 0 ≤ ∫ ω, Q x (η, ω) ∂(Pg.prod Pz) := integral_nonneg fun ω => hQ0 x (η, ω)
      have h1 : ∫ ω, Q x (η, ω) ∂(Pg.prod Pz) ≤ (1 + |q|) ^ 2 :=
        (integral_mono_of_nonneg (ae_of_all _ fun ω => hQ0 x _) (integrable_const _)
          (ae_of_all _ fun ω => hQle x _)).trans_eq (by simp)
      have hd : |∫ ω, Q x (η, ω) ∂(Pg.prod Pz) - (1 - q) ^ 2| ≤ (1 + |q|) ^ 2 + (1 - q) ^ 2 := by
        rw [abs_le]
        constructor <;> linarith [sq_nonneg (1 - q), sq_nonneg (1 + |q|)]
      have hsc := mul_le_mul (mul_le_mul (Real.abs_sin_le_one x) (Real.abs_cos_le_one x)
        (abs_nonneg _) zero_le_one) hd (abs_nonneg _) (by norm_num)
      rw [Real.norm_eq_abs, hM, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ β ^ 2 / 2)]
      linarith [mul_le_mul_of_nonneg_left hsc (by positivity : 0 ≤ β ^ 2 / 2)]
    · obtain ⟨φ', A', -, -, hd, -, hA', hφ'⟩ := hfib η
      have e1 : (fun s => (N : ℝ)⁻¹ *
          ∫ ω, Real.log (∑ σ, Real.exp (E s (η, ω) σ)) ∂(Pg.prod Pz)) = φ' := by
        funext s
        rw [hφ' s]
        subst hPg hPz
        simp only [hE]
      have e2 : A' x = ∫ ω, Q x (η, ω) ∂(Pg.prod Pz) := by
        rw [hA' x]
        subst hPg hPz
        simp only [hQ, hE']
      rw [e1, ← e2]
      exact hd x
  refine ⟨fun s => (N : ℝ)⁻¹ * ∫ ω, Real.log (∑ σ, Real.exp (E s ω σ)) ∂(Pμ.prod (Pg.prod Pz)),
    fun t => ∫ ω, Q t ω ∂(Pμ.prod (Pg.prod Pz)), ?_, ?_, fun t => ?_,
    fun t => integral_nonneg (hQ0 t), fun t => ?_, fun s => ?_⟩
  · have hmap : (Pμ.prod (Pg.prod Pz)).map (Prod.map id Prod.fst) = Pμ.prod Pg := by
      rw [← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id,
        measurePreserving_fst.map_eq]
    dsimp only
    rw [← hPμ, ← hPg, ← hmap, integral_map (measurable_id.prodMap measurable_fst).aemeasurable
      (by fun_prop : Measurable fun ω : (Fin N → ℝ) × (FinPairs N → ℝ) =>
        Real.log (∑ σ : Fin N → ℤˣ, Real.exp ((√N)⁻¹ * β *
          ∑ p : FinPairs N, ω.2 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ) +
            ∑ i, ω.1 i * ((σ i : ℤ) : ℝ)))).aestronglyMeasurable]
    simp only [hE, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero, Prod.map_fst,
      Prod.map_snd, id]
  · have hend (η : Fin N → ℝ) : (N : ℝ)⁻¹ *
        ∫ ω, Real.log (∑ σ, Real.exp (E (Real.pi / 2) (η, ω) σ)) ∂(Pg.prod Pz) =
        (N : ℝ)⁻¹ * ∑ i, (Real.log 2 +
          ∫ x : ℝ, Real.log (Real.cosh (β * √q * x + η i)) ∂(gaussianReal 0 1)) := by
      obtain ⟨φ', -, -, hpi, -, -, -, hφ'⟩ := hfib η
      rw [← hpi, hφ']
      subst hPg hPz
      simp only [hE]
    dsimp only
    rw [hφ]
    simp_rw [hend]
    rw [hPμ, integral_inv_mul_sum_log_cosh_site_field μ hμ hN]
  · have := hderiv t
    simp_rw [← hφ] at this
    convert this using 1
    dsimp only
    rw [hA t, integral_const_mul, integral_sub_const_of_isProbabilityMeasure _ _ _
      (hQint t).integral_prod_left]
  · dsimp only
    subst hPμ hPg hPz
    simp only [hQ, hE']
  · subst hPμ hPg hPz
    simp only [hE]

end RandomField

end SpinGlasses
