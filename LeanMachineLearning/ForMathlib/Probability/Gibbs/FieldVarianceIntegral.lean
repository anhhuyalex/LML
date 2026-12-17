/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.FluctuationDissipation

/-!
# The variance of a bounded observable is integrable in the conjugate field

For a measure `μ` and the exponential family `μ_B = μ.tilted (d + B b)` with weights
`exp (d x + B b x)`, the mean `⟨b⟩_B` of a bounded observable `b` has derivative
`⟨b²⟩_B - ⟨b⟩_B²` in `B`.  If `|b| ≤ K`, the variance integrated over any interval of fields is
therefore the increment of the mean:
`∫_{B₁}^{B₂} Var_B (b) dB = ⟨b⟩_{B₂} - ⟨b⟩_{B₁} ≤ 2 K`.  Since `μ_B` is the tilt of `μ.tilted d` by
`B b`, this is `ProbabilityTheory.intervalIntegral_variance_tilted_mul_eq_sub` with an additional
base energy `d`.  This is the concentration argument of
Krzakala--Zdeborová, Exercise 2.2 (2), for the magnetization of the random field Ising model, and
the same mechanism as Talagrand's field-integrated overlap concentration.

* `integral_tilted_variance_eq_sub`: the integrated variance is the increment of the mean.
* `integral_tilted_variance_le`: the bound `2 K`, for every measure with `exp d` integrable.
* `integral_gibbs_variance_le`: the finite Gibbs sum (counting measure) form.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory intervalIntegral Filter Topology

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [NeZero μ] {d b : α → ℝ} {K : ℝ}

/-- The mean of a bounded observable `F` under the exponential family `μ.tilted (d + B b)` is
differentiable in the field `B`, with derivative the covariance `⟨F b⟩ - ⟨F⟩⟨b⟩`. The measure `μ`
and the base energy `d` are arbitrary, if `exp d` is integrable. -/
theorem hasDerivAt_integral_tilted_add_mul (hd : Integrable (fun a => Real.exp (d a)) μ)
    (hb : AEMeasurable b μ) {F : α → ℝ} (hF : AEMeasurable F μ) (hK : ∀ᵐ a ∂μ, |b a| ≤ K) {C : ℝ}
    (hC : ∀ᵐ a ∂μ, |F a| ≤ C) (B : ℝ) :
    HasDerivAt (fun r : ℝ => ∫ a, F a ∂μ.tilted (fun a => d a + r * b a))
      ((∫ a, F a * b a ∂μ.tilted (fun a => d a + B * b a)) -
        (∫ a, F a ∂μ.tilted (fun a => d a + B * b a)) *
          ∫ a, b a ∂μ.tilted (fun a => d a + B * b a)) B := by
  have := isProbabilityMeasure_tilted hd
  have hac := tilted_absolutelyContinuous μ d
  have h := hasDerivAt_integral_tilted_mul_of_ae_abs_le (hb.mono_ac hac) (hF.mono_ac hac)
    (hac.ae_le hK) (hac.ae_le hC) B
  simp only [tilted_tilted hd] at h
  exact h

/-- A tilt by `d + B b` is the tilt by `B b` of the measure with base energy `d`, so that the
second central moment of a bounded `b` is a variance in the sense of
`intervalIntegral_variance_tilted_mul_eq_sub`. -/
theorem integral_sq_sub_sq_tilted_add_mul_eq_variance
    (hd : Integrable (fun a => Real.exp (d a)) μ) (hb : AEMeasurable b μ)
    (hK : ∀ᵐ a ∂μ, |b a| ≤ K) (B : ℝ) :
    (∫ a, b a ^ 2 ∂μ.tilted (fun a => d a + B * b a)) -
      (∫ a, b a ∂μ.tilted (fun a => d a + B * b a)) ^ 2 =
    Var[b; (μ.tilted d).tilted (B * b ·)] := by
  have := isProbabilityMeasure_tilted hd
  have hac := tilted_absolutelyContinuous μ d
  have hi : B ∈ interior (integrableExpSet b (μ.tilted d)) := by
    simp [integrableExpSet_eq_univ_of_ae_abs_le (hb.mono_ac hac) (hac.ae_le hK)]
  have := isProbabilityMeasure_tilted (interior_subset (s := integrableExpSet b (μ.tilted d)) hi)
  rw [variance_eq_sub (memLp_tilted_mul hi 2), tilted_tilted hd]
  rfl

/-- **The variance integrated over an interval of fields** is the increment of the mean. For the
exponential family `μ_B = μ.tilted (d + B b)` with `exp d` integrable and `b` bounded,
`∫_{B₁}^{B₂} (⟨b²⟩_B - ⟨b⟩_B²) dB = ⟨b⟩_{B₂} - ⟨b⟩_{B₁}`. -/
theorem integral_tilted_variance_eq_sub (hd : Integrable (fun a => Real.exp (d a)) μ)
    (hb : AEMeasurable b μ) (hK : ∀ᵐ a ∂μ, |b a| ≤ K) (B₁ B₂ : ℝ) :
    ∫ B in B₁..B₂, ((∫ a, b a ^ 2 ∂μ.tilted (fun a => d a + B * b a)) -
      (∫ a, b a ∂μ.tilted (fun a => d a + B * b a)) ^ 2) =
    (∫ a, b a ∂μ.tilted (fun a => d a + B₂ * b a)) -
      ∫ a, b a ∂μ.tilted (fun a => d a + B₁ * b a) := by
  have := isProbabilityMeasure_tilted hd
  have hac := tilted_absolutelyContinuous μ d
  simp_rw [integral_sq_sub_sq_tilted_add_mul_eq_variance hd hb hK]
  rw [intervalIntegral_variance_tilted_mul_eq_sub (hb.mono_ac hac) (hac.ae_le hK),
    tilted_tilted hd, tilted_tilted hd]
  rfl

/-- **The integrated variance in the conjugate field is at most twice the bound.** For the
exponential family `μ_B = μ.tilted (d + B b)` with `exp d` integrable and `|b| ≤ K`,
`∫_{B₁}^{B₂} (⟨b²⟩_B - ⟨b⟩_B²) dB ≤ 2 K`. -/
theorem integral_tilted_variance_le (hd : Integrable (fun a => Real.exp (d a)) μ)
    (hb : AEMeasurable b μ) (hK : ∀ᵐ a ∂μ, |b a| ≤ K) (B₁ B₂ : ℝ) :
    ∫ B in B₁..B₂, ((∫ a, b a ^ 2 ∂μ.tilted (fun a => d a + B * b a)) -
      (∫ a, b a ∂μ.tilted (fun a => d a + B * b a)) ^ 2) ≤ 2 * K := by
  have := isProbabilityMeasure_tilted hd
  have hac := tilted_absolutelyContinuous μ d
  simp_rw [integral_sq_sub_sq_tilted_add_mul_eq_variance hd hb hK]
  exact intervalIntegral_variance_tilted_mul_le (hb.mono_ac hac) (hac.ae_le hK)

/-- **The integrated variance in the conjugate field, finite Gibbs sums.** For weights
`exp (d x + B b x)` on a finite nonempty type with `|b| ≤ K`,
`∫_{B₁}^{B₂} (⟨b²⟩_B - ⟨b⟩_B²) dB ≤ 2 K`, where `⟨f⟩_B = ∑ exp (d + B b) f / ∑ exp (d + B b)`.
This is `integral_tilted_variance_le` for the counting measure. -/
theorem integral_gibbs_variance_le {α : Type*} [Fintype α] [Nonempty α] (d b : α → ℝ) {K : ℝ}
    (hK : ∀ x, |b x| ≤ K) (B₁ B₂ : ℝ) :
    ∫ B in B₁..B₂, ((∑ x, Real.exp (d x + B * b x) * b x ^ 2) / ∑ x, Real.exp (d x + B * b x) -
      ((∑ x, Real.exp (d x + B * b x) * b x) / ∑ x, Real.exp (d x + B * b x)) ^ 2) ≤ 2 * K := by
  let : MeasurableSpace α := ⊤
  have : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  have key := integral_tilted_variance_le (μ := (Measure.count : Measure α)) (d := d) (b := b)
    .of_finite measurable_from_top.aemeasurable (ae_of_all _ hK) B₁ B₂
  convert key using 3 with B
  simp only [integral_tilted_eq_div, integral_count, mul_comm (b _), mul_comm (b _ ^ 2)]
