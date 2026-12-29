/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.Tilted.FluctuationDissipation
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.Variance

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

* `MeasureTheory.hasDerivAt_integral_tilted_add_mul_div`: the derivative of the mean of `M / N` in
  the field is `β N` times its variance.
* `integral_sq_sub_sq_tilted_add_mul_eq_variance`: the second central moment under the tilt by
  `d + B b` is a variance, for every square-integrable `b`.
* `integral_tilted_variance_le`: the bound `2 K`, for every measure with `exp d` integrable.
* `integral_gibbs_variance_le`: the finite Gibbs sum (counting measure) form.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory intervalIntegral Filter Topology

/-- **The susceptibility is a variance**, for any measure `μ` (also `μ = 0`), any base energy
`d` with `exp d` integrable, and any bounded observable `M`, normalized by `N ≠ 0`: for the Gibbs
measure with the energy `d + β h M`, the derivative in the field `h` of the mean of `M / N` is
`β N` times the variance of `M / N`. -/
theorem MeasureTheory.hasDerivAt_integral_tilted_add_mul_div {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {d M : α → ℝ} (hd : Integrable (fun a => Real.exp (d a)) μ)
    (hM : AEMeasurable M μ) {K : ℝ} (hK : ∀ᵐ a ∂μ, |M a| ≤ K) (β h : ℝ) {N : ℝ} (hN : N ≠ 0) :
    HasDerivAt (fun h => ∫ a, M a / N ∂μ.tilted fun a => d a + h * (β * M a))
      (β * N * (∫ a, (M a / N) ^ 2 ∂(μ.tilted fun a => d a + h * (β * M a)) -
        (∫ a, M a / N ∂μ.tilted fun a => d a + h * (β * M a)) ^ 2)) h := by
  rcases eq_zero_or_neZero μ with rfl | _
  · simpa using hasDerivAt_const h (0 : ℝ)
  have hbd (c : ℝ) : ∀ᵐ a ∂μ, |c * M a| ≤ |c| * K := hK.mono fun a ha => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left ha (abs_nonneg c)
  refine (hasDerivAt_integral_tilted_add_mul hd (hM.const_mul β) (hM.div_const N) (hbd β)
    (C := |N⁻¹| * K) ((hbd N⁻¹).mono fun a ha => by rwa [div_eq_inv_mul]) h).congr_deriv ?_
  have h1 (a : α) : M a / N * (β * M a) = β * N * (M a / N) ^ 2 := by field_simp
  simp only [h1, integral_const_mul, integral_div]
  field_simp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {d b : α → ℝ} {K : ℝ}

/-- A tilt by `d + B b` is the tilt by `B b` of the measure with base energy `d`, so the second
central moment of `b` is a variance in the sense of `intervalIntegral_variance_tilted_mul_eq_sub`.
The observable `b` has to be square integrable under the tilted measure. -/
theorem integral_sq_sub_sq_tilted_add_mul_eq_variance
    (hd : Integrable (fun a => Real.exp (d a)) μ) {B : ℝ}
    (hb : MemLp b 2 (μ.tilted fun a => d a + B * b a)) :
    (∫ a, b a ^ 2 ∂μ.tilted (fun a => d a + B * b a)) -
      (∫ a, b a ∂μ.tilted (fun a => d a + B * b a)) ^ 2 =
    Var[b; (μ.tilted d).tilted (B * b ·)] := by
  have h : (μ.tilted d).tilted (B * b ·) = μ.tilted fun a => d a + B * b a := tilted_tilted hd _
  rw [h]
  rcases eq_zero_or_isProbabilityMeasure (μ.tilted fun a => d a + B * b a) with h0 | _
  · simp [h0]
  · exact (variance_eq_sub hb).symm

/-- **The integrated variance in the conjugate field is at most twice the bound.** For the
exponential family `μ_B = μ.tilted (d + B b)` with `exp d` integrable and `|b| ≤ K`,
`∫_{B₁}^{B₂} (⟨b²⟩_B - ⟨b⟩_B²) dB ≤ 2 K`. -/
theorem integral_tilted_variance_le [NeZero μ] (hd : Integrable (fun a => Real.exp (d a)) μ)
    (hb : AEMeasurable b μ) (hK : ∀ᵐ a ∂μ, |b a| ≤ K) (B₁ B₂ : ℝ) :
    ∫ B in B₁..B₂, ((∫ a, b a ^ 2 ∂μ.tilted (fun a => d a + B * b a)) -
      (∫ a, b a ∂μ.tilted (fun a => d a + B * b a)) ^ 2) ≤ 2 * K := by
  have := isProbabilityMeasure_tilted hd
  have hac := tilted_absolutelyContinuous μ d
  have hL (B : ℝ) : MemLp b 2 (μ.tilted fun a => d a + B * b a) :=
    have hac := tilted_absolutelyContinuous μ fun a => d a + B * b a
    .of_bound (hb.mono_ac hac).aestronglyMeasurable K (hac.ae_le hK)
  simp_rw [integral_sq_sub_sq_tilted_add_mul_eq_variance hd (hL _)]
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
