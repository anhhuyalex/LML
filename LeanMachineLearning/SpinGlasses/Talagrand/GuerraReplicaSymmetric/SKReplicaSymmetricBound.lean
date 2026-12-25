/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.OffDiag
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
public import LeanMachineLearning.SpinGlasses.Talagrand.DecoupledSystems.SKDecoupled
public import LeanMachineLearning.SpinGlasses.Talagrand.DecoupledSystems.SKFirstMoment
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Interpolation.LogPartition
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SinCosEndpoint
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.InterpolationReplica
import Mathlib.Algebra.BigOperators.Sym
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Covariances and endpoint calculus for Guerra's replica-symmetric interpolation

This module supplies the pieces of the smart-path calculation of Talagrand, *Spin Glasses*,
Section 1.3, that do not depend on the bundled smart path.  The independent cavity field has the
explicit form `β √q ∑ i, z i * σ i`, where the `z i` are independent standard Gaussians, and its
covariance is `β² q (σ ⬝ᵥ τ)`; this is stated for arbitrary finite real vectors, so it can be
reused by spherical and relaxed spin models.  The SK pair field has covariance
`N β² / 2 (R² - 1/N)`, and the two combine to the completed square of Eq. (1.64).  The
derivative along the trigonometric interpolation and the calculus endpoint estimates then give
the replica-symmetric bound, which is assembled in `SKGuerraBound.lean`.

## Main declarations

* The covariance of the pair-indexed SK Gaussian field, `integral_sk_pair_field_mul_eq_overlap`,
  is in `DecoupledSystems/SKFirstMoment.lean`, where Eq. (1.84) also uses it.
* `SpinGlasses.integral_decoupled_gaussian_field_mul`: covariance of Guerra's independent
  site-Gaussian field.
* `SpinGlasses.sk_smart_path_half_covariance_difference_eq`: Eq. (1.64).
* `SpinGlasses.hasDerivAt_normalized_log_sum_exp_trig_of_covariance_difference`: the derivative
  along the trigonometric path when the covariance difference is a completed square.
* `SpinGlasses.hasDerivAt_normalized_log_sum_exp_trig_random_field`: the same derivative for a
  random external field, in terms of the expected squared overlap of two replicas.
* `SpinGlasses.le_endpoint_of_trig_square_deriv`, `SpinGlasses.ge_endpoint_of_trig_square_deriv`:
  the calculus endpoint estimates.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I,
  Section 1.3, Eq. (1.64) and Theorem 1.3.7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real

namespace SpinGlasses

variable {ι : Type*} [Fintype ι]

/-- The covariance of Guerra's independent site-Gaussian field.  This is the
decoupled contribution to the covariance difference in Eq. (1.64). -/
theorem integral_decoupled_gaussian_field_mul (β q : ℝ) (hq : 0 ≤ q)
    (σ τ : ι → ℝ) :
    ∫ z : ι → ℝ,
      (β * Real.sqrt q * ∑ i, z i * σ i) *
        (β * Real.sqrt q * ∑ i, z i * τ i)
      ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
      β ^ 2 * q * (σ ⬝ᵥ τ) := by
  have hc (u v : ℝ) : (β * Real.sqrt q * u) * (β * Real.sqrt q * v) = β ^ 2 * q * (u * v) := by
    linear_combination (β ^ 2 * (u * v)) * Real.sq_sqrt hq
  simp_rw [sum_mul_comm_eq_dotProduct, hc]
  rw [integral_const_mul, ProbabilityTheory.integral_dotProduct_mul_dotProduct_pi_gaussianReal]

/-- The algebraic covariance difference used by Guerra's smart path.  The hypotheses are the
interacting and decoupled covariance computations; the conclusion is Eq. (1.64), written with
the conventional factor one half in the Gaussian interpolation covariance difference. -/
theorem smart_path_half_covariance_difference_eq [Nonempty ι] (β q : ℝ)
    (σ τ : ι → ℝ) (C D : ℝ)
    (hC : C = (Fintype.card ι : ℝ) * β ^ 2 / 2 *
      (((Fintype.card ι : ℝ)⁻¹ * (σ ⬝ᵥ τ)) ^ 2 - (Fintype.card ι : ℝ)⁻¹))
    (hD : D = β ^ 2 * q * (σ ⬝ᵥ τ)) :
    (Fintype.card ι : ℝ)⁻¹ * ((C - D) / 2) =
      β ^ 2 / 4 *
        (((Fintype.card ι : ℝ)⁻¹ * (σ ⬝ᵥ τ) - q) ^ 2 - q ^ 2 -
          (Fintype.card ι : ℝ)⁻¹) := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hdot : (σ ⬝ᵥ τ) = (Fintype.card ι : ℝ) *
      ((Fintype.card ι : ℝ)⁻¹ * (σ ⬝ᵥ τ)) := by
    rw [mul_inv_cancel_left₀ hN]
  rw [hC, hD, hdot]
  field_simp
  ring

/-- The normalized derivative along a trigonometric Gaussian interpolation when the covariance
difference has the completed-square form of Guerra's smart path, for an external field `B η` with
integrable values, independent of the two interpolated fields.  This reuses the general Gaussian
interpolation theorem; it is independent of the SK realization of the two fields. -/
theorem hasDerivAt_normalized_integral_log_sum_exp_trig_of_covariance_difference
    {α Ω Ω₀ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {mΩ₀ : MeasurableSpace Ω₀}
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {X Y : α → Ω → ℝ}
    {N : ℕ} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (β q t : ℝ) (r : α → α → ℝ)
    (hXY : HasGaussianLaw (fun ω s => Sum.elim X Y s ω) P)
    (hX : ∀ a, ∫ ω, X a ω ∂P = 0) (hY : ∀ a, ∫ ω, Y a ω ∂P = 0)
    (h0 : ∀ a b, ∫ ω, X a ω * Y b ω ∂P = 0)
    (hCov : ∀ a b, (N : ℝ)⁻¹ *
      ((∫ ω, X a ω * X b ω ∂P - ∫ ω, Y a ω * Y b ω ∂P) / 2) =
        β ^ 2 / 4 * ((r a b - q) ^ 2 - q ^ 2 - (N : ℝ)⁻¹))
    (hdiag : ∀ a, r a a = 1) {B : Ω₀ → α → ℝ} (hB : ∀ a, Integrable (fun η => B η a) P₀) :
    HasDerivAt (fun s => (N : ℝ)⁻¹ *
      ∫ η, ∫ ω, Real.log (∑ a, Real.exp (Real.cos s * X a ω +
        Real.sin s * Y a ω + B η a)) ∂P ∂P₀)
      (β ^ 2 / 2 * Real.sin t * Real.cos t *
        ∫ η, ∫ ω, ∫ p : α × α, ((r p.1 p.2 - q) ^ 2 - (1 - q) ^ 2)
          ∂((Measure.count.tilted fun a => Real.cos t * X a ω +
            Real.sin t * Y a ω + B η a).prod
            (Measure.count.tilted fun a => Real.cos t * X a ω +
              Real.sin t * Y a ω + B η a)) ∂P ∂P₀) t := by
  have hderiv := hasDerivAt_integral_conditional_log_sum_exp_trig P₀ hXY hX hY h0 B hB t
  have hkernel (a b : α) :
      (N : ℝ)⁻¹ *
          ((∫ ω, Y a ω * Y a ω ∂P - ∫ ω, X a ω * X a ω ∂P) -
            (∫ ω, Y a ω * Y b ω ∂P - ∫ ω, X a ω * X b ω ∂P)) =
        β ^ 2 / 2 * ((r a b - q) ^ 2 - (1 - q) ^ 2) := by
    have hdiag_cov := hCov a a
    rw [hdiag a] at hdiag_cov
    linarith only [hdiag_cov, hCov a b]
  refine (hderiv.const_mul (N : ℝ)⁻¹).congr_deriv ?_
  simp only [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun η => integral_congr_ae (ae_of_all _ fun ω =>
    integral_congr_ae (ae_of_all _ fun p => ?_)))
  linear_combination (Real.sin t * Real.cos t) * hkernel p.1 p.2

/-- The normalized derivative along a trigonometric Gaussian interpolation when the covariance
difference has the completed-square form of Guerra's smart path, for a deterministic external
field.  It is the case of a one-point probability space in
`hasDerivAt_normalized_integral_log_sum_exp_trig_of_covariance_difference`. -/
theorem hasDerivAt_normalized_log_sum_exp_trig_of_covariance_difference
    {α Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X Y : α → Ω → ℝ}
    {N : ℕ} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (β q t : ℝ) (r : α → α → ℝ)
    (hXY : HasGaussianLaw (fun ω s => Sum.elim X Y s ω) P)
    (hX : ∀ a, ∫ ω, X a ω ∂P = 0) (hY : ∀ a, ∫ ω, Y a ω ∂P = 0)
    (h0 : ∀ a b, ∫ ω, X a ω * Y b ω ∂P = 0)
    (hCov : ∀ a b, (N : ℝ)⁻¹ *
      ((∫ ω, X a ω * X b ω ∂P - ∫ ω, Y a ω * Y b ω ∂P) / 2) =
        β ^ 2 / 4 * ((r a b - q) ^ 2 - q ^ 2 - (N : ℝ)⁻¹))
    (hdiag : ∀ a, r a a = 1) (h : α → ℝ) :
    HasDerivAt (fun s => (N : ℝ)⁻¹ *
      ∫ ω, Real.log (∑ a, Real.exp (Real.cos s * X a ω +
        Real.sin s * Y a ω + h a)) ∂P)
      (β ^ 2 / 2 * Real.sin t * Real.cos t *
        ∫ ω, ∫ p : α × α, ((r p.1 p.2 - q) ^ 2 - (1 - q) ^ 2)
          ∂((Measure.count.tilted fun a => Real.cos t * X a ω +
            Real.sin t * Y a ω + h a).prod
            (Measure.count.tilted fun a => Real.cos t * X a ω +
              Real.sin t * Y a ω + h a)) ∂P) t := by
  simpa only [integral_dirac] using
    hasDerivAt_normalized_integral_log_sum_exp_trig_of_covariance_difference
      (P₀ := Measure.dirac ()) β q t r hXY hX hY h0 hCov hdiag (B := fun _ => h)
      fun _ => integrable_const _

/-- **The normalized derivative along the smart path, with a random external field and two
replicas.**  This is `hasDerivAt_normalized_integral_log_sum_exp_trig_of_covariance_difference`
with the average over the field and over the two interpolated fields written as one integral, and
with the remainder written as the expected Gibbs average of `(r(σ¹, σ²) - q)²` over two
replicas. -/
theorem hasDerivAt_normalized_log_sum_exp_trig_random_field
    {α Ω Ω₀ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {mΩ₀ : MeasurableSpace Ω₀}
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {X Y : α → Ω → ℝ}
    {N : ℕ} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (β q t : ℝ) (r : α → α → ℝ)
    (hXY : HasGaussianLaw (fun ω s => Sum.elim X Y s ω) P)
    (hX : ∀ a, ∫ ω, X a ω ∂P = 0) (hY : ∀ a, ∫ ω, Y a ω ∂P = 0)
    (h0 : ∀ a b, ∫ ω, X a ω * Y b ω ∂P = 0)
    (hCov : ∀ a b, (N : ℝ)⁻¹ *
      ((∫ ω, X a ω * X b ω ∂P - ∫ ω, Y a ω * Y b ω ∂P) / 2) =
        β ^ 2 / 4 * ((r a b - q) ^ 2 - q ^ 2 - (N : ℝ)⁻¹))
    (hdiag : ∀ a, r a a = 1) {B : Ω₀ → α → ℝ} (hB : ∀ a, Integrable (fun η => B η a) P₀) :
    HasDerivAt (fun s => (N : ℝ)⁻¹ *
      ∫ ω, Real.log (∑ a, Real.exp (Real.cos s * X a ω.2 +
        Real.sin s * Y a ω.2 + B ω.1 a)) ∂(P₀.prod P))
      (β ^ 2 / 2 * Real.sin t * Real.cos t *
        ((∫ ω, ∫ σ : Fin 2 → α, (r (σ 0) (σ 1) - q) ^ 2
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a => Real.cos t * X a ω.2 +
            Real.sin t * Y a ω.2 + B ω.1 a) ∂(P₀.prod P)) - (1 - q) ^ 2)) t := by
  have := hXY.isProbabilityMeasure
  have hE (s : ℝ) (a : α) : Integrable (fun ω : Ω₀ × Ω => Real.cos s * X a ω.2 +
      Real.sin s * Y a ω.2 + B ω.1 a) (P₀.prod P) :=
    (((hXY.eval (Sum.inl a)).integrable.comp_snd P₀).const_mul _).add
      (((hXY.eval (Sum.inr a)).integrable.comp_snd P₀).const_mul _) |>.add ((hB a).comp_fst P)
  have hQ := integrable_integral_pi_count_tilted_det (R := Fin 2) (P := P₀.prod P)
    (g := fun a ω => Real.cos t * X a ω.2 + Real.sin t * Y a ω.2 + B ω.1 a)
    (fun a => (hE t a).aemeasurable) fun σ => (r (σ 0) (σ 1) - q) ^ 2
  rw [show (fun s => (N : ℝ)⁻¹ * ∫ ω, Real.log (∑ a, Real.exp (Real.cos s * X a ω.2 +
      Real.sin s * Y a ω.2 + B ω.1 a)) ∂(P₀.prod P)) = _ from
    funext fun s => congrArg _ (integral_prod _ (integrable_log_sum_exp (hE s)))]
  refine (hasDerivAt_normalized_integral_log_sum_exp_trig_of_covariance_difference β q t r hXY hX
    hY h0 hCov hdiag hB).congr_deriv (congrArg _ ?_)
  rw [← integral_sub_const_of_isProbabilityMeasure _ _ _ hQ]
  refine (integral_congr_ae (ae_of_all _ fun η => integral_congr_ae
    (ae_of_all _ fun ω => ?_))).trans
      (integral_prod _ (hQ.sub (integrable_const ((1 - q) ^ 2)))).symm
  simp only [Pi.sub_apply]
  rw [integral_sub_const_of_isProbabilityMeasure _ _ _ Integrable.of_finite,
    integral_pi_fin_two _ (fun x y => (r x y - q) ^ 2), integral_prod _ Integrable.of_finite]

/-- A calculus form of Guerra's endpoint estimate.  A derivative with a nonnegative square
remainder along the trigonometric path yields the usual replica-symmetric endpoint correction. -/
theorem le_endpoint_of_trig_square_deriv (φ A : ℝ → ℝ) (β q : ℝ)
    (hderiv : ∀ s, HasDerivAt φ
      (β ^ 2 / 2 * Real.sin s * Real.cos s * (A s - (1 - q) ^ 2)) s)
    (hA : ∀ s ∈ Set.Icc 0 (Real.pi / 2), 0 ≤ A s) :
    φ 0 ≤ φ (Real.pi / 2) + β ^ 2 / 4 * (1 - q) ^ 2 := by
  have h := Real.neg_half_le_sub_of_le_deriv hderiv (K := β ^ 2 / 2 * (1 - q) ^ 2) fun s hs => by
    have hsin : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi hs.1
      (hs.2.trans (by linarith [Real.pi_pos]))
    have hcos : 0 ≤ Real.cos s := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩
    have := hA s hs
    have h1 : 0 ≤ β ^ 2 / 2 * Real.sin s * Real.cos s * A s := by positivity
    nlinarith
  linarith

/-- **Two-sided endpoint estimate.**  If `φ' = (β² / 2) sin s cos s (A s - (1 - q)²)` on `ℝ` and
`A ≤ B` on `[0, π/2]`, then `φ (π/2) + (β² / 4) ((1 - q)² - B) ≤ φ 0` (the upper bound
`φ 0 ≤ φ (π/2) + (β² / 4)(1 - q)²` of `le_endpoint_of_trig_square_deriv` needs `A ≥ 0`). -/
theorem ge_endpoint_of_trig_square_deriv (φ A : ℝ → ℝ) (β q B : ℝ)
    (hderiv : ∀ s, HasDerivAt φ
      (β ^ 2 / 2 * Real.sin s * Real.cos s * (A s - (1 - q) ^ 2)) s)
    (hB : ∀ s ∈ Set.Icc 0 (Real.pi / 2), A s ≤ B) :
    φ (Real.pi / 2) + β ^ 2 / 4 * ((1 - q) ^ 2 - B) ≤ φ 0 := by
  have h := Real.sub_le_half_of_deriv_le hderiv (K := β ^ 2 / 2 * (B - (1 - q) ^ 2)) fun s hs => by
    have hsin : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi hs.1
      (hs.2.trans (by linarith [Real.pi_pos]))
    have hcos : 0 ≤ Real.cos s := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩
    have := hB s hs
    have h1 : 0 ≤ β ^ 2 / 2 * Real.sin s * Real.cos s := by positivity
    nlinarith
  linarith

/-- Eq. (1.64) for the SK pair field and the independent Guerra cavity field.  The proof
reuses their separate Gaussian covariance calculations and leaves only the model-independent
algebraic assembly to `smart_path_half_covariance_difference_eq`. -/
theorem sk_smart_path_half_covariance_difference_eq {N : ℕ} (hN : 0 < N)
    (β q : ℝ) (hq : 0 ≤ q) (σ τ : Fin N → ℤˣ) :
    (N : ℝ)⁻¹ *
      (((∫ g : FinPairs N → ℝ,
          ((Real.sqrt N)⁻¹ * β *
            ∑ p : FinPairs N,
              g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) *
            ((Real.sqrt N)⁻¹ * β *
              ∑ p : FinPairs N,
                g p * ((τ p.val.1 : ℤ) : ℝ) * ((τ p.val.2 : ℤ) : ℝ))
          ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) -
        (∫ z : Fin N → ℝ,
          (β * Real.sqrt q * ∑ i, z i * ((σ i : ℤ) : ℝ)) *
            (β * Real.sqrt q * ∑ i, z i * ((τ i : ℤ) : ℝ))
          ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1))) / 2) =
      β ^ 2 / 4 *
        ((((N : ℝ)⁻¹ *
          ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ))) - q) ^ 2 -
          q ^ 2 - (N : ℝ)⁻¹) := by
  let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  rw [integral_sk_pair_field_mul_eq_overlap hN,
    integral_decoupled_gaussian_field_mul β q hq]
  simpa using smart_path_half_covariance_difference_eq β q
    (fun i => ((σ i : ℤ) : ℝ)) (fun i => ((τ i : ℤ) : ℝ)) _ _ rfl rfl

end SpinGlasses
