/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeProduct
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.GaussianConvolution
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.ScaledStdGaussianJensen
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogCoshTaylor
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhRootEstimates
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhFixedPoint

/-!
# Lower bounds for the Hopfield partition function

Talagrand, Section 4.3, Propositions 4.3.3 and 4.3.4. With
`ψ z = ∑ i, log cosh (β ⟪η i, z⟫ + h i) - β N ‖z‖² / 2`, `q = β N` and `d = dim E`, the partition
function satisfies `2 ^ (-N) ∑ σ, w σ = (q / 2 π) ^ (d / 2) ∫ exp ψ`.

* `SpinGlasses.sum_log_cosh_sub_le_log_sum_exp`: `ψ z₀ ≤ log (2 ^ (-N) ∑ σ, w σ)` for every `z₀`, in
  any real inner product space.
* `SpinGlasses.exp_add_le_mul_integral_exp_of_tangent`: **Proposition 4.3.4**, for an arbitrary
  centre `z₀`: `exp (ψ z₀ + ‖g‖² / (2 q)) ≤ (q / 2 π) ^ (d / 2) ∫ exp ψ`, where
  `g = β ∑ i, tanh (β ⟪η i, z₀⟫ + h i) • η i - q • z₀`.
-/

@[expose] public section

open MeasureTheory Module ProbabilityTheory
open scoped RealInnerProductSpace

universe u v

namespace SpinGlasses

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The linear term of the expansion of the exponent of the partition function. -/
private theorem inner_smul_sum_smul_sub_smul (η : ι → E) (t : ι → ℝ) (β q : ℝ) (z₀ v : E) :
    ⟪β • ∑ i, t i • η i - q • z₀, v⟫ = ∑ i, t i * (β * ⟪η i, v⟫) - q * ⟪z₀, v⟫ := by
  simp only [inner_sub_left, real_inner_smul_left, sum_inner, Finset.mul_sum, mul_left_comm]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The lower bound for one centre.** For `β ≥ 0`, rows `η i` in a real inner product space,
fields `h i` and any `z₀`, `ψ z₀ ≤ log (2 ^ (-N) ∑ σ, w σ)`. The proof uses only
`2 ⟪u, z₀⟫ ≤ ‖u‖² + ‖z₀‖²`, so the space can have infinite dimension. For `β > 0` in finite
dimension `exp_add_le_mul_integral_exp_of_tangent` adds the term `‖g‖² / (2 q)`. -/
theorem sum_log_cosh_sub_le_log_sum_exp [DecidableEq ι] (η : ι → E) {β : ℝ} (hβ : 0 ≤ β)
    (h : ι → ℝ) (z₀ : E) :
    ∑ i, Real.log (Real.cosh (β * ⟪η i, z₀⟫ + h i)) - β * Fintype.card ι * ‖z₀‖ ^ 2 / 2 ≤
      Real.log (((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → ℤˣ, Real.exp (β * Fintype.card ι / 2 *
        ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • η i‖ ^ 2 +
        ∑ i, h i * ((σ i : ℤ) : ℝ))) := by
  have key (σ : ι → ℤˣ) : ∑ i, ((σ i : ℤ) : ℝ) * (β * ⟪η i, z₀⟫ + h i) -
      β * Fintype.card ι * ‖z₀‖ ^ 2 / 2 ≤ β * Fintype.card ι / 2 *
        ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • η i‖ ^ 2 +
        ∑ i, h i * ((σ i : ℤ) : ℝ) := by
    set u := (Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • η i with hu
    have h1 : ∑ i, ((σ i : ℤ) : ℝ) * (β * ⟪η i, z₀⟫ + h i) =
        β * Fintype.card ι * ⟪u, z₀⟫ + ∑ i, h i * ((σ i : ℤ) : ℝ) := by
      rcases isEmpty_or_nonempty ι with _ | _
      · simp
      have h2 : ∑ i, ((σ i : ℤ) : ℝ) * ⟪η i, z₀⟫ = Fintype.card ι * ⟪u, z₀⟫ := by
        rw [hu, real_inner_smul_left, mul_inv_cancel_left₀ (by simp), sum_inner]
        simp only [real_inner_smul_left]
      simp only [mul_add, mul_left_comm _ β, Finset.sum_add_distrib, ← Finset.mul_sum, h2,
        mul_comm (h _), mul_assoc]
    have h3 := mul_nonneg (by positivity : 0 ≤ β * Fintype.card ι / 2) (sq_nonneg ‖u - z₀‖)
    rw [norm_sub_sq_real] at h3
    linarith
  refine le_of_eq_of_le ?_ (Real.log_le_log (mul_pos (by positivity)
    (Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty)) (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun σ _ => Real.exp_le_exp.2 (key σ)) (by positivity)))
  simp only [Real.exp_sub, ← Finset.sum_div, Real.sum_exp_sum_units_mul_eq_exp_sum_log_cosh]
  rw [mul_div_assoc (2 ^ Fintype.card ι : ℝ), inv_mul_cancel_left₀ (by positivity),
    ← Real.exp_sub, Real.log_exp]

/-- **The tangent lower bound (Proposition 4.3.4).** For `β > 0`, rows `η i`, fields `h i`, and any
centre `z₀`, put `q = β N`, `ψ z = ∑ i, log cosh (β ⟪η i, z⟫ + h i) - q ‖z‖² / 2` and
`g = β ∑ i, tanh (β ⟪η i, z₀⟫ + h i) • η i - q • z₀`. Then
`exp (ψ z₀ + ‖g‖² / (2 q)) ≤ (q / (2 π)) ^ (d / 2) ∫ exp ψ`, `d = dim E`. -/
theorem exp_add_le_mul_integral_exp_of_tangent (η : ι → E) {β : ℝ} (hβ : 0 < β)
    (hN : 0 < Fintype.card ι) (h : ι → ℝ) (z₀ : E) :
    Real.exp (∑ i, Real.log (Real.cosh (β * ⟪η i, z₀⟫ + h i)) -
        β * Fintype.card ι * ‖z₀‖ ^ 2 / 2 +
      ‖β • ∑ i, Real.tanh (β * ⟪η i, z₀⟫ + h i) • η i - (β * Fintype.card ι) • z₀‖ ^ 2 /
        (2 * (β * Fintype.card ι))) ≤
    (β * Fintype.card ι / (2 * Real.pi)) ^ ((finrank ℝ E : ℝ) / 2) *
      ∫ z, Real.exp (∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h i)) -
        β * Fintype.card ι * ‖z‖ ^ 2 / 2) := by
  classical
  have hq : 0 < β * Fintype.card ι := mul_pos hβ (Nat.cast_pos.2 hN)
  have hint := (integrable_exp_and_sum_exp_eq_integral η hβ hN h).1
  set q : ℝ := β * Fintype.card ι
  -- the point `z₀ + w` is the maximum of the tangent lower bound
  obtain ⟨w, hw⟩ : ∃ w : E, β • ∑ i, Real.tanh (β * ⟪η i, z₀⟫ + h i) • η i - q • z₀ = q • w :=
    ⟨q⁻¹ • _, (smul_inv_smul₀ hq.ne' _).symm⟩
  rw [hw]
  refine le_of_eq_of_le ?_ (exp_integral_le_mul_integral_exp_of_le_add_sq_norm hq (z₀ + w) hint
    (integrable_const (∑ i, Real.log (Real.cosh (β * ⟪η i, z₀⟫ + h i)) - q * ‖z₀‖ ^ 2 / 2 +
      ‖q • w‖ ^ 2 / (2 * q))) fun v => ?_)
  · simp
  have h1 : ∑ i, (Real.log (Real.cosh (β * ⟪η i, z₀⟫ + h i)) +
      Real.tanh (β * ⟪η i, z₀⟫ + h i) * (β * ⟪η i, w + v⟫)) ≤
      ∑ i, Real.log (Real.cosh (β * ⟪η i, z₀ + (w + v)⟫ + h i)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have := Real.log_cosh_add_tanh_mul_sub_le_log_cosh (β * ⟪η i, z₀⟫ + h i)
      (β * ⟪η i, z₀ + (w + v)⟫ + h i)
    rwa [show β * ⟪η i, z₀ + (w + v)⟫ + h i - (β * ⟪η i, z₀⟫ + h i) = β * ⟪η i, w + v⟫ by
      rw [inner_add_right]; ring] at this
  have h2 := inner_smul_sum_smul_sub_smul η (fun i => Real.tanh (β * ⟪η i, z₀⟫ + h i)) β q z₀
    (w + v)
  rw [hw, real_inner_smul_left, inner_add_right w, real_inner_self_eq_norm_sq] at h2
  have h3 : ‖q • w‖ ^ 2 / (2 * q) = q * ‖w‖ ^ 2 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg hq.le]; field_simp
  rw [Finset.sum_add_distrib] at h1
  rw [h3, add_assoc, norm_add_sq_real z₀, norm_add_sq_real w]
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Third-order lower bound for the sum of `log cosh` terms (from (4.60)).** For the
increments `β ⟪η i, v⟫` of the arguments `β ⟪η i, z₀⟫ + h i`. -/
theorem sum_log_cosh_taylor_le (η : ι → E) (β : ℝ) (h : ι → ℝ) (z₀ v : E) :
    ∑ i, (Real.log (Real.cosh (β * ⟪η i, z₀⟫ + h i)) +
        Real.tanh (β * ⟪η i, z₀⟫ + h i) * (β * ⟪η i, v⟫) +
        (1 - Real.tanh (β * ⟪η i, z₀⟫ + h i) ^ 2) * (β * ⟪η i, v⟫) ^ 2 / 2 -
        Real.tanh (β * ⟪η i, z₀⟫ + h i) * (1 - Real.tanh (β * ⟪η i, z₀⟫ + h i) ^ 2) *
          (β * ⟪η i, v⟫) ^ 3 / 3 - (β * ⟪η i, v⟫) ^ 4 / 12) ≤
      ∑ i, Real.log (Real.cosh (β * ⟪η i, z₀ + v⟫ + h i)) := by
  refine Finset.sum_le_sum fun i _ => ?_
  have := (abs_le.1 (Real.abs_log_cosh_add_sub_taylor_le (β * ⟪η i, z₀⟫ + h i)
    (β * ⟪η i, v⟫))).1
  rw [inner_add_right]
  have e : β * ⟪η i, z₀⟫ + h i + β * ⟪η i, v⟫ = β * (⟪η i, z₀⟫ + ⟪η i, v⟫) + h i := by ring
  rw [e] at this
  linarith

/-- **Gaussian-averaged lower bound (Proposition 4.3.3, in general form).**
With `q = β N`, `κ i = 1 - tanh (β ⟪η i, z₀⟫ + h i) ^ 2` and any `a > 0` with
`q (1 - a) d ≤ β² ∑ i, κ i ‖η i‖²` (`d = dim E`):
`a ^ (-d / 2) exp (ψ z₀ - β⁴ ∑ i, ‖η i‖⁴ / (4 (q a)²)) ≤ (q / 2 π) ^ (d / 2) ∫ exp ψ`. -/
theorem rpow_mul_exp_sub_le_mul_integral_exp_of_gaussian_average (η : ι → E) {β : ℝ} (hβ : 0 < β)
    (hN : 0 < Fintype.card ι) (h : ι → ℝ) (z₀ : E) {a : ℝ} (ha : 0 < a)
    (hA : β * Fintype.card ι * (1 - a) * (finrank ℝ E : ℝ) ≤
      β ^ 2 * ∑ i, (1 - Real.tanh (β * ⟪η i, z₀⟫ + h i) ^ 2) * ‖η i‖ ^ 2) :
    a ^ (-((finrank ℝ E : ℝ) / 2)) *
      Real.exp (∑ i, Real.log (Real.cosh (β * ⟪η i, z₀⟫ + h i)) -
        β * Fintype.card ι * ‖z₀‖ ^ 2 / 2 -
        β ^ 4 * ∑ i, ‖η i‖ ^ 4 / (4 * (β * Fintype.card ι * a) ^ 2)) ≤
      (β * Fintype.card ι / (2 * Real.pi)) ^ ((finrank ℝ E : ℝ) / 2) *
        ∫ z, Real.exp (∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h i)) -
          β * Fintype.card ι * ‖z‖ ^ 2 / 2) := by
  classical
  have hq : 0 < β * Fintype.card ι := mul_pos hβ (Nat.cast_pos.2 hN)
  have hint := (integrable_exp_and_sum_exp_eq_integral η hβ hN h).1
  set q : ℝ := β * Fintype.card ι
  set d : ℝ := (finrank ℝ E : ℝ)
  set t : ι → ℝ := fun i => Real.tanh (β * ⟪η i, z₀⟫ + h i)
  set c : ℝ := ∑ i, Real.log (Real.cosh (β * ⟪η i, z₀⟫ + h i)) - q * ‖z₀‖ ^ 2 / 2 with hc
  have hs : 0 < q * a := mul_pos hq ha
  obtain ⟨hPi, hPm⟩ := integrable_and_integral_quartic_map_inv_sqrt_smul_stdGaussian hs
    (fun i => β • η i) (β • ∑ i, t i • η i - q • z₀) c (-(q * (1 - a) / 2))
    (fun i => (1 - t i ^ 2) / 2) (fun i => -(t i * (1 - t i ^ 2) / 3)) fun _ => -(1 / 12)
  -- the Taylor polynomial is below the exponent, and its mean is computed from the moments
  have key := exp_integral_le_mul_integral_exp_of_le_add_sq_norm hs z₀ hint hPi fun v => by
    have h1 := sum_log_cosh_taylor_le η β h z₀ v
    have h2 : ∑ i, (Real.log (Real.cosh (β * ⟪η i, z₀⟫ + h i)) + t i * (β * ⟪η i, v⟫) +
        (1 - t i ^ 2) * (β * ⟪η i, v⟫) ^ 2 / 2 - t i * (1 - t i ^ 2) * (β * ⟪η i, v⟫) ^ 3 / 3 -
        (β * ⟪η i, v⟫) ^ 4 / 12) = ∑ i, Real.log (Real.cosh (β * ⟪η i, z₀⟫ + h i)) +
        ∑ i, t i * (β * ⟪η i, v⟫) + ∑ i, (1 - t i ^ 2) / 2 * (β * ⟪η i, v⟫) ^ 2 +
        ∑ i, -(t i * (1 - t i ^ 2) / 3) * (β * ⟪η i, v⟫) ^ 3 +
        ∑ i, -(1 / 12) * (β * ⟪η i, v⟫) ^ 4 := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h2] at h1
    simp only [inner_smul_sum_smul_sub_smul, real_inner_smul_left, norm_add_sq_real z₀ v, hc]
    linarith
  have hmean : c - β ^ 4 * ∑ i, ‖η i‖ ^ 4 / (4 * (q * a) ^ 2) ≤ c +
      (∑ i, (1 - t i ^ 2) / 2 * ‖β • η i‖ ^ 2 + -(q * (1 - a) / 2) * d) / (q * a) +
        3 * (∑ i, -(1 / 12) * ‖β • η i‖ ^ 4) / (q * a) ^ 2 := by
    have e2 : ∑ i, (1 - t i ^ 2) / 2 * ‖β • η i‖ ^ 2 =
        β ^ 2 * (∑ i, (1 - t i ^ 2) * ‖η i‖ ^ 2) / 2 := by
      simp only [norm_smul, Real.norm_of_nonneg hβ.le, Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    have e4 : 3 * (∑ i, -(1 / 12) * ‖β • η i‖ ^ 4) / (q * a) ^ 2 =
        -(β ^ 4 * ∑ i, ‖η i‖ ^ 4 / (4 * (q * a) ^ 2)) := by
      simp only [norm_smul, Real.norm_of_nonneg hβ.le, Finset.mul_sum, Finset.sum_div,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e2, e4]
    linarith [div_nonneg (by linarith : 0 ≤ β ^ 2 * (∑ i, (1 - t i ^ 2) * ‖η i‖ ^ 2) / 2 +
      -(q * (1 - a) / 2) * d) hs.le]
  rw [hPm, show q * a / (2 * Real.pi) = a * (q / (2 * Real.pi)) by ring,
    Real.mul_rpow ha.le (by positivity), mul_assoc (a ^ _)] at key
  rw [Real.rpow_neg ha.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos ha _)]
  exact (Real.exp_le_exp.2 hmean).trans key

section Root

variable [DecidableEq ι]

/-- **The partition function as a Gaussian integral:** `2 ^ (-N) ∑ σ, w σ = (q / 2 π) ^ (d / 2)
∫ exp ψ`, from `integrable_exp_and_sum_exp_eq_integral`. -/
theorem inv_two_pow_mul_sum_exp_eq (η : ι → E) {β : ℝ} (hβ : 0 < β)
    (hN : 0 < Fintype.card ι) (h : ι → ℝ) :
    ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → ℤˣ, Real.exp (β * Fintype.card ι / 2 *
        ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • η i‖ ^ 2 +
        ∑ i, h i * ((σ i : ℤ) : ℝ)) =
      (β * Fintype.card ι / (2 * Real.pi)) ^ ((finrank ℝ E : ℝ) / 2) *
        ∫ z, Real.exp (∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h i)) -
          β * Fintype.card ι * ‖z‖ ^ 2 / 2) := by
  rw [(integrable_exp_and_sum_exp_eq_integral η hβ hN h).2]
  field_simp

/-- **Proposition 4.3.4 for the Hopfield model, (4.70).** Let `‖e‖ = 1`, `⟪η i, e⟫ = 1` and
`m = tanh (β m + h)`. With `b* = log cosh (β m + h) - β m² / 2` and
`θ = (m / N) ∑ i, (η i - e)`:
`exp (N b* + N β ‖θ‖² / 2) ≤ 2 ^ (-N) ∑ σ, w σ`. -/
theorem exp_add_le_inv_two_pow_mul_sum_exp_of_root (η : ι → E) {β : ℝ} (hβ : 0 < β)
    (hN : 0 < Fintype.card ι) {h m : ℝ} {e : E} (he : ‖e‖ = 1) (hηe : ∀ i, ⟪η i, e⟫ = 1)
    (hroot : Real.tanh (β * m + h) = m) :
    Real.exp (Fintype.card ι * (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2) +
        Fintype.card ι * β / 2 *
          ‖((Fintype.card ι : ℝ)⁻¹ * m) • ∑ i, (η i - e)‖ ^ 2) ≤
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → ℤˣ, Real.exp (β * Fintype.card ι / 2 *
        ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • η i‖ ^ 2 +
        ∑ i, h * ((σ i : ℤ) : ℝ)) := by
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  have key := exp_add_le_mul_integral_exp_of_tangent η hβ hN (fun _ => h) (m • e)
  rw [← inv_two_pow_mul_sum_exp_eq η hβ hN (fun _ => h)] at key
  have hin : ∀ i, ⟪η i, m • e⟫ = m := fun i => by rw [inner_smul_right, hηe i, mul_one]
  simp only [hin, hroot, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at key
  refine le_trans (le_of_eq ?_) key
  congr 1
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  have hg : β • ∑ i, m • η i - (β * N) • m • e = (β * N) • ((N⁻¹ * m) • ∑ i, (η i - e)) := by
    have h1 : β * N * (N⁻¹ * m) = β * m := by field_simp
    have h2 : β * N * (N⁻¹ * m * N) = β * N * m := by field_simp
    have hce : Fintype.card ι • e = N • e := by rw [hNdef, Nat.cast_smul_eq_nsmul]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Finset.smul_sum, hce,
      smul_sub, smul_smul, h1, h2]
  have hn : ‖m • e‖ ^ 2 = m ^ 2 := by simp [norm_smul, he]
  have hn1 : ‖β * N‖ = β * N := Real.norm_of_nonneg (by positivity)
  rw [hg, hn, norm_smul (β * N), hn1]
  field_simp

/-- **Proposition 4.3.3 for the Hopfield model, (4.59), with explicit constant.** Let `‖e‖ = 1`,
`⟪η i, e⟫ = 1`, `m = tanh (β m + h) > 0`, `h ≥ 0`, `β ≤ 2`, and put `d = dim E`,
`b* = log cosh (β m + h) - β m² / 2`. Let `a ≥ 1 - β (1 - m²)` with
`N (1 - a) d ≤ β (1 - m²) ∑ ‖η i‖²`. If `∑ ‖η i‖⁴ ≤ N d²` and `d ≤ N m⁴` (this is `α ≤ m⁴`), then
`a ^ (-d / 2) exp (N b* - 9 d / 4) ≤ 2 ^ (-N) ∑ σ, w σ`. For sign rows `a = 1 - β (1 - m²)` is
allowed; rows of smaller norm need a larger `a`. -/
theorem rpow_mul_exp_le_inv_two_pow_mul_sum_exp_of_root (η : ι → E) {β : ℝ} (hβ : 0 < β)
    (hβ2 : β ≤ 2) (hN : 0 < Fintype.card ι) {h m : ℝ} (hh : 0 ≤ h) (hm : 0 < m) {e : E}
    (he : ‖e‖ = 1) (hηe : ∀ i, ⟪η i, e⟫ = 1) (hroot : Real.tanh (β * m + h) = m)
    {a : ℝ} (ha : 1 - β * (1 - m ^ 2) ≤ a)
    (hrow2 : Fintype.card ι * (1 - a) * (finrank ℝ E : ℝ) ≤ β * (1 - m ^ 2) * ∑ i, ‖η i‖ ^ 2)
    (hrow4 : ∑ i, ‖η i‖ ^ 4 ≤ Fintype.card ι * (finrank ℝ E : ℝ) ^ 2)
    (hα : (finrank ℝ E : ℝ) ≤ Fintype.card ι * m ^ 4) :
    a ^ (-((finrank ℝ E : ℝ) / 2)) *
        Real.exp (Fintype.card ι * (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2) -
          9 / 4 * (finrank ℝ E : ℝ)) ≤
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → ℤˣ, Real.exp (β * Fintype.card ι / 2 *
        ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • η i‖ ^ 2 +
        ∑ i, h * ((σ i : ℤ) : ℝ)) := by
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  set d : ℝ := (finrank ℝ E : ℝ)
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have ha23 : 2 / 3 * m ^ 2 ≤ a :=
    (Real.two_thirds_mul_sq_le_one_sub_mul_one_sub_sq_of_root hβ hh hm hroot).trans ha
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha23
  have hin : ∀ i, ⟪η i, m • e⟫ = m := fun i => by rw [inner_smul_right, hηe i, mul_one]
  have key := rpow_mul_exp_sub_le_mul_integral_exp_of_gaussian_average η hβ hN (fun _ => h)
    (m • e) ha0 (by
      simp only [hin, hroot]
      rw [← Finset.mul_sum]
      linarith [mul_le_mul_of_nonneg_left hrow2 hβ.le])
  rw [← inv_two_pow_mul_sum_exp_eq η hβ hN (fun _ => h)] at key
  simp only [hin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
  have hn : ‖m • e‖ ^ 2 = m ^ 2 := by simp [norm_smul, he]
  rw [hn] at key
  -- the error term is at most `9 d / 4`
  have hm4 : m ^ 4 ≤ 9 / 4 * a ^ 2 := by
    have h1 : m ^ 2 ≤ 3 / 2 * a := by linarith
    calc m ^ 4 = (m ^ 2) ^ 2 := by ring
      _ ≤ (3 / 2 * a) ^ 2 := pow_le_pow_left₀ (sq_nonneg m) h1 2
      _ = 9 / 4 * a ^ 2 := by ring
  have hbd : β ^ 2 * d ≤ 9 * N * a ^ 2 := by
    have : β ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ hβ.le hβ2 2
    linarith [mul_le_mul_of_nonneg_right this hd0,
      mul_le_mul_of_nonneg_left hm4 (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]
  have herr : β ^ 4 * ∑ i, ‖η i‖ ^ 4 / (4 * (β * N * a) ^ 2) ≤ 9 / 4 * d := by
    rw [← Finset.sum_div, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    calc β ^ 4 * ∑ i, ‖η i‖ ^ 4 ≤ β ^ 4 * (N * d ^ 2) :=
          mul_le_mul_of_nonneg_left hrow4 (by positivity)
      _ = β ^ 2 * d * (β ^ 2 * N * d) := by ring
      _ ≤ 9 * N * a ^ 2 * (β ^ 2 * N * d) :=
          mul_le_mul_of_nonneg_right hbd (by positivity)
      _ = 9 / 4 * d * (4 * (β * N * a) ^ 2) := by ring
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
    (Real.rpow_nonneg ha0.le _)) key
  linarith

end Root

/-- **The partition lower bound (4.71) with a universal constant.** There is `L > 0` such that
for all `β > 0`, `h ≥ 0`, positive roots `m = tanh (β m + h)`, and rows and `a ≥ 1 - β (1 - m²)`
as in `rpow_mul_exp_le_inv_two_pow_mul_sum_exp_of_root` (with `d ≤ N m⁴`),
`(L a) ^ (-d / 2) exp (N b*) ≤ 2 ^ (-N) ∑ σ, w σ`. For `β ≤ 2` this is
(4.59); for `β ≥ 2` it follows from (4.70) since `a` is bounded below. -/
theorem exists_const_rpow_mul_exp_le_inv_two_pow_mul_sum_exp :
    ∃ L : ℝ, 0 < L ∧ ∀ {ι : Type u} {E : Type v} [Fintype ι] [DecidableEq ι]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (η : ι → E) {β : ℝ}, 0 < β → 0 < Fintype.card ι →
      ∀ {h m : ℝ}, 0 ≤ h → 0 < m → ∀ {e : E}, ‖e‖ = 1 → (∀ i, ⟪η i, e⟫ = 1) →
      Real.tanh (β * m + h) = m →
      ∀ {a : ℝ}, 1 - β * (1 - m ^ 2) ≤ a →
      Fintype.card ι * (1 - a) * (finrank ℝ E : ℝ) ≤ β * (1 - m ^ 2) * ∑ i, ‖η i‖ ^ 2 →
      ∑ i, ‖η i‖ ^ 4 ≤ Fintype.card ι * (finrank ℝ E : ℝ) ^ 2 →
      (finrank ℝ E : ℝ) ≤ Fintype.card ι * m ^ 4 →
      (L * a) ^ (-((finrank ℝ E : ℝ) / 2)) *
          Real.exp (Fintype.card ι * (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2)) ≤
        ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → ℤˣ, Real.exp (β * Fintype.card ι / 2 *
          ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • η i‖ ^ 2 +
          ∑ i, h * ((σ i : ℤ) : ℝ)) := by
  obtain ⟨m₂, hm₂, -, hroot₂⟩ := Real.exists_pos_tanh_mul_add_eq_self (β := (2 : ℝ)) (h := (0 : ℝ))
    (Or.inr ⟨rfl, by norm_num⟩)
  refine ⟨max (Real.exp (9 / 2)) (3 / (2 * m₂ ^ 2)), by positivity, ?_⟩
  intro ι E _ _ _ _ _ _ _ η β hβ hN h m hh hm e he hηe hroot a ha hrow2 hrow4 hα
  have ha23 : 2 / 3 * m ^ 2 ≤ a :=
    (Real.two_thirds_mul_sq_le_one_sub_mul_one_sub_sq_of_root hβ hh hm hroot).trans ha
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha23
  set L : ℝ := max (Real.exp (9 / 2)) (3 / (2 * m₂ ^ 2)) with hL
  have hL0 : 0 < L := by positivity
  have hd0 : (0 : ℝ) ≤ (finrank ℝ E : ℝ) := Nat.cast_nonneg _
  rcases le_total β 2 with hβ2 | hβ2
  · -- `β ≤ 2`: (4.59)
    refine le_trans ?_ (rpow_mul_exp_le_inv_two_pow_mul_sum_exp_of_root η hβ hβ2 hN hh hm he hηe
      hroot ha hrow2 hrow4 hα)
    have hlogL : 9 / 2 ≤ Real.log L := (Real.le_log_iff_exp_le hL0).2 (le_max_left _ _)
    have hLp : L ^ (-((finrank ℝ E : ℝ) / 2)) ≤ Real.exp (-(9 / 4 * (finrank ℝ E : ℝ))) := by
      rw [Real.rpow_def_of_pos hL0]
      refine Real.exp_le_exp.2 ?_
      linarith [mul_le_mul_of_nonneg_right hlogL hd0]
    set X : ℝ := Fintype.card ι * (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2) with hX
    calc (L * a) ^ (-((finrank ℝ E : ℝ) / 2)) * Real.exp X
        = L ^ (-((finrank ℝ E : ℝ) / 2)) * (a ^ (-((finrank ℝ E : ℝ) / 2)) * Real.exp X) := by
          rw [Real.mul_rpow hL0.le ha0.le, mul_assoc]
      _ ≤ Real.exp (-(9 / 4 * (finrank ℝ E : ℝ))) *
          (a ^ (-((finrank ℝ E : ℝ) / 2)) * Real.exp X) :=
          mul_le_mul_of_nonneg_right hLp (mul_nonneg (Real.rpow_nonneg ha0.le _)
            (Real.exp_pos _).le)
      _ = a ^ (-((finrank ℝ E : ℝ) / 2)) * Real.exp (X - 9 / 4 * (finrank ℝ E : ℝ)) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring
  · -- `β ≥ 2`: (4.70) and `L a ≥ 1`
    have hm₂m : m₂ ≤ m := Real.le_of_tanh_root_of_le hβ2 le_rfl hh hm hroot₂ hroot
    have hLa : 1 ≤ L * a := by
      have h1 : 3 / (2 * m₂ ^ 2) ≤ L := le_max_right _ _
      have h2 : 2 / 3 * m₂ ^ 2 ≤ a := by
        linarith [pow_le_pow_left₀ hm₂.le hm₂m 2]
      calc (1 : ℝ) = 3 / (2 * m₂ ^ 2) * (2 / 3 * m₂ ^ 2) := by field_simp
        _ ≤ L * a := mul_le_mul h1 h2 (by positivity) hL0.le
    have hp : (L * a) ^ (-((finrank ℝ E : ℝ) / 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hLa (by linarith)
    refine le_trans ?_ (exp_add_le_inv_two_pow_mul_sum_exp_of_root η hβ hN he hηe hroot)
    calc (L * a) ^ (-((finrank ℝ E : ℝ) / 2)) *
          Real.exp (Fintype.card ι * (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2))
        ≤ 1 * Real.exp (Fintype.card ι * (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
      _ ≤ _ := by
          rw [one_mul]
          refine Real.exp_le_exp.2 ?_
          have : 0 ≤ (Fintype.card ι : ℝ) * β / 2 *
              ‖((Fintype.card ι : ℝ)⁻¹ * m) • ∑ i, (η i - e)‖ ^ 2 := by positivity
          linarith

end SpinGlasses
