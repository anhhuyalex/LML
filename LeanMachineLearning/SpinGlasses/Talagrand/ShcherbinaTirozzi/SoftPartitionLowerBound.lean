/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
import LeanMachineLearning.ForMathlib.Analysis.Convex.SmoothCutoff
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.MillsRatio
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ScaledStdGaussianTail
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.ExternalFieldShift
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.FreeEnergyConcentration
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintStability
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.SoftConstraintTypicalDisorder

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.FreeEnergyLimit

/-!
# Slightly violated constraints have the replica-symmetric volume

Let `σ = b (x + b h g₀)` with `b = 1 / √(2 κ)` and a standard Gaussian vector `x`, as in the
Shcherbina-Tirozzi model with the external field written as a shift. This file shows that, with
probability at least one half over the disorder, the points `x` that violate the constraints
`τ ≤ N^{-1/2} ⟪g k, σ⟫` by at most `η N` in the sum of the squares have at least the Gaussian
measure `exp (N (F - ε))`, where `F` is the replica-symmetric value of the hard constraints.

The proof uses the free energy of a steep smooth penalty, which is close to `F`, and the bound for
the violations under its Gibbs measure.

## Main results

* `SpinGlasses.exists_neg_le_shcherbinaTirozziHardFunctional`: the replica-symmetric value is
  bounded below on compact sets of the parameters.
* `SpinGlasses.exists_measurableSet_exp_le_stdGaussian_real_sum_violation_sq_le`: the lower bound.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Springer, 2011, Section 8.3.
-/

public section

open MeasureTheory ProbabilityTheory Set Module
open scoped Real ContDiff RealInnerProductSpace

namespace SpinGlasses

/-- Notation for Euclidean space. -/
local notation "ℝ^" n:arg => EuclideanSpace ℝ (Fin n)

/-- The mean of `(1 + |z|) ^ 2` for a standard Gaussian variable. -/
private theorem integrable_and_integral_one_add_abs_sq_le :
    Integrable (fun z : ℝ => (1 + |z|) ^ 2) (gaussianReal 0 1) ∧
      ∫ z, (1 + |z|) ^ 2 ∂gaussianReal 0 1 ≤ 4 := by
  have hi : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hle (z : ℝ) : (1 + |z|) ^ 2 ≤ 2 + 2 * z ^ 2 := by
    linarith only [sq_nonneg (1 - |z|), sq_abs z]
  have hi2 : Integrable (fun z : ℝ => 2 + 2 * z ^ 2) (gaussianReal 0 1) :=
    (integrable_const _).add (hi.const_mul 2)
  refine ⟨hi2.mono' (by fun_prop) (ae_of_all _ fun z => ?_), ?_⟩
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hle z
  · have h2 : ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 := by
      have := variance_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_eq_integral aemeasurable_id] at this
      simpa using this
    refine (integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _) hi2
      (ae_of_all _ hle)).trans_eq ?_
    rw [integral_add (integrable_const _) (hi.const_mul 2), integral_const, probReal_univ,
      one_smul, integral_const_mul, h2]
    norm_num

/-- The mean of the logarithm of the Gaussian tail in the replica-symmetric functional is bounded
when `q` and `(ρ - q)⁻¹` are bounded. -/
private theorem exists_abs_integral_log_tail_le : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ {τ C₁ q ρ : ℝ}, 0 ≤ τ →
    0 < C₁ → 0 ≤ q → q < ρ → q ≤ C₁ → (ρ - q)⁻¹ ≤ C₁ →
    |∫ z, Real.log ((gaussianReal 0 1).real (Ici ((τ - √q * z) / √(ρ - q)))) ∂gaussianReal 0 1| ≤
      C₂ * (1 + τ * √C₁ + C₁) ^ 2 * 4 := by
  obtain ⟨C₂, hC₂, hlog⟩ := exists_abs_log_measureReal_gaussianReal_Ici_le
  refine ⟨C₂, hC₂, fun {τ C₁ q ρ} hτ hC₁0 hq hqρ hqC hdC => ?_⟩
  have hd : 0 < ρ - q := sub_pos.2 hqρ
  set L : ℝ := 1 + τ * √C₁ + C₁ with hL
  have hv (z : ℝ) : 1 + |(τ - √q * z) / √(ρ - q)| ≤ L * (1 + |z|) := by
    have h1 : (√(ρ - q))⁻¹ ≤ √C₁ := by
      rw [← Real.sqrt_inv]; exact Real.sqrt_le_sqrt hdC
    have h2 : |τ - √q * z| ≤ τ + √C₁ * |z| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg hτ, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      gcongr
    rw [abs_div, abs_of_pos (Real.sqrt_pos.2 hd), div_eq_mul_inv]
    have h3 := mul_le_mul h2 h1 (by positivity) (by positivity)
    have h4 : √C₁ * √C₁ = C₁ := Real.mul_self_sqrt hC₁0.le
    have h5 : (τ + √C₁ * |z|) * √C₁ = τ * √C₁ + C₁ * |z| := by rw [add_mul, mul_right_comm, h4]
    have h6 : 0 ≤ (1 + τ * √C₁) * |z| := by positivity
    rw [hL]
    linarith only [h3, h5, h6, hC₁0, abs_nonneg z]
  obtain ⟨hi, hi4⟩ := integrable_and_integral_one_add_abs_sq_le
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.const_mul (C₂ * L ^ 2)) (ae_of_all _ fun z =>
    ?_)).trans ?_
  · refine (Real.norm_eq_abs _).trans_le ((hlog _).trans ?_)
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hv z) 2) hC₂
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hi4 (by positivity)

/-- **The replica-symmetric value of the hard constraints is bounded below** on compact sets of the
parameters with load less than two. -/
theorem exists_neg_le_shcherbinaTirozziHardFunctional (κ₀ κ₁ α₀ h₀ τ : ℝ)
    (hκ₀ : 0 < κ₀) (hα₀ : α₀ < 2) (hτ : 0 ≤ τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α κ h q₀ ρ₀ : ℝ), 0 ≤ α → α ≤ α₀ → κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ →
      0 ≤ q₀ → q₀ < ρ₀ →
      HasDerivWithinAt (fun q => shcherbinaTirozziHardFunctional α κ h τ q ρ₀) 0 (Ici 0) q₀ →
      HasDerivAt (fun ρ => shcherbinaTirozziHardFunctional α κ h τ q₀ ρ) 0 ρ₀ →
      -C ≤ shcherbinaTirozziHardFunctional α κ h τ q₀ ρ₀ + (1 + Real.log (2 * κ)) / 2 := by
  obtain ⟨C₁, hC₁⟩ := exists_bound_of_shcherbinaTirozziHardFunctional_critical κ₀ κ₁ α₀ h₀ τ hκ₀
    hα₀ hτ
  obtain ⟨C₂, hC₂, hlogI⟩ := exists_abs_integral_log_tail_le
  set L : ℝ := 1 + τ * √C₁ + C₁ with hL
  refine ⟨|2 * (C₂ * L ^ 2 * 4) + C₁ / 2 + |κ₁| * |C₁| + |Real.log (2 * κ₀)| / 2|, abs_nonneg _,
    fun α κ h q ρ hα hα' hκ hκ' hh hq hqρ hcq hcρ => ?_⟩
  obtain ⟨hqC, hρC, hdC⟩ := hC₁ α κ h q ρ hα hα' hκ hκ' hh hq hqρ hcq hcρ
  have hd : 0 < ρ - q := sub_pos.2 hqρ
  have hC₁0 : 0 < C₁ := (inv_pos.2 hd).trans_le hdC
  have hint := hlogI hτ hC₁0 hq hqρ hqC hdC
  rw [shcherbinaTirozziHardFunctional_def]
  set I := ∫ z, Real.log ((gaussianReal 0 1).real (Ici ((τ - √q * z) / √(ρ - q))))
      ∂gaussianReal 0 1
  have h1 : -(2 * (C₂ * L ^ 2 * 4)) ≤ α * I := by
    have h2 := mul_le_mul (hα'.trans hα₀.le) hint (abs_nonneg I) zero_le_two
    rw [← abs_of_nonneg hα, ← abs_mul] at h2
    linarith only [h2, neg_abs_le (α * I)]
  have h2 : 0 ≤ q / (2 * (ρ - q)) := by positivity
  have h3 : -C₁ ≤ Real.log (ρ - q) := by
    have := (Real.log_le_sub_one_of_pos (inv_pos.2 hd)).trans (sub_le_self _ zero_le_one)
    rw [Real.log_inv] at this
    linarith only [this, hdC]
  have h4 : κ * ρ ≤ |κ₁| * |C₁| := mul_le_mul (hκ'.trans (le_abs_self _))
    (hρC.trans (le_abs_self _)) (hq.trans hqρ.le) (abs_nonneg _)
  have h5 : 0 ≤ h ^ 2 * (ρ - q) / 2 := by positivity
  have h6 : Real.log (2 * κ₀) ≤ Real.log (2 * κ) :=
    Real.log_le_log (by positivity) (by linarith only [hκ])
  linarith only [h1, h2, h3, h4, h5, h6, neg_abs_le (Real.log (2 * κ₀)),
    le_abs_self (2 * (C₂ * L ^ 2 * 4) + C₁ / 2 + |κ₁| * |C₁| + |Real.log (2 * κ₀)| / 2)]

/-- The Gaussian measure of the points with `r N ≤ ‖x‖²`, for `r ≥ 4`. -/
private theorem stdGaussian_real_le_norm_sq_le (N : ℕ) {r : ℝ} (hr : 4 ≤ r) :
    (stdGaussian (ℝ^N)).real {x | r * N ≤ ‖x‖ ^ 2} ≤ Real.exp (-(r * N / 8)) := by
  have hr0 : 0 ≤ r * N := mul_nonneg (by linarith only [hr]) N.cast_nonneg
  have h := measureReal_scaled_stdGaussian_norm_ge_le_exp (E := ℝ^N) one_pos
    (Real.sqrt_nonneg (r * N)) (by
      rw [finrank_euclideanSpace_fin, Real.sq_sqrt hr0]
      linarith only [mul_le_mul_of_nonneg_right hr N.cast_nonneg])
  simp only [Real.sqrt_one, inv_one, one_smul, Measure.map_id', Real.sq_sqrt hr0, one_mul] at h
  refine (measureReal_mono fun x hx => ?_).trans h
  exact Real.sqrt_le_iff.2 ⟨norm_nonneg _, hx⟩

/-- A concave penalty that vanishes above `τ` and is at most `log δ` at `τ - δ` grows at least
linearly below `τ - δ`. -/
private theorem sub_le_sub_div_neg_log_mul {u : ℝ → ℝ} (hu : ConcaveOn ℝ univ u) {τ δ : ℝ}
    (hu0 : ∀ y, u y ≤ 0) (huτ : u τ = 0) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hcut : Real.exp (u (τ - δ)) ≤ δ) (y : ℝ) :
    τ - y ≤ δ - δ / -Real.log δ * u y := by
  have hlog : 0 < -Real.log δ := neg_pos.2 (Real.log_neg hδ hδ1)
  have hcut' : u (τ - δ) ≤ Real.log δ := (Real.le_log_iff_exp_le hδ).2 hcut
  rcases le_or_gt (τ - δ) y with hy | hy
  · have := mul_nonneg (div_pos hδ hlog).le (neg_nonneg.2 (hu0 y))
    linarith only [hy, this]
  · have hd : 0 < τ - y := by linarith only [hy, hδ]
    have h1 := hu.2 (mem_univ y) (mem_univ τ) (div_pos hδ hd).le
      (sub_nonneg.2 ((div_le_one hd).2 (by linarith only [hy]))) (add_sub_cancel _ _)
    have h2 : (δ / (τ - y)) • y + (1 - δ / (τ - y)) • τ = τ - δ := by
      simp only [smul_eq_mul]; field_simp; ring
    rw [h2, huτ, smul_zero, add_zero, smul_eq_mul] at h1
    have h3 : δ * u y ≤ (τ - y) * Real.log δ := by
      have := mul_le_mul_of_nonneg_left (h1.trans hcut') hd.le
      rwa [← mul_assoc, mul_div_cancel₀ _ hd.ne'] at this
    have h4 : τ - y ≤ δ / -Real.log δ * -u y := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog]
      linarith only [h3]
    linarith only [h4, hδ]

/-- An exponentially small quantity is at most `r` as soon as `K ^ 2 ≤ r n`. -/
private theorem mul_exp_neg_div_le_of_sq_le {K n r : ℝ} (hK : 0 < K) (hn : 0 < n)
    (h : K ^ 2 ≤ r * n) : K * Real.exp (-n / K) ≤ r := by
  have h1 : Real.exp (-n / K) ≤ K / n := by
    rw [neg_div, Real.exp_neg, ← inv_div n K]
    exact inv_anti₀ (by positivity) ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp _))
  refine (mul_le_mul_of_nonneg_left h1 hK.le).trans ?_
  rw [mul_div_assoc', div_le_iff₀ hn]
  linarith only [h]

/-- The law of the disorder. -/
local notation "law[" N ", " M "]" =>
  Measure.prod (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1)
    (Measure.pi fun _ : Fin N => gaussianReal 0 1)

/-- The configuration `b (x + b h g₀)`. -/
local notation "conf[" κ ", " h ", " g₀ ", " x "]" =>
  (Real.sqrt (2 * κ))⁻¹ • (x + ((Real.sqrt (2 * κ))⁻¹ * h) • WithLp.toLp 2 g₀)

/-- The free energy of the potential in terms of the Gaussian probability measure. -/
private theorem log_integral_exp_neg_shcherbinaTirozziHamiltonian_eq {N M : ℕ} {κ h : ℝ}
    (hκ : 0 < κ) {u : ℝ → ℝ} (hu : Measurable u) (hu0 : ∀ y, u y ≤ 0)
    (d : (Fin M → Fin N → ℝ) × (Fin N → ℝ)) :
    Real.log (∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ h (fun _ => u) d.1 d.2 σ)) =
      (N : ℝ) / 2 * Real.log (π / κ) + (h ^ 2 * ‖WithLp.toLp 2 d.2‖ ^ 2 / (4 * κ) +
        Real.log (∫ x : ℝ^N, Real.exp (∑ k, u ((Real.sqrt N)⁻¹ * ⟪WithLp.toLp 2 (d.1 k),
          conf[κ, h, d.2, x]⟫)) ∂stdGaussian (ℝ^N))) := by
  have hZ := integral_exp_pos
    (integrable_exp_neg_shcherbinaTirozziHamiltonian (h := h) hκ (fun _ => hu)
      (fun _ => hu0) d.1 d.2)
  rw [integral_exp_neg_shcherbinaTirozziHamiltonian_eq_shift hκ] at hZ ⊢
  have h1 : 0 < (π / κ) ^ ((N : ℝ) / 2) := by positivity
  have h2 := pos_of_mul_pos_right hZ h1.le
  have h3 := pos_of_mul_pos_right h2 (Real.exp_pos _).le
  rw [Real.log_mul h1.ne' h2.ne', Real.log_mul (Real.exp_pos _).ne' h3.ne', Real.log_exp,
    Real.log_rpow (by positivity)]

/-- **A steep smooth penalty.** For all `δ, d₀ > 0` there is a smooth concave penalty `u ≤ 0` with
bounded derivatives that vanishes on `[τ, ∞)`, satisfies `exp (u (τ - δ)) ≤ δ`, and has
`τ - y ≤ d - e u(y)` for all `y`, where `0 ≤ d, e ≤ d₀`. -/
private theorem exists_steep_penalty (τ : ℝ) {δ d₀ : ℝ} (hδ : 0 < δ) (hd₀ : 0 < d₀) :
    ∃ (u : ℝ → ℝ) (d e D : ℝ), ConcaveOn ℝ univ u ∧ Monotone u ∧ (∀ y, u y ≤ 0) ∧
      (0 ≤ d ∧ d ≤ d₀ ∧ 0 ≤ e ∧ e ≤ d₀ ∧ ∀ y, τ - y ≤ d - e * u y) ∧ ContDiff ℝ ∞ u ∧
      (∀ x, τ ≤ x → u x = 0) ∧ Real.exp (u (τ - δ)) ≤ δ ∧
      ∀ j, 1 ≤ j → j ≤ 4 → ∀ x, |iteratedDeriv j u x| ≤ D := by
  set δ' : ℝ := min δ (min d₀ (Real.exp (-1))) with hδ'
  have hδ0 : 0 < δ' := by positivity
  have hδe : δ' ≤ Real.exp (-1) := (min_le_right _ _).trans (min_le_right _ _)
  have hδd : δ' ≤ d₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ1 : δ' < 1 := hδe.trans_lt (Real.exp_lt_one_iff.2 (by norm_num))
  have hlogδ : 1 ≤ -Real.log δ' := by
    have := Real.log_le_log hδ0 hδe
    rw [Real.log_exp] at this
    linarith only [this]
  obtain ⟨u, D, hs, hconc, hu0, huτ, hlow, -, hD⟩ :=
    exists_contDiff_concaveOn_nonpos_eq_zero_of_ge τ hδ0 4
  have hum : Monotone u := hconc.monotone_of_forall_ge_eq huτ
  have hlow' : Real.exp (u (τ - δ)) ≤ δ := (Real.exp_le_exp.2 (hum (sub_le_sub_left
    (min_le_left _ _) τ))).trans (hlow.trans (min_le_left _ _))
  exact ⟨u, δ', δ' / -Real.log δ', D, hconc, hum, hu0, ⟨hδ0.le, hδd, by positivity,
    (div_le_self hδ0.le hlogδ).trans hδd,
    sub_le_sub_div_neg_log_mul hconc hu0 (huτ τ le_rfl) hδ0 hδ1 hlow⟩, hs, huτ, hlow', hD⟩

/-- The passage from the free energy for Lebesgue measure to the one for the Gaussian probability
measure. Here `E / n` is the mean free energy. -/
private theorem mul_le_of_abs_sub_le_of_lt {κ n F E X ε : ℝ} (hκ : 0 < κ) (hn : 0 < n)
    (h₁ : |n⁻¹ * E - (F + Real.log (2 * Real.exp 1 * π) / 2)| ≤ ε / 2)
    (h₂ : -(ε / 2) < n⁻¹ * (n / 2 * Real.log (π / κ) + X) - n⁻¹ * E) :
    n * (F + (1 + Real.log (2 * κ)) / 2 - ε) ≤ X := by
  have h3 := (abs_le.1 h₁).1
  rw [Real.log_mul (by positivity) Real.pi_ne_zero, Real.log_mul two_ne_zero
    (Real.exp_pos 1).ne', Real.log_exp] at h3
  have h4 (L : ℝ) : n⁻¹ * (n / 2 * L + X) = L / 2 + n⁻¹ * X := by field_simp
  rw [h4, Real.log_div Real.pi_ne_zero hκ.ne'] at h₂
  rw [Real.log_mul two_ne_zero hκ.ne', ← le_inv_mul_iff₀ hn]
  linarith only [h₂, h3]

/-- **A steep penalty with the replica-symmetric free energy.** For every `d₀ > 0` there is a
concave penalty with `τ - y ≤ d - e u(y)`, `d, e ≤ d₀`, whose partition function is at least
`exp (N (F - ε))` with probability at least `7 / 8`, for all large `N`. -/
private theorem exists_penalty_measurableSet_le_log {κ₀ κ₁ α₀ h₀ τ ε d₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hα₀ : α₀ < 2) (hτ : 0 ≤ τ) (hε : 0 < ε) (hd₀ : 0 < d₀) :
    ∃ (u : ℝ → ℝ) (d e : ℝ), ConcaveOn ℝ univ u ∧ Monotone u ∧ (∀ y, u y ≤ 0) ∧ 0 ≤ d ∧ d ≤ d₀ ∧
      0 ≤ e ∧ e ≤ d₀ ∧ (∀ y, τ - y ≤ d - e * u y) ∧
      ∃ N₀ : ℕ, ∀ (N M : ℕ) (κ h q₀ ρ₀ : ℝ), N₀ ≤ N → κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ →
      (M : ℝ) ≤ α₀ * N → 0 ≤ q₀ → q₀ < ρ₀ →
      HasDerivWithinAt (fun q => shcherbinaTirozziHardFunctional (M / N) κ h τ q ρ₀) 0
        (Ici 0) q₀ →
      HasDerivAt (fun ρ => shcherbinaTirozziHardFunctional (M / N) κ h τ q₀ ρ) 0 ρ₀ →
      ∃ A : Set ((Fin M → Fin N → ℝ) × (Fin N → ℝ)), MeasurableSet A ∧
        law[N, M].real Aᶜ ≤ 1 / 8 ∧ ∀ d ∈ A,
        N * (shcherbinaTirozziHardFunctional (M / N) κ h τ q₀ ρ₀ + (1 + Real.log (2 * κ)) / 2 -
          ε) ≤ h ^ 2 * ‖WithLp.toLp 2 d.2‖ ^ 2 / (4 * κ) + Real.log (∫ x : ℝ^N, Real.exp (∑ k,
            u ((Real.sqrt N)⁻¹ * ⟪WithLp.toLp 2 (d.1 k), conf[κ, h, d.2, x]⟫))
              ∂stdGaussian (ℝ^N)) := by
  obtain ⟨δ, hδ, hlim⟩ := exists_abs_shcherbinaTirozzi_freeEnergy_sub_hard_le_of_large
    (κ₁ := κ₁) (h₀ := h₀) hκ₀ hα₀ hτ (half_pos hε)
  obtain ⟨u, d, e, D, hconc, hum, hu0, ⟨hd, hd', he, he', hpen⟩, hs, huτ, hlow', hD⟩ :=
    exists_steep_penalty τ hδ hd₀
  refine ⟨u, d, e, hconc, hum, hu0, hd, hd', he, he', hpen, ?_⟩
  have hdiff (k : ℕ) (hk : k < 4) : Differentiable ℝ (iteratedDeriv k u) :=
    (contDiff_infty.1 hs 4).differentiable_iteratedDeriv k (by exact_mod_cast hk)
  have hud : Differentiable ℝ u := by simpa only [iteratedDeriv_zero] using hdiff 0 (by norm_num)
  have hD1 : ∀ x, |deriv u x| ≤ D := by
    simpa only [iteratedDeriv_one] using hD 1 le_rfl (by norm_num)
  obtain ⟨D', hDD', hgrow⟩ := exists_ge_neg_mul_one_add_abs_of_abs_deriv_le hud hD1
  obtain ⟨N₀, hN₀⟩ := hlim hconc huτ hlow' hdiff hD
  obtain ⟨K, hK, hconcen⟩ :=
    exists_measureReal_abs_shcherbinaTirozzi_freeEnergy_sub_integral_ge_le κ₀ κ₁ h₀ D' hκ₀
      (half_pos hε)
  refine ⟨max (N₀ + 1) ⌈8 * K ^ 2⌉₊, fun N M κ h q₀ ρ₀ hN hκ hκ' hh hM hq₀ hqρ hcq hcρ => ?_⟩
  have hκ0 : 0 < κ := hκ₀.trans_le hκ
  have hN1 := (le_max_left _ _).trans hN
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hn0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hmean := (hN₀ n M κ h q₀ ρ₀ (by omega) (by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hM) hκ hκ' hh hq₀ hqρ (by exact_mod_cast hcq) (by exact_mod_cast hcρ)).2
  have hbound := hconcen (n + 1) M κ h (fun _ => u) hκ hκ' hh (le_ten_mul_of_le_mul hα₀ hM)
    (by omega) (fun _ => hu0) (fun _ => hgrow) (fun _ => hud) (fun _ x => (hD1 x).trans hDD') _ rfl
  set m := ∫ e, (((n + 1 : ℕ) : ℝ))⁻¹ * Real.log (∫ σ, Real.exp
    (-shcherbinaTirozziHamiltonian κ h (fun _ => u) e.1 e.2 σ)) ∂law[n + 1, M] with hm
  have hfm : Measurable fun d : (Fin M → Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) =>
      ((n + 1 : ℕ) : ℝ)⁻¹ * Real.log (∫ σ, Real.exp
        (-shcherbinaTirozziHamiltonian κ h (fun _ => u) d.1 d.2 σ)) :=
    ((measurable_shcherbinaTirozziHamiltonian κ h
      (fun _ => hum.measurable)).neg.exp.stronglyMeasurable
      |>.integral_prod_right).measurable.log.const_mul _
  refine ⟨{d | |((n + 1 : ℕ) : ℝ)⁻¹ * Real.log (∫ σ, Real.exp
      (-shcherbinaTirozziHamiltonian κ h (fun _ => u) d.1 d.2 σ)) - m| < ε / 2},
    measurableSet_lt (continuous_abs.measurable.comp (hfm.sub_const m)) measurable_const, ?_,
    fun d hd => ?_⟩
  · refine (measureReal_mono fun d hd => (by
      simpa only [mem_compl_iff, mem_ofPred_eq, not_lt] using hd)).trans (hbound.trans
      (mul_exp_neg_div_le_of_sq_le hK hn0 ?_))
    have := (Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_right _ _).trans hN))
    linarith only [this]
  · have h1 := (abs_lt.1 hd.out).1
    rw [log_integral_exp_neg_shcherbinaTirozziHamiltonian_eq hκ0 hum.measurable hu0,
      hm, integral_const_mul] at h1
    push_cast at h1 hn0 ⊢
    exact mul_le_of_abs_sub_le_of_lt hκ0 hn0 hmean h1

/-- A set that carries half of a partition function `Z ≥ exp (-C N)` still carries a quarter of it
inside the ball of squared radius `8 (C + 2) N`. -/
private theorem quarter_mul_le_real_inter_ball {N : ℕ} (hN : 0 < N) {C Z : ℝ} (hC : 0 ≤ C)
    (hZ : Real.exp (-(C * N)) ≤ Z) {p : ℝ^N → Prop}
    (h : 1 / 2 * Z ≤ (stdGaussian (ℝ^N)).real {x | p x}) :
    1 / 4 * Z ≤ (stdGaussian (ℝ^N)).real {x | p x ∧ ‖x‖ ^ 2 ≤ 8 * (C + 2) * N} := by
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hcover : {x : ℝ^N | p x} ⊆ {x | p x ∧ ‖x‖ ^ 2 ≤ 8 * (C + 2) * N} ∪
      {x | 8 * (C + 2) * N ≤ ‖x‖ ^ 2} := fun x hx =>
    (le_total (‖x‖ ^ 2) (8 * (C + 2) * N)).imp (fun h => ⟨hx, h⟩) id
  have h2 := (measureReal_mono (μ := stdGaussian (ℝ^N)) hcover).trans (measureReal_union_le _ _)
  have h3 := stdGaussian_real_le_norm_sq_le N (r := 8 * (C + 2)) (by linarith only [hC])
  have h4 : Real.exp (-(8 * (C + 2) * N / 8)) ≤ 1 / 4 * Z := by
    have h5 : Real.exp (-(8 * (C + 2) * N / 8)) = Real.exp (-(2 * N)) * Real.exp (-(C * N)) := by
      rw [← Real.exp_add]; ring_nf
    have h6 : Real.exp (-(2 * N)) ≤ 1 / 4 := by
      rw [Real.exp_neg, one_div]
      refine inv_anti₀ (by norm_num) ?_
      have h7 := pow_le_pow_left₀ zero_le_two ((by norm_num : (2 : ℝ) = 1 + 1).trans_le
        (Real.add_one_le_exp (1 : ℝ))) 2
      rw [← Real.exp_natCast_mul] at h7
      refine le_trans ?_ (h7.trans (Real.exp_le_exp.2 ?_))
      · norm_num
      · push_cast; linarith only [h1]
    rw [h5]
    exact mul_le_mul h6 hZ (Real.exp_pos _).le (by norm_num)
  linarith only [h, h2, h3, h4]

/-- The coordinates of the disorder as vectors of Euclidean space, with a rescaled field. -/
private theorem measurePreserving_toLp_prod_smul (N M : ℕ) (a : ℝ) :
    MeasurePreserving (fun d : (Fin M → Fin N → ℝ) × (Fin N → ℝ) =>
        ((fun k => WithLp.toLp 2 (d.1 k), a • WithLp.toLp 2 d.2) : (Fin M → ℝ^N) × ℝ^N))
      law[N, M] ((Measure.pi fun _ : Fin M => stdGaussian (ℝ^N)).prod
        ((stdGaussian (ℝ^N)).map fun x => a • x)) := by
  have h1 : MeasurePreserving (WithLp.toLp 2 : (Fin N → ℝ) → ℝ^N)
      (Measure.pi fun _ : Fin N => gaussianReal 0 1) (stdGaussian (ℝ^N)) :=
    ⟨WithLp.measurable_toLp 2 _, map_pi_eq_stdGaussian⟩
  have h2 : MeasurePreserving (fun x : ℝ^N => a • x) (stdGaussian (ℝ^N))
      ((stdGaussian (ℝ^N)).map fun x => a • x) := ⟨by fun_prop, rfl⟩
  exact (measurePreserving_pi (fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1)
    (fun _ => stdGaussian (ℝ^N)) (f := fun _ => WithLp.toLp 2) fun _ => h1).prod (h2.comp h1)

/-- The external field is rarely larger than twice its typical length. -/
private theorem measureReal_not_norm_sq_le (N M : ℕ) (hN : 14 ≤ N) :
    law[N, M].real {d | ‖(WithLp.toLp 2 d.2 : ℝ^N)‖ ^ 2 ≤ 4 * N}ᶜ ≤ 1 / 8 := by
  have hmp : MeasurePreserving (fun d : (Fin M → Fin N → ℝ) × (Fin N → ℝ) =>
      (WithLp.toLp 2 d.2 : ℝ^N)) law[N, M] (stdGaussian (ℝ^N)) :=
    MeasurePreserving.comp ⟨WithLp.measurable_toLp 2 _, map_pi_eq_stdGaussian⟩
      measurePreserving_snd
  have hs : MeasurableSet {x : ℝ^N | 4 * N ≤ ‖x‖ ^ 2} :=
    measurableSet_le measurable_const (by fun_prop)
  have h1 := hmp.measureReal_preimage hs.nullMeasurableSet
  refine (measureReal_mono fun d hd => (by
    simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hd
    exact hd.le)).trans (h1.trans_le ?_)
  refine (stdGaussian_real_le_norm_sq_le N le_rfl).trans ?_
  rw [Real.exp_neg, one_div]
  refine inv_anti₀ (by norm_num) (le_trans ?_ (Real.add_one_le_exp _))
  have : (14 : ℝ) ≤ N := by exact_mod_cast hN
  linarith only [this]

/-- Three events whose complements have probability at most `1 / 8` occur together with probability
at least `1 / 2`. -/
private theorem half_le_measureReal_inter_inter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B C : Set Ω} (hA : P.real Aᶜ ≤ 1 / 8) (hB : P.real Bᶜ ≤ 1 / 8)
    (hC : P.real Cᶜ ≤ 1 / 8) : 1 / 2 ≤ P.real (A ∩ (B ∩ C)) := by
  have h1 : (univ : Set Ω) ⊆ A ∩ (B ∩ C) ∪ (Aᶜ ∪ (Bᶜ ∪ Cᶜ)) := fun x _ => by
    simp only [mem_union, mem_inter_iff, mem_compl_iff]
    tauto
  have h2 := (measureReal_mono (μ := P) h1).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (measureReal_union_le _ _)))))
  rw [probReal_univ] at h2
  linarith only [h2, hA, hB, hC]

/-- Elementary consequences of a lower bound `n (F - ε / 2) ≤ X + log Z`. -/
private theorem exp_le_of_le_add_log {n F ε C X Y Z : ℝ} (hn : 0 ≤ n) (hZ : 0 < Z)
    (hF : -C ≤ F) (hε : 4 ≤ ε * n) (hX : X ≤ Y * n) (h : n * (F - ε / 2) ≤ X + Real.log Z) :
    Real.exp (-((C + ε + Y) * n)) ≤ Z ∧
      Real.exp (n * (F - ε)) ≤ Real.exp X * (1 / 4 * Z) := by
  constructor
  · rw [← Real.le_log_iff_exp_le hZ]
    linarith only [mul_le_mul_of_nonneg_left hF hn, hε, hX, h]
  · have h1 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have := Real.log_two_lt_d9
      push_cast
      linarith only [this]
    have h2 : 1 / 4 * Z = Real.exp (Real.log Z - Real.log 4) := by
      rw [Real.exp_sub, Real.exp_log hZ, Real.exp_log (by norm_num)]
      ring
    rw [h2, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    linarith only [h, h1, hε]

/-- The size of the shift and of the exponent of the external field. -/
private theorem field_bounds {N : ℕ} {κ₀ κ h h₀ : ℝ} (hκ₀ : 0 < κ₀) (hκ : κ₀ ≤ κ) (hh : |h| ≤ h₀)
    {y : ℝ^N} (hy : ‖y‖ ^ 2 ≤ 4 * N) :
    h ^ 2 * ‖y‖ ^ 2 / (4 * κ) ≤ h₀ ^ 2 / κ₀ * N ∧
      ‖((Real.sqrt (2 * κ))⁻¹ * h) • y‖ ^ 2 ≤ h₀ ^ 2 / (2 * κ₀) * 4 * N := by
  have hκ0 : 0 < κ := hκ₀.trans_le hκ
  have hh2 : h ^ 2 / κ ≤ h₀ ^ 2 / κ₀ := div_le_div₀ (sq_nonneg _)
    (by rw [← sq_abs h]; exact pow_le_pow_left₀ (abs_nonneg _) hh 2) hκ₀ hκ
  have h1 := mul_le_mul hh2 hy (sq_nonneg _) (by positivity)
  constructor
  · rw [show h ^ 2 * ‖y‖ ^ 2 / (4 * κ) = h ^ 2 / κ * ‖y‖ ^ 2 / 4 by field_simp]
    linarith only [h1]
  · rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
      Real.sq_sqrt (by positivity),
      show (2 * κ)⁻¹ * h ^ 2 * ‖y‖ ^ 2 = h ^ 2 / κ * ‖y‖ ^ 2 / 2 by field_simp,
      show h₀ ^ 2 / (2 * κ₀) * 4 * N = h₀ ^ 2 / κ₀ * (4 * N) / 2 by field_simp]
    linarith only [h1]

/-- The partition function of a penalty is positive. -/
private theorem integral_exp_sum_inner_pos {N M : ℕ} {u : ℝ → ℝ} (hum : Monotone u)
    (hu0 : ∀ y, u y ≤ 0) (g : Fin M → ℝ^N) (b : ℝ) (m : ℝ^N) :
    0 < ∫ x, Real.exp (∑ k, u ((Real.sqrt N)⁻¹ * ⟪g k, b • (x + m)⟫)) ∂stdGaussian (ℝ^N) := by
  refine integral_exp_pos (Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun x => ?_))
  · exact (Finset.measurable_sum _ fun k _ =>
      hum.measurable.comp (by fun_prop)).exp.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.2 (Finset.sum_nonpos fun k _ => hu0 _)

/-- **Slightly violated constraints have the replica-symmetric volume.** For compact sets of
parameters with load less than two and `ε > 0` there is `ρ ≥ 0` such that, for every `η > 0` and all
large `N`, the following holds with probability at least `1 / 2`: `‖g₀‖² ≤ 4 N`, and the points `x`
with `‖x‖² ≤ ρ N` that violate the constraints by at most `η N` in the sum of the squares have
partition function at least `exp (N (F - ε))`, where `F` is the replica-symmetric value. -/
theorem exists_measurableSet_exp_le_stdGaussian_real_sum_violation_sq_le
    {κ₀ κ₁ α₀ h₀ τ ε : ℝ} (hκ₀ : 0 < κ₀) (hα₀ : α₀ < 2) (hτ : 0 ≤ τ) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ η > 0, ∃ N₀ : ℕ, ∀ (N M : ℕ) (κ h q₀ ρ₀ : ℝ), N₀ ≤ N → κ₀ ≤ κ →
      κ ≤ κ₁ → |h| ≤ h₀ → (M : ℝ) ≤ α₀ * N → 0 ≤ q₀ → q₀ < ρ₀ →
      HasDerivWithinAt (fun q => shcherbinaTirozziHardFunctional (M / N) κ h τ q ρ₀) 0
        (Ici 0) q₀ →
      HasDerivAt (fun ρ => shcherbinaTirozziHardFunctional (M / N) κ h τ q₀ ρ) 0 ρ₀ →
      ∃ A : Set ((Fin M → Fin N → ℝ) × (Fin N → ℝ)), MeasurableSet A ∧
        1 / 2 ≤ ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin N => gaussianReal 0 1)).real A ∧
        ∀ d ∈ A, ‖WithLp.toLp 2 d.2‖ ^ 2 ≤ 4 * N ∧
          Real.exp (N * (shcherbinaTirozziHardFunctional (M / N) κ h τ q₀ ρ₀ +
              (1 + Real.log (2 * κ)) / 2 - ε)) ≤
            Real.exp (h ^ 2 * ‖WithLp.toLp 2 d.2‖ ^ 2 / (4 * κ)) * (stdGaussian (ℝ^N)).real
              {x | ∑ k, max (τ - (Real.sqrt N)⁻¹ * ⟪WithLp.toLp 2 (d.1 k), (Real.sqrt (2 * κ))⁻¹ •
                (x + ((Real.sqrt (2 * κ))⁻¹ * h) • WithLp.toLp 2 d.2)⟫) 0 ^ 2 ≤ η * N ∧
                  ‖x‖ ^ 2 ≤ ρ * N} := by
  obtain ⟨C, hC, hRS⟩ := exists_neg_le_shcherbinaTirozziHardFunctional κ₀ κ₁ α₀ h₀ τ hκ₀ hα₀ hτ
  set C₀ : ℝ := C + ε + h₀ ^ 2 / κ₀ with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  refine ⟨8 * (C₀ + 2), by positivity, fun η hη => ?_⟩
  obtain ⟨d₀, hd₀, hviol⟩ := exists_measurableSet_half_mul_le_stdGaussian_real_sum_violation_sq_le
    (α₀ := α₀) (τ := τ) (A := h₀ ^ 2 / (2 * κ₀) * 4) (B := (Real.sqrt (2 * κ₀))⁻¹) hC₀0
    (by positivity) (by positivity) hη
  obtain ⟨u, d, e, hu, hum, hu0, hd, hd', he, he', hpen, N₀, hsoft⟩ :=
    exists_penalty_measurableSet_le_log (κ₁ := κ₁) (h₀ := h₀) hκ₀ hα₀ hτ (half_pos hε) hd₀
  refine ⟨max N₀ (max 14 ⌈4 / ε⌉₊), fun N M κ h q₀ ρ₀ hN hκ hκ' hh hM hq₀ hqρ hcq hcρ => ?_⟩
  have hN14 : 14 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hκ0 : 0 < κ := hκ₀.trans_le hκ
  obtain ⟨A₁, hA₁, hA₁P, hA₁l⟩ := hsoft N M κ h q₀ ρ₀ ((le_max_left _ _).trans hN) hκ hκ' hh hM
    hq₀ hqρ hcq hcρ
  set b := (Real.sqrt (2 * κ))⁻¹ with hb
  have hmp := measurePreserving_toLp_prod_smul N M (b * h)
  have : IsProbabilityMeasure ((stdGaussian (ℝ^N)).map fun x => (b * h) • x) :=
    (Measure.isProbabilityMeasure_map_iff (μ := stdGaussian (ℝ^N)) (by fun_prop)).2 inferInstance
  obtain ⟨G, hG, hGP, hGl⟩ := hviol u d e hu hum hu0 hd hd' he he' hpen N M b
    ((stdGaussian (ℝ^N)).map fun x => (b * h) • x) (by omega) hM (by positivity)
    (inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (by linarith only [hκ])))
  rw [← hmp.measureReal_preimage hG.compl.nullMeasurableSet] at hGP
  have hA₂ := measureReal_not_norm_sq_le N M hN14
  set A₂ := {d : (Fin M → Fin N → ℝ) × (Fin N → ℝ) | ‖(WithLp.toLp 2 d.2 : ℝ^N)‖ ^ 2 ≤ 4 * N}
  refine ⟨A₁ ∩ (A₂ ∩ (fun d : (Fin M → Fin N → ℝ) × (Fin N → ℝ) =>
      ((fun k => WithLp.toLp 2 (d.1 k), (b * h) • WithLp.toLp 2 d.2) :
        (Fin M → ℝ^N) × ℝ^N)) ⁻¹' G),
    hA₁.inter ((measurableSet_le (by fun_prop) measurable_const).inter (hmp.measurable hG)), ?_,
    fun d hd => ⟨hd.2.1, ?_⟩⟩
  · exact half_le_measureReal_inter_inter hA₁P hA₂ hGP
  have hd4 : ‖(WithLp.toLp 2 d.2 : ℝ^N)‖ ^ 2 ≤ 4 * N := hd.2.1
  obtain ⟨hX, hm⟩ := field_bounds (N := N) hκ₀ hκ hh hd4
  have hZ0 := integral_exp_sum_inner_pos hum hu0 (fun k => WithLp.toLp 2 (d.1 k)) b
    ((b * h) • WithLp.toLp 2 d.2)
  have hε4 : 4 ≤ ε * N := by
    have h1 := (Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_right _ _).trans
      ((le_max_right _ _).trans hN)))
    rwa [div_le_iff₀ hε, mul_comm] at h1
  obtain ⟨hZC, hfin⟩ := exp_le_of_le_add_log hN0.le hZ0 (hRS _ κ h q₀ ρ₀ (by positivity)
    ((div_le_iff₀ hN0).2 hM) hκ hκ' hh hq₀ hqρ hcq hcρ) hε4 hX (hA₁l d hd.1)
  refine hfin.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  exact quarter_mul_le_real_inter_ball (by omega) hC₀0 hZC (hGl _ _ hd.2.2 hm hZC)

end SpinGlasses
