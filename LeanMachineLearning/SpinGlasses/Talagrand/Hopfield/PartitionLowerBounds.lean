/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.GaussianConvolution
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.QuadraticTilt
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ScaledStdGaussianMoments
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogCoshTaylor
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhRootEstimates

/-!
# Lower bounds for the Hopfield partition function

Talagrand, Section 4.3, Propositions 4.3.3 and 4.3.4. With
`ψ z = ∑ i, log cosh (β ⟪η i, z⟫ + h i) - β N ‖z‖² / 2`, `q = β N` and `d = dim E`, the partition
function satisfies `2 ^ (-N) ∑ σ, w σ = (q / 2 π) ^ (d / 2) ∫ exp ψ`.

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
  set q : ℝ := β * Fintype.card ι with hq
  have hq0 : 0 < q := by positivity
  set ψ : E → ℝ := fun z => ∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h i)) -
    q * ‖z‖ ^ 2 / 2 with hψ
  set g : E := β • ∑ i, Real.tanh (β * ⟪η i, z₀⟫ + h i) • η i - q • z₀ with hg
  have hint : Integrable fun z : E => Real.exp (ψ z) :=
    (integrable_exp_and_sum_exp_eq_integral η hβ hN h).1
  -- the pointwise tangent bound
  have hpt : ∀ v : E, ψ z₀ + ⟪g, v⟫ - q / 2 * ‖v‖ ^ 2 ≤ ψ (z₀ + v) := fun v => by
    have h1 : ∀ i, Real.log (Real.cosh (β * ⟪η i, z₀⟫ + h i)) +
        Real.tanh (β * ⟪η i, z₀⟫ + h i) * (β * ⟪η i, v⟫) ≤
        Real.log (Real.cosh (β * ⟪η i, z₀ + v⟫ + h i)) := fun i => by
      have := Real.log_cosh_add_tanh_mul_sub_le_log_cosh (β * ⟪η i, z₀⟫ + h i)
        (β * ⟪η i, z₀ + v⟫ + h i)
      rw [inner_add_right] at this ⊢
      convert this using 3
      ring
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
    rw [Finset.sum_add_distrib] at h2
    have h3 : ⟪g, v⟫ = β * ∑ i, Real.tanh (β * ⟪η i, z₀⟫ + h i) * ⟪η i, v⟫ - q * ⟪z₀, v⟫ := by
      rw [hg, inner_sub_left, inner_smul_left, inner_smul_left, sum_inner]
      simp only [inner_smul_left, conj_trivial]
    have h4 : ∑ i, Real.tanh (β * ⟪η i, z₀⟫ + h i) * (β * ⟪η i, v⟫) =
        β * ∑ i, Real.tanh (β * ⟪η i, z₀⟫ + h i) * ⟪η i, v⟫ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have h5 : ‖z₀ + v‖ ^ 2 = ‖z₀‖ ^ 2 + 2 * ⟪z₀, v⟫ + ‖v‖ ^ 2 := norm_add_sq_real z₀ v
    rw [hψ]
    simp only
    rw [h3, h5]
    nlinarith [h2, h4]
  have hb : 0 < q / 2 := by positivity
  have hG := integrable_exp_neg_mul_sq_norm_add_inner (E := E) hb g
  have hlin : Integrable fun v : E => Real.exp (ψ z₀) * Real.exp (-(q / 2) * ‖v‖ ^ 2 + ⟪g, v⟫) :=
    hG.const_mul _
  have hshift : ∫ z, Real.exp (ψ z) = ∫ v, Real.exp (ψ (z₀ + v)) :=
    (integral_add_left_eq_self (μ := volume) (fun z => Real.exp (ψ z)) z₀).symm
  have hmono : ∫ v, Real.exp (ψ z₀) * Real.exp (-(q / 2) * ‖v‖ ^ 2 + ⟪g, v⟫) ≤
      ∫ v, Real.exp (ψ (z₀ + v)) := by
    refine integral_mono hlin ((hint.comp_add_left z₀)) fun v => ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [hpt v])
  rw [integral_const_mul, integral_exp_neg_mul_sq_norm_add_inner hb g, ← hshift] at hmono
  have hpos : 0 < (q / (2 * Real.pi)) ^ ((finrank ℝ E : ℝ) / 2) := by positivity
  have hk : (q / (2 * Real.pi)) ^ ((finrank ℝ E : ℝ) / 2) *
      (Real.pi / (q / 2)) ^ ((finrank ℝ E : ℝ) / 2) = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    have : q / (2 * Real.pi) * (Real.pi / (q / 2)) = 1 := by field_simp
    rw [this, Real.one_rpow]
  calc Real.exp (ψ z₀ + ‖g‖ ^ 2 / (2 * q)) =
        Real.exp (ψ z₀) * Real.exp (‖g‖ ^ 2 / (4 * (q / 2))) := by
        rw [← Real.exp_add]; congr 2; field_simp; ring
    _ = (q / (2 * Real.pi)) ^ ((finrank ℝ E : ℝ) / 2) *
        (Real.exp (ψ z₀) * ((Real.pi / (q / 2)) ^ ((finrank ℝ E : ℝ) / 2) *
          Real.exp (‖g‖ ^ 2 / (4 * (q / 2))))) := by
        have := hk
        calc _ = 1 * (Real.exp (ψ z₀) * Real.exp (‖g‖ ^ 2 / (4 * (q / 2)))) := (one_mul _).symm
          _ = _ := by rw [← this]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmono hpos.le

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
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  have hN' : 0 < N := by rw [hNdef]; exact_mod_cast hN
  set q : ℝ := β * N with hq
  have hq0 : 0 < q := mul_pos hβ hN'
  set s : ℝ := q * a with hs
  have hs0 : 0 < s := mul_pos hq0 ha
  set d : ℝ := (finrank ℝ E : ℝ) with hd
  set ν : Measure E := (stdGaussian E).map (fun g => (Real.sqrt s)⁻¹ • g) with hν
  set ψ : E → ℝ := fun z => ∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h i)) - q * ‖z‖ ^ 2 / 2
    with hψ
  set t : ι → ℝ := fun i => Real.tanh (β * ⟪η i, z₀⟫ + h i) with ht
  set w : E := β • ∑ i, t i • η i - q • z₀ with hw
  set P : E → ℝ := fun v => ψ z₀ + ⟪w, v⟫ + ∑ i, (1 - t i ^ 2) * (β * ⟪η i, v⟫) ^ 2 / 2 -
    q * (1 - a) / 2 * ‖v‖ ^ 2 - ∑ i, t i * (1 - t i ^ 2) * (β * ⟪η i, v⟫) ^ 3 / 3 -
    ∑ i, (β * ⟪η i, v⟫) ^ 4 / 12 with hP
  -- pointwise lower bound
  have hP1 : ∀ v, P v ≤ ψ (z₀ + v) + s / 2 * ‖v‖ ^ 2 := fun v => by
    have h1 := sum_log_cosh_taylor_le η β h z₀ v
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at h1
    have hwv : ⟪w, v⟫ = ∑ i, t i * (β * ⟪η i, v⟫) - q * ⟪z₀, v⟫ := by
      rw [hw, inner_sub_left, inner_smul_left, inner_smul_left, sum_inner, Finset.mul_sum]
      simp only [conj_trivial, inner_smul_left]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    have hn : ‖z₀ + v‖ ^ 2 = ‖z₀‖ ^ 2 + 2 * ⟪z₀, v⟫ + ‖v‖ ^ 2 := norm_add_sq_real z₀ v
    simp only [hP, hψ, hn, hs, hwv, ht]
    nlinarith [h1]
  -- moments under `ν`
  have hx : ∀ i (k : ℕ), ∫ v, (β * ⟪η i, v⟫) ^ k ∂ν =
      ((Real.sqrt s)⁻¹ * (β * ‖η i‖)) ^ k * ∫ y : ℝ, y ^ k ∂gaussianReal 0 1 := fun i k => by
    have := integral_inner_pow_map_inv_sqrt_smul_stdGaussian s (β • η i) k
    simpa [real_inner_smul_left, norm_smul, abs_of_pos hβ] using this
  have hxi : ∀ i (k : ℕ), Integrable (fun v => (β * ⟪η i, v⟫) ^ k) ν := fun i k => by
    have := integrable_inner_pow_map_inv_sqrt_smul_stdGaussian s (β • η i) k
    simpa [real_inner_smul_left] using this
  have hiw : Integrable (fun v => ⟪w, v⟫) ν := by
    simpa using integrable_inner_pow_map_inv_sqrt_smul_stdGaussian s w 1
  have hiC : Integrable (fun v => ∑ i, (1 - t i ^ 2) * (β * ⟪η i, v⟫) ^ 2 / 2) ν :=
    integrable_finsetSum _ fun i _ => ((hxi i 2).const_mul _).div_const _
  have hiD : Integrable (fun v => ∑ i, t i * (1 - t i ^ 2) * (β * ⟪η i, v⟫) ^ 3 / 3) ν :=
    integrable_finsetSum _ fun i _ => ((hxi i 3).const_mul _).div_const _
  have hiE : Integrable (fun v => ∑ i, (β * ⟪η i, v⟫) ^ 4 / 12) ν :=
    integrable_finsetSum _ fun i _ => (hxi i 4).div_const _
  have hiQ : Integrable (fun v => q * (1 - a) / 2 * ‖v‖ ^ 2) ν :=
    (integrable_norm_sq_map_inv_sqrt_smul_stdGaussian s).const_mul _
  have hi1 : Integrable (fun v => ψ z₀ + ⟪w, v⟫) ν := (integrable_const _).add hiw
  have hi2 : Integrable (fun v => ψ z₀ + ⟪w, v⟫ +
      ∑ i, (1 - t i ^ 2) * (β * ⟪η i, v⟫) ^ 2 / 2) ν := hi1.add hiC
  have hi3 : Integrable (fun v => ψ z₀ + ⟪w, v⟫ + ∑ i, (1 - t i ^ 2) * (β * ⟪η i, v⟫) ^ 2 / 2 -
      q * (1 - a) / 2 * ‖v‖ ^ 2) ν := hi2.sub hiQ
  have hi4 : Integrable (fun v => ψ z₀ + ⟪w, v⟫ + ∑ i, (1 - t i ^ 2) * (β * ⟪η i, v⟫) ^ 2 / 2 -
      q * (1 - a) / 2 * ‖v‖ ^ 2 - ∑ i, t i * (1 - t i ^ 2) * (β * ⟪η i, v⟫) ^ 3 / 3) ν :=
    hi3.sub hiD
  have hiP : Integrable P ν := hi4.sub hiE
  have hs2 : (Real.sqrt s)⁻¹ ^ 2 = s⁻¹ := by rw [inv_pow, Real.sq_sqrt hs0.le]
  have hmean : ψ z₀ - β ^ 4 * ∑ i, ‖η i‖ ^ 4 / (4 * s ^ 2) ≤ ∫ v, P v ∂ν := by
    have e1 : ∫ v, ⟪w, v⟫ ∂ν = 0 := by
      have := integral_inner_pow_map_inv_sqrt_smul_stdGaussian s w 1
      simp only [pow_one, integral_id_gaussianReal, mul_zero] at this
      simpa using this
    have e2 : ∫ v, ∑ i, (1 - t i ^ 2) * (β * ⟪η i, v⟫) ^ 2 / 2 ∂ν =
        β ^ 2 / (2 * s) * ∑ i, (1 - t i ^ 2) * ‖η i‖ ^ 2 := by
      rw [integral_finsetSum _ fun i _ => ((hxi i 2).const_mul _).div_const _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_div, integral_const_mul, hx, integral_sq_gaussianReal_zero_one, mul_pow,
        mul_pow, hs2]
      field_simp
    have e3 : ∫ v, ∑ i, t i * (1 - t i ^ 2) * (β * ⟪η i, v⟫) ^ 3 / 3 ∂ν = 0 := by
      rw [integral_finsetSum _ fun i _ => ((hxi i 3).const_mul _).div_const _]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [integral_div, integral_const_mul, hx]
      simp [show ∫ y : ℝ, y ^ 3 ∂gaussianReal 0 1 = 0 by
        simpa using integral_pow_scaled_gaussianReal_of_odd 1 (m := 3) (by decide)]
    have e4 : ∫ v, ∑ i, (β * ⟪η i, v⟫) ^ 4 / 12 ∂ν = β ^ 4 / (4 * s ^ 2) * ∑ i, ‖η i‖ ^ 4 := by
      rw [integral_finsetSum _ fun i _ => (hxi i 4).div_const _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (Real.sqrt s)⁻¹ ^ 4 = (s ^ 2)⁻¹ := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs2, ← inv_pow]
      rw [integral_div, hx, integral_pow_four_gaussianReal_zero_one, mul_pow, mul_pow, this]
      field_simp
      ring
    have e5 : ∫ v, q * (1 - a) / 2 * ‖v‖ ^ 2 ∂ν = q * (1 - a) / 2 * (d / s) := by
      rw [integral_const_mul, integral_norm_sq_map_inv_sqrt_smul_stdGaussian hs0]
    have hPint : ∫ v, P v ∂ν = ψ z₀ + 0 + β ^ 2 / (2 * s) * ∑ i, (1 - t i ^ 2) * ‖η i‖ ^ 2 -
        q * (1 - a) / 2 * (d / s) - 0 - β ^ 4 / (4 * s ^ 2) * ∑ i, ‖η i‖ ^ 4 := by
      simp only [hP]
      rw [integral_sub hi4 hiE, integral_sub hi3 hiD, integral_sub hi2 hiQ,
        integral_add hi1 hiC, integral_add (integrable_const _) hiw, integral_const,
        e1, e2, e3, e4, e5]
      simp
    have hA' : q * (1 - a) * d ≤ β ^ 2 * ∑ i, (1 - t i ^ 2) * ‖η i‖ ^ 2 := hA
    have hAs : 0 ≤ β ^ 2 / (2 * s) * ∑ i, (1 - t i ^ 2) * ‖η i‖ ^ 2 -
        q * (1 - a) / 2 * (d / s) := by
      have : β ^ 2 / (2 * s) * ∑ i, (1 - t i ^ 2) * ‖η i‖ ^ 2 - q * (1 - a) / 2 * (d / s) =
          (β ^ 2 * ∑ i, (1 - t i ^ 2) * ‖η i‖ ^ 2 - q * (1 - a) * d) / (2 * s) := by
        field_simp
      rw [this]
      exact div_nonneg (by linarith) (by positivity)
    have e6 : β ^ 4 * ∑ i, ‖η i‖ ^ 4 / (4 * s ^ 2) = β ^ 4 / (4 * s ^ 2) * ∑ i, ‖η i‖ ^ 4 := by
      rw [← Finset.sum_div]; ring
    rw [hPint, e6]
    linarith
  -- integrability of `exp ∘ P`
  have hhint : Integrable (fun z : E => Real.exp (ψ z)) :=
    (integrable_exp_and_sum_exp_eq_integral η hβ hN h).1
  have hG : Integrable (fun v => Real.exp (ψ (z₀ + v) + s / 2 * ‖v‖ ^ 2)) ν := by
    refine integrable_map_inv_sqrt_smul_stdGaussian_of_integrable_mul hs0 ?_
    refine (hhint.comp_add_left z₀).congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [← Real.exp_add]
    congr 1
    ring
  have hexpP : Integrable (fun v => Real.exp (P v)) ν :=
    hG.mono' (by fun_prop) (Filter.Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (hP1 v))
  have hJ : Real.exp (∫ v, P v ∂ν) ≤ ∫ v, Real.exp (P v) ∂ν :=
    convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hiP hexpP
  have hmono : ∫ v, Real.exp (P v) ∂ν ≤ ∫ v, Real.exp (ψ (z₀ + v) + s / 2 * ‖v‖ ^ 2) ∂ν :=
    integral_mono hexpP hG fun v => Real.exp_le_exp.2 (hP1 v)
  have hI : ∫ v, Real.exp (ψ (z₀ + v) + s / 2 * ‖v‖ ^ 2) ∂ν =
      (s / (2 * Real.pi)) ^ (d / 2) * ∫ z, Real.exp (ψ z) := by
    rw [integral_map_inv_sqrt_smul_stdGaussian hs0]
    have : ∀ z : E, Real.exp (-(s * ‖z‖ ^ 2 / 2)) * Real.exp (ψ (z₀ + z) + s / 2 * ‖z‖ ^ 2) =
        Real.exp (ψ (z₀ + z)) := fun z => by
      rw [← Real.exp_add]; congr 1; ring
    simp_rw [this]
    rw [integral_add_left_eq_self (μ := volume) (fun z => Real.exp (ψ z)) z₀]
  have hpow : (s / (2 * Real.pi)) ^ (d / 2) =
      a ^ (d / 2) * (q / (2 * Real.pi)) ^ (d / 2) := by
    rw [← Real.mul_rpow ha.le (by positivity)]
    congr 1
    rw [hs]; field_simp
  have hmeanexp : Real.exp (ψ z₀ - β ^ 4 * ∑ i, ‖η i‖ ^ 4 / (4 * s ^ 2)) ≤
      a ^ (d / 2) * ((q / (2 * Real.pi)) ^ (d / 2) * ∫ z, Real.exp (ψ z)) := by
    calc _ ≤ Real.exp (∫ v, P v ∂ν) := Real.exp_le_exp.2 hmean
      _ ≤ _ := hJ.trans (hmono.trans (by rw [hI, hpow, mul_assoc]))
  have hapos : 0 < a ^ (d / 2) := Real.rpow_pos_of_pos ha _
  calc a ^ (-(d / 2)) * Real.exp (ψ z₀ - β ^ 4 * ∑ i, ‖η i‖ ^ 4 / (4 * s ^ 2))
      ≤ a ^ (-(d / 2)) * (a ^ (d / 2) * ((q / (2 * Real.pi)) ^ (d / 2) *
        ∫ z, Real.exp (ψ z))) :=
        mul_le_mul_of_nonneg_left hmeanexp (Real.rpow_nonneg ha.le _)
    _ = (q / (2 * Real.pi)) ^ (d / 2) * ∫ z, Real.exp (ψ z) := by
        rw [← mul_assoc, ← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero, one_mul]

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
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Finset.smul_sum, hce]
    simp only [smul_sub, smul_smul]
    rw [h1, h2]
  have hn : ‖m • e‖ ^ 2 = m ^ 2 := by rw [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  have hn1 : ‖β * N‖ = β * N := Real.norm_of_nonneg (by positivity)
  rw [hg, hn, norm_smul (β * N), hn1, mul_pow]
  field_simp

/-- **Proposition 4.3.3 for the Hopfield model, (4.59), with explicit constant.** Let `‖e‖ = 1`,
`⟪η i, e⟫ = 1`, `m = tanh (β m + h) > 0`, `h ≥ 0`, `β ≤ 2`, and put `d = dim E`,
`a = 1 - β (1 - m²)`, `b* = log cosh (β m + h) - β m² / 2`. If `N d ≤ ∑ ‖η i‖²`,
`∑ ‖η i‖⁴ ≤ N d²` (both equalities for sign rows) and `d ≤ N m⁴` (this is `α ≤ m⁴`), then
`a ^ (-d / 2) exp (N b* - 9 d / 4) ≤ 2 ^ (-N) ∑ σ, w σ`. -/
theorem rpow_mul_exp_le_inv_two_pow_mul_sum_exp_of_root (η : ι → E) {β : ℝ} (hβ : 0 < β)
    (hβ2 : β ≤ 2) (hN : 0 < Fintype.card ι) {h m : ℝ} (hh : 0 ≤ h) (hm : 0 < m) {e : E}
    (he : ‖e‖ = 1) (hηe : ∀ i, ⟪η i, e⟫ = 1) (hroot : Real.tanh (β * m + h) = m)
    (hrow2 : Fintype.card ι * (finrank ℝ E : ℝ) ≤ ∑ i, ‖η i‖ ^ 2)
    (hrow4 : ∑ i, ‖η i‖ ^ 4 ≤ Fintype.card ι * (finrank ℝ E : ℝ) ^ 2)
    (hα : (finrank ℝ E : ℝ) ≤ Fintype.card ι * m ^ 4) :
    (1 - β * (1 - m ^ 2)) ^ (-((finrank ℝ E : ℝ) / 2)) *
        Real.exp (Fintype.card ι * (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2) -
          9 / 4 * (finrank ℝ E : ℝ)) ≤
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → ℤˣ, Real.exp (β * Fintype.card ι / 2 *
        ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • η i‖ ^ 2 +
        ∑ i, h * ((σ i : ℤ) : ℝ)) := by
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  set d : ℝ := (finrank ℝ E : ℝ) with hd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  set a : ℝ := 1 - β * (1 - m ^ 2) with ha
  have ha23 : 2 / 3 * m ^ 2 ≤ a :=
    Real.two_thirds_mul_sq_le_one_sub_mul_one_sub_sq_of_root hβ hh hm hroot
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha23
  have hm1 : m ^ 2 < 1 := by
    rw [← hroot, ← sq_abs]
    exact pow_lt_one₀ (abs_nonneg _) (Real.abs_tanh_lt_one _) two_ne_zero
  have hin : ∀ i, ⟪η i, m • e⟫ = m := fun i => by rw [inner_smul_right, hηe i, mul_one]
  have key := rpow_mul_exp_sub_le_mul_integral_exp_of_gaussian_average η hβ hN (fun _ => h)
    (m • e) ha0 (by
      simp only [hin, hroot]
      rw [← Finset.mul_sum, show 1 - a = β * (1 - m ^ 2) by rw [ha]; ring]
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg β) (sub_nonneg.2 hm1.le))
        (sub_nonneg.2 hrow2)])
  rw [← inv_two_pow_mul_sum_exp_eq η hβ hN (fun _ => h)] at key
  simp only [hin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
  have hn : ‖m • e‖ ^ 2 = m ^ 2 := by rw [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  rw [hn] at key
  -- the error term is at most `9 d / 4`
  have hm4 : m ^ 4 ≤ 9 / 4 * a ^ 2 := by
    have h1 : m ^ 2 ≤ 3 / 2 * a := by linarith
    calc m ^ 4 = (m ^ 2) ^ 2 := by ring
      _ ≤ (3 / 2 * a) ^ 2 := pow_le_pow_left₀ (sq_nonneg m) h1 2
      _ = 9 / 4 * a ^ 2 := by ring
  have hbd : β ^ 2 * d ≤ 9 * N * a ^ 2 := by
    have : β ^ 2 ≤ 4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this hd0]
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
for all `β > 0`, `h ≥ 0`, positive roots `m = tanh (β m + h)` and rows as in
`rpow_mul_exp_le_inv_two_pow_mul_sum_exp_of_root` (with `d ≤ N m⁴`),
`(L a) ^ (-d / 2) exp (N b*) ≤ 2 ^ (-N) ∑ σ, w σ`, where `a = 1 - β (1 - m²)`. For `β ≤ 2` this is
(4.59); for `β ≥ 2` it follows from (4.70) since `a` is bounded below. -/
theorem exists_const_rpow_mul_exp_le_inv_two_pow_mul_sum_exp :
    ∃ L : ℝ, 0 < L ∧ ∀ {ι : Type u} {E : Type v} [Fintype ι] [DecidableEq ι]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (η : ι → E) {β : ℝ}, 0 < β → 0 < Fintype.card ι →
      ∀ {h m : ℝ}, 0 ≤ h → 0 < m → ∀ {e : E}, ‖e‖ = 1 → (∀ i, ⟪η i, e⟫ = 1) →
      Real.tanh (β * m + h) = m →
      Fintype.card ι * (finrank ℝ E : ℝ) ≤ ∑ i, ‖η i‖ ^ 2 →
      ∑ i, ‖η i‖ ^ 4 ≤ Fintype.card ι * (finrank ℝ E : ℝ) ^ 2 →
      (finrank ℝ E : ℝ) ≤ Fintype.card ι * m ^ 4 →
      (L * (1 - β * (1 - m ^ 2))) ^ (-((finrank ℝ E : ℝ) / 2)) *
          Real.exp (Fintype.card ι * (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2)) ≤
        ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → ℤˣ, Real.exp (β * Fintype.card ι / 2 *
          ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • η i‖ ^ 2 +
          ∑ i, h * ((σ i : ℤ) : ℝ)) := by
  obtain ⟨m₂, hm₂, -, hroot₂⟩ := Real.exists_pos_tanh_mul_add_eq_self (β := (2 : ℝ)) (h := (0 : ℝ))
    (Or.inr ⟨rfl, by norm_num⟩)
  refine ⟨max (Real.exp (9 / 2)) (3 / (2 * m₂ ^ 2)), by positivity, ?_⟩
  intro ι E _ _ _ _ _ _ _ η β hβ hN h m hh hm e he hηe hroot hrow2 hrow4 hα
  set a : ℝ := 1 - β * (1 - m ^ 2) with ha
  have ha23 : 2 / 3 * m ^ 2 ≤ a :=
    Real.two_thirds_mul_sq_le_one_sub_mul_one_sub_sq_of_root hβ hh hm hroot
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha23
  set L : ℝ := max (Real.exp (9 / 2)) (3 / (2 * m₂ ^ 2)) with hL
  have hL0 : 0 < L := by positivity
  have hd0 : (0 : ℝ) ≤ (finrank ℝ E : ℝ) := Nat.cast_nonneg _
  rcases le_total β 2 with hβ2 | hβ2
  · -- `β ≤ 2`: (4.59)
    refine le_trans ?_ (rpow_mul_exp_le_inv_two_pow_mul_sum_exp_of_root η hβ hβ2 hN hh hm he hηe
      hroot hrow2 hrow4 hα)
    have hlogL : 9 / 2 ≤ Real.log L :=
      (Real.le_log_iff_exp_le hL0).2 (le_max_left _ _)
    have hLp : L ^ (-((finrank ℝ E : ℝ) / 2)) ≤ Real.exp (-(9 / 4 * (finrank ℝ E : ℝ))) := by
      rw [Real.rpow_def_of_pos hL0]
      refine Real.exp_le_exp.2 ?_
      nlinarith [mul_le_mul_of_nonneg_right hlogL hd0]
    have hap : 0 ≤ a ^ (-((finrank ℝ E : ℝ) / 2)) := Real.rpow_nonneg ha0.le _
    set X : ℝ := Fintype.card ι * (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2) with hX
    calc (L * a) ^ (-((finrank ℝ E : ℝ) / 2)) * Real.exp X
        = L ^ (-((finrank ℝ E : ℝ) / 2)) * (a ^ (-((finrank ℝ E : ℝ) / 2)) * Real.exp X) := by
          rw [Real.mul_rpow hL0.le ha0.le, mul_assoc]
      _ ≤ Real.exp (-(9 / 4 * (finrank ℝ E : ℝ))) *
          (a ^ (-((finrank ℝ E : ℝ) / 2)) * Real.exp X) :=
          mul_le_mul_of_nonneg_right hLp (mul_nonneg hap (Real.exp_pos _).le)
      _ = a ^ (-((finrank ℝ E : ℝ) / 2)) * Real.exp (X - 9 / 4 * (finrank ℝ E : ℝ)) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring
  · -- `β ≥ 2`: (4.70) and `L a ≥ 1`
    have hm₂m : m₂ ≤ m := Real.le_of_tanh_root_of_le (by norm_num) hβ2 le_rfl hh hm₂ hm
      hroot₂ hroot
    have hLa : 1 ≤ L * a := by
      have h1 : 3 / (2 * m₂ ^ 2) ≤ L := le_max_right _ _
      have h2 : 2 / 3 * m₂ ^ 2 ≤ a := by
        nlinarith [pow_le_pow_left₀ hm₂.le hm₂m 2]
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
