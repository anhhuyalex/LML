/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.GaussianConvolution
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.QuadraticTilt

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

end SpinGlasses
