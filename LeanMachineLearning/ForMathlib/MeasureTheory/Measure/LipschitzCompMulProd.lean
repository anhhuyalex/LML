/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostQuadratic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lipschitz functions of a product of two independent variables

Let `φ : ℝ → ℝ` be `K`-Lipschitz and let `X`, `V` be independent real random variables with laws
`μ`, `ν` and finite first moments. The number `E φ(XV) = ∫ φ (x v) ∂(μ ⊗ ν)` depends continuously on
the two laws for the quadratic transport cost `Δ = transportCost (fun x y => edist x y ^ 2)`.

* `LipschitzWith.integrable_comp_mul_prod`: `φ (x v)` is integrable for the product measure.
* `LipschitzWith.integral_comp_mul`: `v ↦ E φ(X v)` is Lipschitz with constant `K E|X|`.
* `MeasureTheory.ofReal_sq_integral_comp_mul_prod_sub_le`:
  `(E φ(X'V') - E φ(XV))² ≤ 2 K² (E|X'|)² Δ(ν, ν') + 2 K² (E|V|)² Δ(μ, μ')`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace LipschitzWith

variable {φ : ℝ → ℝ} {K : ℝ≥0} {μ ν η θ : Measure ℝ}

/-- A Lipschitz function of a product of two independent integrable variables is integrable. -/
theorem integrable_comp_mul_prod (hφ : LipschitzWith K φ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Integrable (fun x => x) μ) (hν : Integrable (fun x => x) ν) :
    Integrable (fun p : ℝ × ℝ => φ (p.1 * p.2)) (μ.prod ν) := by
  refine ((integrable_const |φ 0|).add ((hμ.mul_prod hν).norm.const_mul (K : ℝ))).mono'
    (hφ.continuous.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  have h := hφ.dist_le_mul (p.1 * p.2) 0
  rw [Real.dist_eq, Real.dist_eq, sub_zero] at h
  calc |φ (p.1 * p.2)| = |φ 0 + (φ (p.1 * p.2) - φ 0)| := by rw [add_sub_cancel]
    _ ≤ |φ 0| + K * |p.1 * p.2| := (abs_add_le _ _).trans (add_le_add le_rfl h)

/-- A Lipschitz function of a multiple of an integrable variable is integrable. -/
theorem integrable_comp_mul_const (hφ : LipschitzWith K φ) [IsFiniteMeasure μ]
    (hμ : Integrable (fun x => x) μ) (v : ℝ) : Integrable (fun x => φ (x * v)) μ := by
  refine ((integrable_const |φ 0|).add ((hμ.mul_const v).norm.const_mul (K : ℝ))).mono'
    (hφ.continuous.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have h := hφ.dist_le_mul (x * v) 0
  rw [Real.dist_eq, Real.dist_eq, sub_zero] at h
  calc |φ (x * v)| = |φ 0 + (φ (x * v) - φ 0)| := by rw [add_sub_cancel]
    _ ≤ |φ 0| + K * |x * v| := (abs_add_le _ _).trans (add_le_add le_rfl h)

/-- If `φ` is `K`-Lipschitz, then `v ↦ ∫ φ (x v) ∂μ` is Lipschitz with constant `K ∫ |x| ∂μ`. -/
theorem integral_comp_mul (hφ : LipschitzWith K φ) [IsFiniteMeasure μ]
    (hμ : Integrable (fun x => x) μ) :
    LipschitzWith (K * (∫ x, |x| ∂μ).toNNReal) fun v => ∫ x, φ (x * v) ∂μ := by
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (integral_nonneg fun _ => abs_nonneg _), Real.dist_eq,
    ← integral_sub (hφ.integrable_comp_mul_const hμ v) (hφ.integrable_comp_mul_const hμ w),
    ← integral_const_mul, ← integral_mul_const]
  refine abs_integral_le_integral_abs.trans (integral_mono
    ((hφ.integrable_comp_mul_const hμ v).sub (hφ.integrable_comp_mul_const hμ w)).abs
    ((hμ.abs.const_mul _).mul_const _) fun x => ?_)
  have h := hφ.dist_le_mul (x * v) (x * w)
  rwa [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, ← mul_assoc, ← Real.dist_eq v w] at h

end LipschitzWith

/-- **Stability of `E φ(XV)` in the two laws.** Let `φ` be `K`-Lipschitz, and let `μ, ν, η, θ` be
probability measures on `ℝ` with finite first moments. Then
`(∫ φ (x v) ∂(η ⊗ θ) - ∫ φ (x v) ∂(μ ⊗ ν))²` is at most
`2 (K ∫ |x| ∂η)² Δ(ν, θ) + 2 (K ∫ |v| ∂ν)² Δ(μ, η)`. The proof changes one law at a time. -/
theorem MeasureTheory.ofReal_sq_integral_comp_mul_prod_sub_le {φ : ℝ → ℝ} {K : ℝ≥0}
    (hφ : LipschitzWith K φ) {μ ν η θ : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure η] [IsProbabilityMeasure θ]
    (hμ : Integrable (fun x => x) μ) (hν : Integrable (fun x => x) ν)
    (hη : Integrable (fun x => x) η) (hθ : Integrable (fun x => x) θ) :
    ENNReal.ofReal ((∫ p, φ (p.1 * p.2) ∂(η.prod θ) - ∫ p, φ (p.1 * p.2) ∂(μ.prod ν)) ^ 2) ≤
      2 * ((K * (∫ x, |x| ∂η).toNNReal : ℝ≥0) : ℝ≥0∞) ^ 2 *
          transportCost (fun x y => edist x y ^ 2) ν θ +
        2 * ((K * (∫ x, |x| ∂ν).toNNReal : ℝ≥0) : ℝ≥0∞) ^ 2 *
          transportCost (fun x y => edist x y ^ 2) μ η := by
  have h1 := ofReal_sq_integral_sub_le_transportCost (μ := ν) (ν := θ) (hφ.integral_comp_mul hη)
    (hφ.integrable_comp_mul_prod hη hν).integral_prod_right
    (hφ.integrable_comp_mul_prod hη hθ).integral_prod_right
  have hL : LipschitzWith (K * (∫ x, |x| ∂ν).toNNReal) fun x => ∫ v, φ (x * v) ∂ν := by
    simpa only [mul_comm] using hφ.integral_comp_mul hν
  have h2 := ofReal_sq_integral_sub_le_transportCost (μ := μ) (ν := η) hL
    (hφ.integrable_comp_mul_prod hμ hν).integral_prod_left
    (hφ.integrable_comp_mul_prod hη hν).integral_prod_left
  rw [integral_prod_symm _ (hφ.integrable_comp_mul_prod hη hθ),
    integral_prod _ (hφ.integrable_comp_mul_prod hμ hν)]
  have hswap : ∫ v, ∫ x, φ (x * v) ∂η ∂ν = ∫ x, ∫ v, φ (x * v) ∂ν ∂η := by
    rw [← integral_prod_symm _ (hφ.integrable_comp_mul_prod hη hν),
      ← integral_prod _ (hφ.integrable_comp_mul_prod hη hν)]
  rw [hswap] at h1
  generalize ∫ w, ∫ x, φ (x * w) ∂η ∂θ = A at *
  generalize ∫ x, ∫ v, φ (x * v) ∂ν ∂η = A' at *
  generalize ∫ x, ∫ v, φ (x * v) ∂ν ∂μ = I at *
  calc ENNReal.ofReal ((A - I) ^ 2)
      ≤ ENNReal.ofReal (2 * (A' - A) ^ 2 + 2 * (I - A') ^ 2) :=
        ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg ((A' - A) - (I - A'))])
    _ = 2 * ENNReal.ofReal ((A' - A) ^ 2) + 2 * ENNReal.ofReal ((I - A') ^ 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    _ ≤ _ := by
        rw [mul_assoc, mul_assoc]
        gcongr
