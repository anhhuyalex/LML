/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.MillsRatio
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The derivative of the mean Gaussian log tail in the overlap

Let `z` and `ξ` be independent standard Gaussian variables and let `0 < q < ρ`. The conditional
probability of the half-space `√q z + √(ρ - q) ξ ≥ τ`, given `z`, is
`ℙ(ξ ≥ (τ - √q z) / √(ρ - q))`. This file differentiates the mean of its logarithm in the
overlap `q`. The derivative contains the inverse Mills ratio `A v = φ(v) / ℙ(ξ ≥ v)`, where `φ` is
the standard Gaussian density.

## Main results

* `ProbabilityTheory.hasDerivAt_integral_log_gaussianTail_overlap`: the derivative is
  `-𝔼 A((τ - √q z) / √(ρ - q))² / (2 (ρ - q))`.
* `ProbabilityTheory.hasDerivWithinAt_integral_log_gaussianTail_overlap`: the same formula for
  `0 ≤ q < ρ`, with the right derivative at `q = 0`.
* `ProbabilityTheory.hasDerivAt_integral_log_gaussianTail_radius`: the derivative in `ρ`, for every
  `q < ρ`.
* `ContinuousOn.integral_sq_gaussianPDFReal_div_measureReal_Ici_overlap`,
  `ContinuousOn.integral_mul_gaussianPDFReal_div_measureReal_Ici_overlap`: the means of `A v²` and
  of `v A v` at `v = (τ - √q z) / √(ρ - q)` are continuous in `τ`, `q` and `ρ`, up to `q = 0`.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses, Volume II*, Section 9.6.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace ProbabilityTheory

/-- The inverse Mills ratio of the standard Gaussian law. -/
local macro "mills(" v:term ")" : term =>
  `(gaussianPDFReal 0 1 $v / (gaussianReal 0 1).real (Ici $v))

/-- **The derivative of the mean log tail in the overlap:** the `q`-derivative of
`𝔼 log ℙ(ξ ≥ (τ - √q z) / √(ρ - q))` is `-𝔼 A((τ - √q z) / √(ρ - q))² / (2 (ρ - q))`, where `A` is
the inverse Mills ratio. -/
theorem hasDerivAt_integral_log_gaussianTail_overlap (τ : ℝ) {q ρ : ℝ} (hq : 0 < q) (hqρ : q < ρ) :
    HasDerivAt (fun q => ∫ z, Real.log ((gaussianReal 0 1).real
        (Ici ((τ - √q * z) / √(ρ - q)))) ∂gaussianReal 0 1)
      (-(∫ z, mills((τ - √q * z) / √(ρ - q)) ^ 2 ∂gaussianReal 0 1) / (2 * (ρ - q))) q := by
  have hs {x : ℝ} (hx : x < ρ) : HasDerivAt (fun x => √(ρ - x)) (-1 / (2 * √(ρ - x))) x :=
    ((hasDerivAt_id x).const_sub ρ).sqrt (sub_pos.2 hx).ne'
  have hs0 {x : ℝ} (hx : x < ρ) := (Real.sqrt_pos.2 (sub_pos.2 hx)).ne'
  have hm : ∀ x ∈ Ioo 0 ρ, HasDerivAt (fun x => τ / √(ρ - x)) (τ / (2 * √(ρ - x) ^ 3)) x :=
    fun x hx => ((hasDerivAt_const x τ).div (hs hx.2) (hs0 hx.2)).congr_deriv (by
      have := hs0 hx.2
      field_simp
      ring)
  have hσ : ∀ x ∈ Ioo 0 ρ, HasDerivAt (fun x => -√x / √(ρ - x)) (-ρ / (2 * √x * √(ρ - x) ^ 3)) x :=
    fun x hx => ((Real.hasDerivAt_sqrt hx.1.ne').neg.div (hs hx.2) (hs0 hx.2)).congr_deriv (by
      have := hs0 hx.2
      have h1 := (Real.sqrt_pos.2 hx.1).ne'
      rw [Pi.neg_apply]
      field_simp
      rw [Real.sq_sqrt hx.1.le, Real.sq_sqrt (sub_pos.2 hx.2).le]
      ring)
  have hmem : ∀ᶠ x in 𝓝 q, x ∈ Ioo 0 ρ := Ioo_mem_nhds hq hqρ
  have h0 := (Real.sqrt_pos.2 hq).ne'
  have h1 := hs0 hqρ
  have h := hasDerivAt_integral_log_gaussianTail (hmem.mono hm) (hmem.mono hσ)
    (ContinuousAt.div continuousAt_const (by fun_prop) (by positivity))
    (ContinuousAt.div continuousAt_const (by fun_prop) (by positivity))
  have e (x z : ℝ) : (τ - √x * z) / √(ρ - x) = τ / √(ρ - x) + -√x / √(ρ - x) * z := by ring
  simp only [e]
  refine h.congr_deriv ?_
  have hI := one_add_sq_mul_integral_id_mul_gaussianPDFReal_div_measureReal_Ici
    (τ / √(ρ - q)) (-√q / √(ρ - q))
  obtain ⟨hi, hzi, -⟩ := integrable_gaussianPDFReal_div_measureReal_Ici_comp
    (τ / √(ρ - q)) (-√q / √(ρ - q))
  have hv := Real.sq_sqrt (sub_pos.2 hqρ).le
  have hq2 := Real.sq_sqrt hq.le
  rw [integral_congr_ae (g := fun z =>
      -(τ / (2 * √(ρ - q) ^ 3)) * mills(τ / √(ρ - q) + -√q / √(ρ - q) * z) +
        -(-ρ / (2 * √q * √(ρ - q) ^ 3)) * (z * mills(τ / √(ρ - q) + -√q / √(ρ - q) * z)))
      (.of_forall fun z => by ring), integral_add (hi.const_mul _) (hzi.const_mul _),
    integral_const_mul, integral_const_mul]
  have hρ : ρ = √(ρ - q) ^ 2 + √q ^ 2 := by rw [hv, hq2, sub_add_cancel]
  generalize ∫ z, z * mills(τ / √(ρ - q) + -√q / √(ρ - q) * z) ∂gaussianReal 0 1 = J at hI ⊢
  generalize ∫ z, mills(τ / √(ρ - q) + -√q / √(ρ - q) * z) ^ 2 ∂gaussianReal 0 1 = I at hI ⊢
  generalize ∫ z, mills(τ / √(ρ - q) + -√q / √(ρ - q) * z) ∂gaussianReal 0 1 = I₁ at hI ⊢
  clear hi hzi h
  generalize √(ρ - q) = s at *
  generalize √q = t at *
  rw [← hv, hρ]
  field_simp at hI ⊢
  linear_combination hI

/-- **The derivative of the mean log tail in the radius:** the `ρ`-derivative of
`𝔼 log ℙ(ξ ≥ v)` with `v = (τ - √q z) / √(ρ - q)` is `𝔼 [v A v] / (2 (ρ - q))`. -/
theorem hasDerivAt_integral_log_gaussianTail_radius (τ : ℝ) {q ρ : ℝ} (hqρ : q < ρ) :
    HasDerivAt (fun ρ => ∫ z, Real.log ((gaussianReal 0 1).real
        (Ici ((τ - √q * z) / √(ρ - q)))) ∂gaussianReal 0 1)
      ((∫ z, (τ - √q * z) / √(ρ - q) * mills((τ - √q * z) / √(ρ - q)) ∂gaussianReal 0 1) /
        (2 * (ρ - q))) ρ := by
  have hs := sub_pos.2 hqρ
  have h0 := (Real.sqrt_pos.2 hs).ne'
  have hd (a : ℝ) : ∀ᶠ x in 𝓝 ρ, HasDerivAt (fun x => a / √(x - q))
      (-(a / √(x - q)) / (2 * (x - q))) x := by
    filter_upwards [eventually_gt_nhds hqρ] with x hx
    have hx := sub_pos.2 hx
    have h1 := (Real.sqrt_pos.2 hx).ne'
    refine ((hasDerivAt_const x a).div (((hasDerivAt_id x).sub_const q).sqrt hx.ne')
      h1).congr_deriv ?_
    simp only [id_eq]
    rw [Real.sq_sqrt hx.le]
    field_simp
    ring
  have h1 : ContinuousAt (fun x => √(x - q)) ρ := by fun_prop
  have h2 : ContinuousAt (fun x => 2 * (x - q)) ρ := by fun_prop
  have hc (a : ℝ) : ContinuousAt (fun x => -(a / √(x - q)) / (2 * (x - q))) ρ :=
    (continuousAt_const.div h1 h0).neg.div h2 (by positivity)
  have h := hasDerivAt_integral_log_gaussianTail (hd τ) (hd (-√q)) (hc τ) (hc (-√q))
  have e (x z : ℝ) : (τ - √q * z) / √(x - q) = τ / √(x - q) + -√q / √(x - q) * z := by ring
  simp only [e]
  refine h.congr_deriv ?_
  rw [← integral_div]
  exact integral_congr_ae (.of_forall fun z => by ring)

end ProbabilityTheory

open ProbabilityTheory in
/-- The mean square of the inverse Mills ratio at `(τ - √q z) / √(ρ - q)` is continuous in `τ`,
`q` and `ρ` where `q < ρ`. -/
theorem ContinuousOn.integral_sq_gaussianPDFReal_div_measureReal_Ici_overlap {X : Type*}
    [TopologicalSpace X] {s : Set X} {τ q ρ : X → ℝ} (hτ : ContinuousOn τ s)
    (hq : ContinuousOn q s) (hρ : ContinuousOn ρ s) (hqρ : ∀ x ∈ s, q x < ρ x) :
    ContinuousOn (fun x => ∫ z, (gaussianPDFReal 0 1 ((τ x - √(q x) * z) / √(ρ x - q x)) /
      (gaussianReal 0 1).real (Ici ((τ x - √(q x) * z) / √(ρ x - q x)))) ^ 2
        ∂gaussianReal 0 1) s := by
  obtain ⟨K, hK⟩ := exists_abs_sq_gaussianPDFReal_div_measureReal_Ici_le
  exact hτ.integral_comp_gaussianReal_overlap hq hρ hqρ
    (continuous_gaussianPDFReal_div_measureReal_Ici.pow 2) fun v => (hK v).1

open ProbabilityTheory in
/-- The mean of `v A v` at `v = (τ - √q z) / √(ρ - q)`, where `A` is the inverse Mills ratio, is
continuous in `τ`, `q` and `ρ` where `q < ρ`. -/
theorem ContinuousOn.integral_mul_gaussianPDFReal_div_measureReal_Ici_overlap {X : Type*}
    [TopologicalSpace X] {s : Set X} {τ q ρ : X → ℝ} (hτ : ContinuousOn τ s)
    (hq : ContinuousOn q s) (hρ : ContinuousOn ρ s) (hqρ : ∀ x ∈ s, q x < ρ x) :
    ContinuousOn (fun x => ∫ z, (τ x - √(q x) * z) / √(ρ x - q x) *
      (gaussianPDFReal 0 1 ((τ x - √(q x) * z) / √(ρ x - q x)) /
        (gaussianReal 0 1).real (Ici ((τ x - √(q x) * z) / √(ρ x - q x))))
          ∂gaussianReal 0 1) s := by
  obtain ⟨C, hC0, hC⟩ := exists_gaussianPDFReal_div_measureReal_Ici_le
  refine hτ.integral_comp_gaussianReal_overlap hq hρ hqρ
    (continuous_id.mul continuous_gaussianPDFReal_div_measureReal_Ici) (C := C + 1) (k := 2)
    fun v => ?_
  rw [Pi.mul_apply, id_eq, norm_mul, Real.norm_eq_abs,
    Real.norm_of_nonneg (gaussianPDFReal_div_measureReal_Ici_nonneg v)]
  have h := mul_le_mul_of_nonneg_left (hC v) (abs_nonneg v)
  nlinarith only [h, abs_nonneg v, mul_nonneg hC0 (abs_nonneg v), hC0, sq_nonneg |v|,
    mul_nonneg hC0 (sq_nonneg |v|)]

/-- **The derivative of the mean log tail in the overlap, up to the boundary.** For `0 ≤ q < ρ` the
formula of `ProbabilityTheory.hasDerivAt_integral_log_gaussianTail_overlap` holds for the derivative
within `[0, ∞)`; at `q = 0` this is the right derivative. -/
theorem ProbabilityTheory.hasDerivWithinAt_integral_log_gaussianTail_overlap (τ : ℝ) {q ρ : ℝ}
    (hq : 0 ≤ q) (hqρ : q < ρ) :
    HasDerivWithinAt (fun q => ∫ z, Real.log ((gaussianReal 0 1).real
        (Ici ((τ - √q * z) / √(ρ - q)))) ∂gaussianReal 0 1)
      (-(∫ z, (gaussianPDFReal 0 1 ((τ - √q * z) / √(ρ - q)) /
        (gaussianReal 0 1).real (Ici ((τ - √q * z) / √(ρ - q)))) ^ 2 ∂gaussianReal 0 1) /
          (2 * (ρ - q))) (Ici 0) q := by
  rcases hq.eq_or_lt with rfl | hq0
  · have hd (r : ℝ) (hr : r ∈ Ioo 0 ρ) := hasDerivAt_integral_log_gaussianTail_overlap τ hr.1 hr.2
    have hc : ContinuousOn (fun q => ∫ z, Real.log ((gaussianReal 0 1).real
        (Ici ((τ - √q * z) / √(ρ - q)))) ∂gaussianReal 0 1) (Iio ρ) :=
      ContinuousOn.integral_log_gaussianTail_overlap (τ := fun _ => τ) (ρ := fun _ => ρ)
        continuousOn_const continuousOn_id continuousOn_const fun _ hr => hr
    have hI := (ContinuousOn.integral_sq_gaussianPDFReal_div_measureReal_Ici_overlap (s := Iio ρ)
      (τ := fun _ => τ) (ρ := fun _ => ρ) continuousOn_const continuousOn_id continuousOn_const
      fun _ hr => hr).neg.div (g := fun r => 2 * (ρ - r)) (by fun_prop)
        fun r hr => mul_ne_zero two_ne_zero (sub_pos.2 hr).ne'
    have hlim := (hI.continuousAt (isOpen_Iio.mem_nhds hqρ)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    exact hasDerivWithinAt_Ici_of_tendsto_deriv
      (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
      ((hc 0 hqρ).mono fun _ hr => hr.2) (Ioo_mem_nhdsGT hqρ)
      (hlim.congr' (eventually_of_mem (Ioo_mem_nhdsGT hqρ) fun r hr => (hd r hr).deriv.symm))
  · exact (hasDerivAt_integral_log_gaussianTail_overlap τ hq0 hqρ).hasDerivWithinAt
