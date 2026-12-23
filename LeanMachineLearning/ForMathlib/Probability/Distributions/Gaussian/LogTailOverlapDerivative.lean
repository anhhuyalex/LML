/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.MillsRatio
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound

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
* `ContinuousOn.integral_sq_gaussianPDFReal_div_measureReal_Ici_overlap`: the mean square of the
  inverse Mills ratio is continuous in `τ`, `q` and `ρ`, up to the point `q = 0`.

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
  intro x hx
  have hg : √(ρ x - q x) ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 (hqρ x hx))).ne'
  have hs : ContinuousWithinAt (fun y => √(ρ y - q y)) s x := ((hρ x hx).sub (hq x hx)).sqrt
  have h := (continuous_integral_comp_add_smul_of_norm_le_pow (𝕜 := ℝ) (k := 3)
    (memLp_id_gaussianReal (μ := 0) (v := 1) 3)
    (f := fun v => (gaussianPDFReal 0 1 v / (gaussianReal 0 1).real (Ici v)) ^ 2)
    (continuous_iff_continuousAt.2 fun v =>
      (hasDerivAt_gaussianPDFReal_div_measureReal_Ici v _ fun _ => rfl).1.continuousAt.pow 2)
    fun v => (hK v).1).continuousAt.comp_continuousWithinAt
      (ContinuousWithinAt.prodMk ((hτ x hx).div hs hg) ((hq x hx).sqrt.neg.div hs hg))
  simpa only [Function.comp_def, id_eq, smul_eq_mul, sub_eq_add_neg, add_div, div_mul_eq_mul_div,
    neg_mul, neg_div, Pi.div_apply, Pi.neg_apply] using h
