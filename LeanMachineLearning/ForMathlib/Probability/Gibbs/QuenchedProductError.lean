/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AddConst
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The product error in a sum rule with two order parameters

In an interpolation with adaptive slopes `q` and `r` the derivative of the free energy is

`r (ρ - q) / 2 + 𝔼⟨(S₁₂ - r) (R₁₂ - q)⟩ / 2 - 𝔼⟨S₁₁ (R₁₁ - ρ)⟩ / 2 + r 𝔼(⟨R₁₁⟩ - ρ) / 2`,

where `S₁₂` and `R₁₂` are functions of two replicas, and `S₁₁` and `R₁₁` are functions of one
replica. If `R₁₂` and `R₁₁` concentrate, `S₁₂` and `S₁₁` are bounded, and `𝔼⟨R₁₁⟩ = ρ`, then this is
`r (ρ - q) / 2 + (𝔼⟨S₁₂⟩ - r) (𝔼⟨R₁₂⟩ - q) / 2` up to a small error. No concentration of `S₁₂` or
`S₁₁` is used.

The Gibbs measures are arbitrary probability measures which depend on the disorder, and the law
for the functions of two replicas need not be a product.

## Main results

* `ProbabilityTheory.integral_sum_rule_eq`: the derivative as a polynomial in `q` and `r`, whose
  coefficients are six disorder averages of Gibbs averages.
* `ProbabilityTheory.abs_integral_integral_mul_sub_le`: the covariance of a bounded observable and
  an observable which concentrates.
* `ProbabilityTheory.abs_integral_sum_rule_sub_product_le`: the product error.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω X Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Z]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The derivative in a sum rule as a polynomial in the slopes.** The coefficients are the
disorder averages of `S₁₂ R₁₂`, `S₁₂`, `R₁₂`, `S₁₁ R₁₁`, `S₁₁` and `R₁₁`. -/
theorem integral_sum_rule_eq {G : Ω → Measure X}
    {G₂ : Ω → Measure Z} [∀ ω, IsProbabilityMeasure (G₂ ω)] {S₁₂ R₁₂ : Ω → Z → ℝ}
    {S₁₁ R₁₁ : Ω → X → ℝ}
    (hSR : (∀ ω, Integrable (fun z => S₁₂ ω z * R₁₂ ω z) (G₂ ω)) ∧
      Integrable (fun ω => ∫ z, S₁₂ ω z * R₁₂ ω z ∂G₂ ω) P)
    (hS : (∀ ω, Integrable (S₁₂ ω) (G₂ ω)) ∧ Integrable (fun ω => ∫ z, S₁₂ ω z ∂G₂ ω) P)
    (hR : (∀ ω, Integrable (R₁₂ ω) (G₂ ω)) ∧ Integrable (fun ω => ∫ z, R₁₂ ω z ∂G₂ ω) P)
    (hSR' : (∀ ω, Integrable (fun x => S₁₁ ω x * R₁₁ ω x) (G ω)) ∧
      Integrable (fun ω => ∫ x, S₁₁ ω x * R₁₁ ω x ∂G ω) P)
    (hS' : (∀ ω, Integrable (S₁₁ ω) (G ω)) ∧ Integrable (fun ω => ∫ x, S₁₁ ω x ∂G ω) P)
    (hR' : (∀ ω, Integrable (R₁₁ ω) (G ω)) ∧ Integrable (fun ω => ∫ x, R₁₁ ω x ∂G ω) P)
    (q r ρ : ℝ) :
    ∫ ω, (r * (ρ - q) / 2 + (1 / 2 * (∫ z, (S₁₂ ω z - r) * (R₁₂ ω z - q) ∂G₂ ω) -
        1 / 2 * (∫ x, S₁₁ ω x * (R₁₁ ω x - ρ) ∂G ω) + r / 2 * ((∫ x, R₁₁ ω x ∂G ω) - ρ))) ∂P =
      r * (ρ - q) / 2 + (1 / 2 * ((∫ ω, ∫ z, S₁₂ ω z * R₁₂ ω z ∂G₂ ω ∂P) -
          q * (∫ ω, ∫ z, S₁₂ ω z ∂G₂ ω ∂P) - r * (∫ ω, ∫ z, R₁₂ ω z ∂G₂ ω ∂P) + r * q) -
        1 / 2 * ((∫ ω, ∫ x, S₁₁ ω x * R₁₁ ω x ∂G ω ∂P) - ρ * ∫ ω, ∫ x, S₁₁ ω x ∂G ω ∂P) +
        r / 2 * ((∫ ω, ∫ x, R₁₁ ω x ∂G ω ∂P) - ρ)) := by
  have e1 (ω) : ∫ z, (S₁₂ ω z - r) * (R₁₂ ω z - q) ∂G₂ ω = (∫ z, S₁₂ ω z * R₁₂ ω z ∂G₂ ω) -
      q * (∫ z, S₁₂ ω z ∂G₂ ω) - r * (∫ z, R₁₂ ω z ∂G₂ ω) + r * q := by
    have i1 := (hS.1 ω).const_mul q
    have i2 : Integrable (fun z => S₁₂ ω z * R₁₂ ω z - q * S₁₂ ω z) (G₂ ω) := (hSR.1 ω).sub i1
    have i3 : Integrable (fun z => S₁₂ ω z * R₁₂ ω z - q * S₁₂ ω z - r * R₁₂ ω z) (G₂ ω) :=
      i2.sub ((hR.1 ω).const_mul r)
    have e (z) : (S₁₂ ω z - r) * (R₁₂ ω z - q) =
        S₁₂ ω z * R₁₂ ω z - q * S₁₂ ω z - r * R₁₂ ω z + r * q := by ring
    simp only [e]
    rw [integral_add_const_of_isProbabilityMeasure _ _ _ i3,
      integral_sub i2 ((hR.1 ω).const_mul r), integral_sub (hSR.1 ω) i1]
    simp only [integral_const_mul]
  have e2 (ω) : ∫ x, S₁₁ ω x * (R₁₁ ω x - ρ) ∂G ω = (∫ x, S₁₁ ω x * R₁₁ ω x ∂G ω) -
      ρ * ∫ x, S₁₁ ω x ∂G ω := by
    rw [integral_congr_ae (g := fun x => S₁₁ ω x * R₁₁ ω x - ρ * S₁₁ ω x)
      (ae_of_all _ fun z => by ring), integral_sub (hSR'.1 ω) ((hS'.1 ω).const_mul ρ),
      integral_const_mul]
  simp only [e1, e2]
  let F : Fin 6 → Ω → ℝ := ![fun ω => ∫ z, S₁₂ ω z * R₁₂ ω z ∂G₂ ω, fun ω => ∫ z, S₁₂ ω z ∂G₂ ω,
    fun ω => ∫ z, R₁₂ ω z ∂G₂ ω, fun ω => ∫ x, S₁₁ ω x * R₁₁ ω x ∂G ω, fun ω => ∫ x, S₁₁ ω x ∂G ω,
    fun ω => ∫ x, R₁₁ ω x ∂G ω]
  let a : Fin 6 → ℝ := ![1 / 2, -(q / 2), -(r / 2), -(1 / 2), ρ / 2, r / 2]
  have hF (i) : Integrable (F i) P := by
    fin_cases i
    exacts [hSR.2, hS.2, hR.2, hSR'.2, hS'.2, hR'.2]
  have h : ∫ ω, (∑ i, a i * F i ω) ∂P = ∑ i, a i * ∫ ω, F i ω ∂P := by
    rw [integral_finsetSum _ fun i _ => (hF i).const_mul _]
    simp only [integral_const_mul]
  have h2 := congrArg (fun y => (r * (ρ - q) / 2 + r * q / 2 - r * ρ / 2) + y) h
  rw [← integral_const_add_of_isProbabilityMeasure] at h2
  · simp only [Fin.sum_univ_six, F, a, Matrix.cons_val] at h2
    refine (integral_congr_ae (ae_of_all _ fun ω => ?_)).trans (h2.trans ?_) <;> ring
  · exact integrable_finsetSum _ fun i _ => (hF i).const_mul _

/-- **Covariance with an observable which concentrates.** If `|f| ≤ B`, and the mean of `(g - c)²`
is at most `δ`, then the mean of `f g` is `c` times the mean of `f`, up to `B √δ`. -/
theorem abs_integral_integral_mul_sub_le {G : Ω → Measure Z} [∀ ω, IsProbabilityMeasure (G ω)]
    {f g : Ω → Z → ℝ} {B c δ : ℝ} (hB : 0 ≤ B) (hfB : ∀ ω z, |f ω z| ≤ B)
    (hfg : (∀ ω, Integrable (fun z => f ω z * g ω z) (G ω)) ∧
      Integrable (fun ω => ∫ z, f ω z * g ω z ∂G ω) P)
    (hf : (∀ ω, Integrable (f ω) (G ω)) ∧ Integrable (fun ω => ∫ z, f ω z ∂G ω) P)
    (hg : ∀ ω, MemLp (fun z => g ω z - c) 2 (G ω))
    (hgi : Integrable (fun ω => ∫ z, (g ω z - c) ^ 2 ∂G ω) P)
    (hδ : ∫ ω, ∫ z, (g ω z - c) ^ 2 ∂G ω ∂P ≤ δ) :
    |∫ ω, ∫ z, f ω z * g ω z ∂G ω ∂P - (∫ ω, ∫ z, f ω z ∂G ω ∂P) * c| ≤ B * √δ := by
  have e (ω) : ∫ z, f ω z * (g ω z - c) ∂G ω = ∫ z, f ω z * g ω z ∂G ω - (∫ z, f ω z ∂G ω) * c := by
    simp only [mul_sub]
    rw [integral_sub (hfg.1 ω) ((hf.1 ω).mul_const c), integral_mul_const]
  rw [← integral_mul_const, ← integral_sub hfg.2 (hf.2.mul_const c)]
  simp only [← e]
  exact norm_integral_integral_le_mul_sqrt_of_norm_le (E := ℝ) (P := P) (μ := G)
    (F := fun ω z => f ω z * (g ω z - c)) (U := fun ω z => |g ω z - c|)
    (fun ω => (hg ω).abs) (by simpa only [sq_abs] using hgi) hB (by simpa only [sq_abs] using hδ)
    fun ω z => (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right (hfB ω z) (abs_nonneg _))

/-- **The product error.** Let `|S₁₂| ≤ B` and `|S₁₁| ≤ B`. If the mean of `R₁₁` is `ρ`, and the
mean squares of `R₁₁ - ρ` and of `R₁₂ - 𝔼⟨R₁₂⟩` are at most `δ`, then the derivative in the sum rule
is `r (ρ - q) / 2 + (𝔼⟨S₁₂⟩ - r) (𝔼⟨R₁₂⟩ - q) / 2`, up to `B √δ`. The error does not depend on the
slopes `q` and `r`. -/
theorem abs_integral_sum_rule_sub_product_le {G : Ω → Measure X} [∀ ω, IsProbabilityMeasure (G ω)]
    {G₂ : Ω → Measure Z} [∀ ω, IsProbabilityMeasure (G₂ ω)] {S₁₂ R₁₂ : Ω → Z → ℝ}
    {S₁₁ R₁₁ : Ω → X → ℝ} {B δ ρ R : ℝ} (hB : 0 ≤ B) (hSB : ∀ ω z, |S₁₂ ω z| ≤ B)
    (hSB' : ∀ ω x, |S₁₁ ω x| ≤ B)
    (hSR : (∀ ω, Integrable (fun z => S₁₂ ω z * R₁₂ ω z) (G₂ ω)) ∧
      Integrable (fun ω => ∫ z, S₁₂ ω z * R₁₂ ω z ∂G₂ ω) P)
    (hS : (∀ ω, Integrable (S₁₂ ω) (G₂ ω)) ∧ Integrable (fun ω => ∫ z, S₁₂ ω z ∂G₂ ω) P)
    (hR : (∀ ω, Integrable (R₁₂ ω) (G₂ ω)) ∧ Integrable (fun ω => ∫ z, R₁₂ ω z ∂G₂ ω) P)
    (hSR' : (∀ ω, Integrable (fun x => S₁₁ ω x * R₁₁ ω x) (G ω)) ∧
      Integrable (fun ω => ∫ x, S₁₁ ω x * R₁₁ ω x ∂G ω) P)
    (hS' : (∀ ω, Integrable (S₁₁ ω) (G ω)) ∧ Integrable (fun ω => ∫ x, S₁₁ ω x ∂G ω) P)
    (hR' : (∀ ω, Integrable (R₁₁ ω) (G ω)) ∧ Integrable (fun ω => ∫ x, R₁₁ ω x ∂G ω) P)
    (hρ : ∫ ω, ∫ x, R₁₁ ω x ∂G ω ∂P = ρ) (hRe : ∫ ω, ∫ z, R₁₂ ω z ∂G₂ ω ∂P = R)
    (h₁ : ∀ ω, MemLp (fun x => R₁₁ ω x - ρ) 2 (G ω))
    (h₁i : Integrable (fun ω => ∫ x, (R₁₁ ω x - ρ) ^ 2 ∂G ω) P)
    (h₁δ : ∫ ω, ∫ x, (R₁₁ ω x - ρ) ^ 2 ∂G ω ∂P ≤ δ)
    (h₂ : ∀ ω, MemLp (fun z => R₁₂ ω z - R) 2 (G₂ ω))
    (h₂i : Integrable (fun ω => ∫ z, (R₁₂ ω z - R) ^ 2 ∂G₂ ω) P)
    (h₂δ : ∫ ω, ∫ z, (R₁₂ ω z - R) ^ 2 ∂G₂ ω ∂P ≤ δ) (q r : ℝ) :
    |(∫ ω, (r * (ρ - q) / 2 + (1 / 2 * (∫ z, (S₁₂ ω z - r) * (R₁₂ ω z - q) ∂G₂ ω) -
        1 / 2 * (∫ x, S₁₁ ω x * (R₁₁ ω x - ρ) ∂G ω) + r / 2 * ((∫ x, R₁₁ ω x ∂G ω) - ρ))) ∂P) -
      (1 / 2 * r * (ρ - q) + 1 / 2 * ((∫ ω, ∫ z, S₁₂ ω z ∂G₂ ω ∂P) - r) * (R - q))| ≤ B * √δ := by
  have k1 := abs_le.1 (abs_integral_integral_mul_sub_le hB hSB hSR hS h₂ h₂i h₂δ)
  have k2 := abs_le.1 (abs_integral_integral_mul_sub_le hB hSB' hSR' hS' h₁ h₁i h₁δ)
  rw [integral_sum_rule_eq hSR hS hR hSR' hS' hR', hρ, hRe]
  exact abs_le.2 ⟨by linarith only [k1.1, k2.2], by linarith only [k1.2, k2.1]⟩

end ProbabilityTheory
