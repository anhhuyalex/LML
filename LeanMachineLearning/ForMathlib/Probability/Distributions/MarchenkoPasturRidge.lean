/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.Ridge.RidgeSelfConsistent
import LeanMachineLearning.ForMathlib.Probability.Distributions.MarchenkoPastur
public import TauCeti.Probability.Distributions.MarchenkoPastur.Basic
import Mathlib.Combinatorics.Matroid.Init

/-!
# Ridge regression integrals against the Marchenko–Pastur law

For an isotropic design with sample ratio `α` (observations per dimension), the spectrum of the
normalised Gram matrix is `α s` with `s` distributed by the Marchenko–Pastur law of ratio `α⁻¹`.
The integrals appearing in the bias and variance of ridge regression have closed forms in the
solution `ν` of the self-consistent equation `α ν - λ = ν / (1 + ν)`.

## Main results

* `ProbabilityTheory.integral_inv_mul_add_marchenkoPastur_inv`: `∫ (α s + λ)⁻¹ = ν / (λ (1 + ν))`.
* `ProbabilityTheory.sq_mul_integral_inv_sq_mul_add_marchenkoPastur_inv`: the bias integral
  `λ² ∫ (α s + λ)⁻²`.
* `ProbabilityTheory.integral_mul_div_sq_mul_add_marchenkoPastur_inv`: the variance integral
  `∫ α s (α s + λ)⁻²`.
-/

public section

open MeasureTheory Set Filter TauCeti.Probability
open scoped Topology

namespace ProbabilityTheory

variable {α lam ν : ℝ}

/-- The solution of `α ν - λ = ν / (1 + ν)` in closed form. -/
theorem eq_of_mul_sub_eq_div_one_add (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν)
    (h : α * ν - lam = ν / (1 + ν)) :
    ν = (lam + 1 - α + √((lam + 1 - α) ^ 2 + 4 * α * lam)) / (2 * α) := by
  refine (ridge_selfConsistent_dirac_one_iff hα hlam hν).1 ?_
  rw [integral_dirac, h]
  ring

/-- **The first ridge integral** of an isotropic design. -/
theorem integral_inv_mul_add_marchenkoPastur_inv (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν)
    (h : α * ν - lam = ν / (1 + ν)) :
    ∫ s, (α * s + lam)⁻¹ ∂marchenkoPastur α.toNNReal⁻¹ = ν / (lam * (1 + ν)) := by
  have hcongr : (fun s => (α * s + lam)⁻¹) = fun s => α⁻¹ * (s + lam / α)⁻¹ := by
    funext s
    rw [← mul_inv, mul_add, mul_div_cancel₀ _ hα.ne']
  have hsqrt : √((lam / α + 1 + α⁻¹) ^ 2 - 4 * α⁻¹) = √((lam + 1 - α) ^ 2 + 4 * α * lam) / α := by
    rw [show (lam / α + 1 + α⁻¹) ^ 2 - 4 * α⁻¹ = ((lam + 1 - α) ^ 2 + 4 * α * lam) / α ^ 2 by
      field_simp; ring, Real.sqrt_div' _ (sq_nonneg α), Real.sqrt_sq hα.le]
  have h2 : ν / (1 + ν) = (1 - α - lam + √((lam + 1 - α) ^ 2 + 4 * α * lam)) / 2 := by
    rw [← h, eq_of_mul_sub_eq_div_one_add hα hlam hν h]
    field_simp
    ring
  rw [hcongr, integral_const_mul,
    integral_inv_add_marchenkoPastur (inv_pos.2 (Real.toNNReal_pos.2 hα)) (div_pos hlam hα),
    NNReal.coe_inv, Real.coe_toNNReal α hα.le, hsqrt,
    mul_comm lam (1 + ν), ← div_div ν (1 + ν) lam, h2]
  field_simp
  ring

/-- The solution of the self-consistent equation is differentiable in the penalty. -/
theorem hasDerivAt_ridge_isotropic (hα : 0 < α) (hlam : 0 < lam) {ν : ℝ → ℝ}
    (hν : ∀ l, 0 < l → 0 < ν l) (h : ∀ l, 0 < l → α * ν l - l = ν l / (1 + ν l)) :
    HasDerivAt ν (α - ((1 + ν lam) ^ 2)⁻¹)⁻¹ lam ∧ α - ((1 + ν lam) ^ 2)⁻¹ ≠ 0 := by
  have h0 := hν lam hlam
  have h1 : 1 + ν lam ≠ 0 := (add_pos one_pos h0).ne'
  have hne : α - ((1 + ν lam) ^ 2)⁻¹ ≠ 0 := by
    have hlt : ((1 + ν lam) ^ 2)⁻¹ < α := by
      have h2 : (1 + ν lam)⁻¹ < α := by
        rw [inv_eq_one_div, div_lt_iff₀ (add_pos one_pos h0)]
        have := h lam hlam
        rw [eq_div_iff h1] at this
        nlinarith [mul_pos hlam (add_pos one_pos h0)]
      refine lt_of_le_of_lt (inv_anti₀ (add_pos one_pos h0) ?_) h2
      exact le_self_pow₀ (by linarith) two_ne_zero
    exact (sub_pos.2 hlt).ne'
  have hcont : ContinuousAt ν lam := by
    have hc : ContinuousAt
        (fun l => (l + 1 - α + √((l + 1 - α) ^ 2 + 4 * α * l)) / (2 * α)) lam := by fun_prop
    refine hc.congr ?_
    filter_upwards [Ioi_mem_nhds hlam] with l hl
    exact (eq_of_mul_sub_eq_div_one_add hα hl (hν l hl) (h l hl)).symm
  have hf : HasDerivAt (fun v => α * v - v / (1 + v)) (α - ((1 + ν lam) ^ 2)⁻¹) (ν lam) := by
    refine (((hasDerivAt_id' (ν lam)).const_mul α).sub
      ((hasDerivAt_id' (ν lam)).div ((hasDerivAt_id' (ν lam)).const_add 1) h1)).congr_deriv ?_
    field_simp
    ring
  refine ⟨hf.of_local_left_inverse hcont hne ?_, hne⟩
  filter_upwards [Ioi_mem_nhds hlam] with l hl
  rw [← h l hl]
  ring

/-- Differentiating `∫ (α s + λ)⁻¹` under the integral sign. -/
theorem hasDerivAt_integral_inv_mul_add {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ s ∂μ, 0 ≤ s) (hα : 0 ≤ α) (hlam : 0 < lam) :
    HasDerivAt (fun l => ∫ s, (α * s + l)⁻¹ ∂μ) (-∫ s, ((α * s + lam) ^ 2)⁻¹ ∂μ) lam := by
  have hbound : ∀ᵐ s ∂μ, ∀ l ∈ Ioi (lam / 2), lam / 2 ≤ α * s + l := by
    filter_upwards [hμ] with s hs l (hl : lam / 2 < l)
    linarith [mul_nonneg hα hs]
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := μ)
    (F := fun l s => (α * s + l)⁻¹) (F' := fun l s => -((α * s + l) ^ 2)⁻¹)
    (bound := fun _ => ((lam / 2) ^ 2)⁻¹) (s := Ioi (lam / 2))
    (Ioi_mem_nhds (by linarith))
    (Eventually.of_forall fun l =>
      (by fun_prop : Measurable fun s : ℝ => (α * s + l)⁻¹).aestronglyMeasurable)
    (Integrable.of_bound
      (by fun_prop : Measurable fun s : ℝ => (α * s + lam)⁻¹).aestronglyMeasurable (lam / 2)⁻¹ (by
      filter_upwards [hbound] with s hs
      have := hs lam (mem_Ioi.2 (half_lt_self hlam))
      rw [norm_inv, Real.norm_of_nonneg (by linarith)]
      exact inv_anti₀ (by linarith) this))
    (by fun_prop : Measurable fun s : ℝ => -((α * s + lam) ^ 2)⁻¹).aestronglyMeasurable
    (by
      filter_upwards [hbound] with s hs l hl
      have := hs l hl
      rw [norm_neg, norm_inv, Real.norm_of_nonneg (sq_nonneg _)]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) this 2))
    (integrable_const _)
    (by
      filter_upwards [hbound] with s hs l hl
      have h0 : α * s + l ≠ 0 := by have := hs l hl; linarith
      exact (((hasDerivAt_id' l).const_add (α * s)).inv h0).congr_deriv (by ring))
  rw [integral_neg] at h
  exact h.2

/-- The second ridge integral of an isotropic design. -/
private theorem integral_inv_sq_marchenkoPastur_inv (hα : 0 < α) (hlam : 0 < lam) {ν : ℝ → ℝ}
    (hν : ∀ l, 0 < l → 0 < ν l) (h : ∀ l, 0 < l → α * ν l - l = ν l / (1 + ν l)) :
    ∫ s, ((α * s + lam) ^ 2)⁻¹ ∂marchenkoPastur α.toNNReal⁻¹ =
      ν lam / (lam ^ 2 * (1 + ν lam)) -
        (α - ((1 + ν lam) ^ 2)⁻¹)⁻¹ / (lam * (1 + ν lam) ^ 2) := by
  have h1 : 1 + ν lam ≠ 0 := (add_pos one_pos (hν lam hlam)).ne'
  have hd := (hasDerivAt_ridge_isotropic hα hlam hν h).1
  have hI := hasDerivAt_integral_inv_mul_add (μ := marchenkoPastur α.toNNReal⁻¹)
    ((ae_mem_Icc_zero_marchenkoPastur _).mono fun s hs => hs.1) hα.le hlam
  have hG := hd.div ((hasDerivAt_id' lam).mul (hd.const_add 1)) (mul_ne_zero hlam.ne' h1)
  have heq : (fun l => ∫ s, (α * s + l)⁻¹ ∂marchenkoPastur α.toNNReal⁻¹) =ᶠ[𝓝 lam]
      fun l => ν l / (l * (1 + ν l)) := by
    filter_upwards [Ioi_mem_nhds hlam] with l hl
    exact integral_inv_mul_add_marchenkoPastur_inv hα hl (hν l hl) (h l hl)
  have := hI.unique (hG.congr_of_eventuallyEq heq)
  rw [← neg_neg (∫ s, _ ∂_), this]
  simp only [Pi.mul_apply]
  field_simp
  ring

/-- **The bias integral** of ridge regression with an isotropic design, equation (7.15) of the
Loureiro notes. Here `ν` solves `α ν - λ = ν / (1 + ν)` for every penalty. -/
theorem sq_mul_integral_inv_sq_mul_add_marchenkoPastur_inv (hα : 0 < α) (hlam : 0 < lam)
    {ν : ℝ → ℝ} (hν : ∀ l, 0 < l → 0 < ν l)
    (h : ∀ l, 0 < l → α * ν l - l = ν l / (1 + ν l)) :
    lam ^ 2 * ∫ s, ((α * s + lam) ^ 2)⁻¹ ∂marchenkoPastur α.toNNReal⁻¹ =
      α * ν lam ^ 2 / ((1 + ν lam) ^ 2 * (α - ((1 + ν lam) ^ 2)⁻¹)) := by
  have h1 : 1 + ν lam ≠ 0 := (add_pos one_pos (hν lam hlam)).ne'
  have hne := (hasDerivAt_ridge_isotropic hα hlam hν h).2
  have hl : lam = α * ν lam - ν lam / (1 + ν lam) := by linarith [h lam hlam]
  have hD : α * (1 + ν lam) ^ 2 - 1 ≠ 0 := by
    intro h0
    refine hne ?_
    field_simp
    linear_combination h0
  rw [integral_inv_sq_marchenkoPastur_inv hα hlam hν h]
  have key : lam ^ 2 * (ν lam / (lam ^ 2 * (1 + ν lam)) -
      (α - ((1 + ν lam) ^ 2)⁻¹)⁻¹ / (lam * (1 + ν lam) ^ 2)) =
      ν lam / (1 + ν lam) - lam * (α - ((1 + ν lam) ^ 2)⁻¹)⁻¹ / (1 + ν lam) ^ 2 := by
    field_simp
  rw [key]
  clear key hne
  generalize ν lam = v at h1 hl hD ⊢
  subst hl
  rw [show α - ((1 + v) ^ 2)⁻¹ = (α * (1 + v) ^ 2 - 1) / (1 + v) ^ 2 by field_simp]
  have hD' : -1 + v * α * 2 + v ^ 2 * α + α ≠ 0 := fun h0 => hD (by linear_combination h0)
  field_simp
  ring_nf
  field_simp
  ring

/-- **The variance integral** of ridge regression with an isotropic design, equation (7.16) of the
Loureiro notes. -/
theorem integral_mul_div_sq_mul_add_marchenkoPastur_inv (hα : 0 < α) (hlam : 0 < lam)
    {ν : ℝ → ℝ} (hν : ∀ l, 0 < l → 0 < ν l)
    (h : ∀ l, 0 < l → α * ν l - l = ν l / (1 + ν l)) :
    ∫ s, α * s / (α * s + lam) ^ 2 ∂marchenkoPastur α.toNNReal⁻¹ =
      ((1 + ν lam) ^ 2)⁻¹ / (α - ((1 + ν lam) ^ 2)⁻¹) := by
  have h1 : 1 + ν lam ≠ 0 := (add_pos one_pos (hν lam hlam)).ne'
  have hpos : ∀ᵐ s ∂marchenkoPastur α.toNNReal⁻¹, lam ≤ α * s + lam :=
    (ae_mem_Icc_zero_marchenkoPastur _).mono fun s hs => le_add_of_nonneg_left (mul_nonneg hα.le
      hs.1)
  have hi1 : Integrable (fun s => (α * s + lam)⁻¹) (marchenkoPastur α.toNNReal⁻¹) := by
    refine .of_bound (by fun_prop : Measurable fun s : ℝ => (α * s + lam)⁻¹).aestronglyMeasurable
      lam⁻¹ ?_
    filter_upwards [hpos] with s hs
    rw [norm_inv, Real.norm_of_nonneg (hlam.le.trans hs)]
    exact inv_anti₀ hlam hs
  have hi2 : Integrable (fun s => ((α * s + lam) ^ 2)⁻¹) (marchenkoPastur α.toNNReal⁻¹) := by
    refine .of_bound
      (by fun_prop : Measurable fun s : ℝ => ((α * s + lam) ^ 2)⁻¹).aestronglyMeasurable
      (lam ^ 2)⁻¹ ?_
    filter_upwards [hpos] with s hs
    rw [norm_inv, Real.norm_of_nonneg (sq_nonneg _)]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hlam.le hs 2)
  have hsplit : ∫ s, α * s / (α * s + lam) ^ 2 ∂marchenkoPastur α.toNNReal⁻¹ =
      ∫ s, ((α * s + lam)⁻¹ - lam * ((α * s + lam) ^ 2)⁻¹) ∂marchenkoPastur α.toNNReal⁻¹ := by
    refine integral_congr_ae (hpos.mono fun s hs => ?_)
    have : α * s + lam ≠ 0 := (hlam.trans_le hs).ne'
    simp only
    field_simp
    ring
  rw [hsplit, integral_sub hi1 (hi2.const_mul _), integral_const_mul,
    integral_inv_mul_add_marchenkoPastur_inv hα hlam (hν lam hlam) (h lam hlam),
    integral_inv_sq_marchenkoPastur_inv hα hlam hν h]
  have hne := (hasDerivAt_ridge_isotropic hα hlam hν h).2
  field_simp
  ring

end ProbabilityTheory
