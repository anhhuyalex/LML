/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.Ridge.RidgeSelfConsistent
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The effective regularisation as a function of the penalty

The solution `ν` of `α ν - λ = ν ∫ s / (s + ν) ∂μ(s)` depends differentiably on the penalty `λ`,
with `ν' = 1 / (α - ∫ (s / (s + ν))² ∂μ)`.

## Main results

* `MeasureTheory.hasDerivAt_mul_integral_div_add`
* `MeasureTheory.continuousAt_of_ridge_selfConsistent`
* `MeasureTheory.hasDerivAt_of_ridge_selfConsistent`
-/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace MeasureTheory

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {α lam ν : ℝ}

/-- The derivative of `t ↦ t ∫ s / (s + t)` is `∫ (s / (s + t))²`. -/
theorem hasDerivAt_mul_integral_div_add (hμ : ∀ᵐ s ∂μ, 0 ≤ s) (hν : 0 < ν) :
    HasDerivAt (fun t => t * ∫ s, s / (s + t) ∂μ) (∫ s, (s / (s + ν)) ^ 2 ∂μ) ν := by
  have hmeas (t : ℝ) : AEStronglyMeasurable (fun s : ℝ => t * (s / (s + t))) μ :=
    (by fun_prop : Measurable fun s : ℝ => t * (s / (s + t))).aestronglyMeasurable
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (bound := fun _ => (1 : ℝ))
    (F := fun t s => t * (s / (s + t))) (F' := fun t s => (s / (s + t)) ^ 2) (x₀ := ν)
    (Ioi_mem_nhds hν) (.of_forall hmeas)
    ((integrable_div_add_of_pos (ξ := id) hμ (integrable_div_add_one hμ) hν).const_mul ν)
    (by fun_prop : Measurable fun s : ℝ => (s / (s + ν)) ^ 2).aestronglyMeasurable
    (hμ.mono fun s hs t (ht : 0 < t) => ?_) (integrable_const _)
    (hμ.mono fun s hs t (ht : 0 < t) => ?_)).2
  · simpa only [integral_const_mul] using h
  · have h0 : 0 ≤ s / (s + t) := div_nonneg hs (by positivity)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ h0 ((div_le_one (by positivity)).2 (le_add_of_nonneg_right ht.le))
  · have hne : s + t ≠ 0 := (add_pos_of_nonneg_of_pos hs ht).ne'
    have h1 : HasDerivAt (fun _ : ℝ => s) 0 t := hasDerivAt_const t s
    refine ((hasDerivAt_id' t).fun_mul
      (HasDerivAt.fun_div h1 ((hasDerivAt_id' t).const_add s) hne)).congr_deriv ?_
    field_simp
    ring

/-- The effective regularisation is monotone in the penalty. -/
theorem ridge_selfConsistent_le_of_le_penalty (hμ : ∀ᵐ s ∂μ, 0 ≤ s) {ν : ℝ → ℝ}
    (hν : ∀ l, 0 < l → 0 < ν l) (he : ∀ l, 0 < l → α * ν l - l = ν l * ∫ s, s / (s + ν l) ∂μ)
    {l l' : ℝ} (hl : 0 < l) (hll : l ≤ l') : ν l ≤ ν l' := by
  rcases hll.eq_or_lt with rfl | h
  · exact le_rfl
  exact (ridge_selfConsistent_lt_of_lt_penalty hμ (integrable_div_add_one hμ) hl.le h (hν _ hl)
    (hν _ (hl.trans h))
    (he _ hl) (he _ (hl.trans h))).le

/-- The effective regularisation depends continuously on the penalty. -/
theorem continuousAt_of_ridge_selfConsistent (hμ : ∀ᵐ s ∂μ, 0 ≤ s) {ν : ℝ → ℝ}
    (hν : ∀ l, 0 < l → 0 < ν l) (he : ∀ l, 0 < l → α * ν l - l = ν l * ∫ s, s / (s + ν l) ∂μ)
    (hlam : 0 < lam) : ContinuousAt ν lam := by
  have hmono {l l' : ℝ} (hl : 0 < l) (hll : l ≤ l') : ν l ≤ ν l' :=
    ridge_selfConsistent_le_of_le_penalty hμ hν he hl hll
  set M := ν (2 * lam) with hM
  have hM0 : 0 < M := hν _ (by linarith)
  have key {l l' : ℝ} (hl : l ∈ Icc (lam / 2) (2 * lam)) (hl' : l' ∈ Icc (lam / 2) (2 * lam))
      (hll : l ≤ l') : ν l' - ν l ≤ M / (lam / 2) * (l' - l) := by
    have hl0 : 0 < l := (half_pos hlam).trans_le hl.1
    have hl'0 : 0 < l' := (half_pos hlam).trans_le hl'.1
    rcases (hmono hl0 hll).eq_or_lt with h | h
    · rw [h, sub_self]
      exact mul_nonneg (div_nonneg hM0.le (half_pos hlam).le) (sub_nonneg.2 hll)
    have hd (t : ℝ) (ht : t ∈ Icc (ν l) (ν l')) :
        HasDerivAt (fun t => α * t - t * ∫ s, s / (s + t) ∂μ)
          (α - ∫ s, (s / (s + t)) ^ 2 ∂μ) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul α).fun_sub
        (hasDerivAt_mul_integral_div_add hμ ((hν _ hl0).trans_le ht.1))
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope _ _ h
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      fun t ht => hd t (Ioo_subset_Icc_self ht)
    have hc0 : 0 < c := (hν _ hl0).trans hc.1
    have hbound : lam / 2 / M ≤ α - ∫ s, (s / (s + c)) ^ 2 ∂μ := by
      have h1 := integral_div_add_sq_le hμ (integrable_div_add_one hμ) hc0
      have h2 : ∫ s, s / (s + c) ∂μ ≤ ∫ s, s / (s + ν l) ∂μ :=
        integral_div_add_le_integral_div_add (ξ := id) (ξ' := id) hμ (integrable_div_add_one hμ)
          .rfl (hν _ hl0) hc.1.le
      have h3 : lam / 2 / M ≤ α - ∫ s, s / (s + ν l) ∂μ := by
        have e : α - ∫ s, s / (s + ν l) ∂μ = l / ν l := by
          rw [eq_div_iff (hν _ hl0).ne']
          linear_combination he l hl0
        rw [e]
        exact div_le_div₀ hl0.le hl.1 (hν _ hl0) (hmono hl0 hl.2)
      linarith
    have e1 : α * ν l - ν l * ∫ s, s / (s + ν l) ∂μ = l := by linear_combination he l hl0
    have e2 : α * ν l' - ν l' * ∫ s, s / (s + ν l') ∂μ = l' := by linear_combination he l' hl'0
    rw [e1, e2, eq_div_iff (sub_pos.2 h).ne'] at hslope
    have h4 := mul_le_mul_of_nonneg_right hbound (sub_pos.2 h).le
    rw [hslope, div_mul_eq_mul_div, div_le_iff₀ hM0] at h4
    rw [div_mul_eq_mul_div, le_div_iff₀ (half_pos hlam)]
    linear_combination h4
  have hmem : Icc (lam / 2) (2 * lam) ∈ 𝓝 lam := Icc_mem_nhds (by linarith) (by linarith)
  have hlamI : lam ∈ Icc (lam / 2) (2 * lam) := ⟨by linarith, by linarith⟩
  have hlip : LipschitzOnWith (Real.toNNReal (M / (lam / 2))) ν (Icc (lam / 2) (2 * lam)) := by
    refine LipschitzOnWith.of_le_add_mul' _ fun a ha b hb => ?_
    have hK : 0 ≤ M / (lam / 2) := div_nonneg hM0.le (half_pos hlam).le
    rcases le_total a b with h | h
    · exact (hmono ((half_pos hlam).trans_le ha.1) h).trans
        (le_add_of_nonneg_right (mul_nonneg hK dist_nonneg))
    · have := key hb ha h
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h)]
      linarith
  exact hlip.continuousOn.continuousAt hmem

/-- **The effective regularisation is differentiable in the penalty**, with derivative
`1 / (α - ∫ (s / (s + ν))²)`. -/
theorem hasDerivAt_of_ridge_selfConsistent (hμ : ∀ᵐ s ∂μ, 0 ≤ s) {ν : ℝ → ℝ}
    (hν : ∀ l, 0 < l → 0 < ν l) (he : ∀ l, 0 < l → α * ν l - l = ν l * ∫ s, s / (s + ν l) ∂μ)
    (hlam : 0 < lam) :
    HasDerivAt ν (α - ∫ s, (s / (s + ν lam)) ^ 2 ∂μ)⁻¹ lam := by
  set Λ := fun t => α * t - t * ∫ s, s / (s + t) ∂μ with hΛ
  have hΛd (t : ℝ) (ht : 0 < t) : HasDerivAt Λ (α - ∫ s, (s / (s + t)) ^ 2 ∂μ) t := by
    simpa only [mul_one] using
      ((hasDerivAt_id' t).const_mul α).fun_sub (hasDerivAt_mul_integral_div_add hμ ht)
  have hΛν (l : ℝ) (hl : 0 < l) : Λ (ν l) = l := by
    have := he l hl
    simp only [hΛ]
    linarith
  have hpos := (div_pos hlam (hν _ hlam)).trans_le
    (div_le_sub_integral_div_add_sq hμ (integrable_div_add_one hμ) (hν _ hlam) (he _ hlam))
  refine (hΛd _ (hν _ hlam)).of_local_left_inverse (continuousAt_of_ridge_selfConsistent hμ
    hν he hlam) hpos.ne' ?_
  filter_upwards [Ioi_mem_nhds hlam] with l hl using hΛν l hl

end MeasureTheory
