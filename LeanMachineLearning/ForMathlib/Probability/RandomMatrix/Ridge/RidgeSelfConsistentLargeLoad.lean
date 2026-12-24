/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Large load asymptotics of the ridgeless self consistent equation

For a finite measure `μ` of nonnegative numbers with mean `m₁ > 0` and finite second moment `m₂`,
the positive solution `κ` of `α ∫ s / (κ + s) dμ = 1` satisfies `κ = α m₁ - m₂ / m₁ + o(1)` as
`α → ∞`. These are the first terms of the large width expansion of Appendix G.5 of
Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural networks*
(2024), (G.167)-(G.179), which posits a Laurent series for `κ` in `1 / α`.

## Main results

* `tendsto_atTop_of_ridgeless_selfConsistent`: `κ → ∞`.
* `tendsto_div_of_ridgeless_selfConsistent`: `κ / α → m₁` (G.173).
* `tendsto_sub_of_ridgeless_selfConsistent`: `κ - α m₁ → -m₂ / m₁` (G.174).
* `tendsto_sq_mul_integral_of_ridgeless_selfConsistent`: `α² ∫ (s / (κ + s))² → m₂ / m₁²`
  (G.179).
-/

public section

open MeasureTheory Filter
open scoped Topology

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {I : Type*} {l : Filter I} {α κ : I → ℝ}

private lemma integrable_div_add (hμ : ∀ᵐ s ∂μ, 0 ≤ s) {K : ℝ} (hK : 0 < K) :
    Integrable (fun s => s / (K + s)) μ := by
  refine (integrable_const (1 : ℝ)).mono'
    (measurable_id.div (measurable_const.add measurable_id)).aestronglyMeasurable ?_
  filter_upwards [hμ] with s hs
  rw [Real.norm_of_nonneg (div_nonneg hs (add_pos_of_pos_of_nonneg hK hs).le),
    div_le_one (add_pos_of_pos_of_nonneg hK hs)]
  linarith

/-- The solution of the self consistent equation diverges at large load. -/
theorem tendsto_atTop_of_ridgeless_selfConsistent (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (hm : 0 < ∫ s, s ∂μ) (hα : Tendsto α l atTop) (hκ : ∀ᶠ i in l, 0 < κ i)
    (h : ∀ᶠ i in l, α i * ∫ s, s / (κ i + s) ∂μ = 1) :
    Tendsto κ l atTop := by
  refine tendsto_atTop.2 fun K => ?_
  set K' := max K 1 with hK'
  have hK0 : 0 < K' := zero_lt_one.trans_le (le_max_right _ _)
  have hc : 0 < ∫ s, s / (K' + s) ∂μ := by
    have h0 : ∀ᵐ s ∂μ, 0 ≤ s / (K' + s) := by
      filter_upwards [hμ] with s hs
      exact div_nonneg hs (add_pos_of_pos_of_nonneg hK0 hs).le
    refine (integral_nonneg_of_ae h0).lt_of_ne' fun hz => hm.ne' (integral_eq_zero_of_ae ?_)
    filter_upwards [hμ, (integral_eq_zero_iff_of_nonneg_ae h0 (integrable_div_add hμ hK0)).1 hz]
      with s hs hsz
    exact (div_eq_zero_iff.1 hsz).resolve_right (add_pos_of_pos_of_nonneg hK0 hs).ne'
  filter_upwards [hκ, h, hα.eventually_gt_atTop (∫ s, s / (K' + s) ∂μ)⁻¹] with i hi heq hαi
  refine (le_max_left K 1).trans (le_of_not_gt fun hlt => ?_)
  have hle : ∫ s, s / (K' + s) ∂μ ≤ ∫ s, s / (κ i + s) ∂μ := by
    refine integral_mono_ae (integrable_div_add hμ hK0) (integrable_div_add hμ hi) ?_
    filter_upwards [hμ] with s hs
    exact div_le_div_of_nonneg_left hs (add_pos_of_pos_of_nonneg hi hs) (by linarith)
  have hα0 : 0 < α i := (inv_pos.2 hc).trans hαi
  have h1' : 1 < α i * ∫ s, s / (K' + s) ∂μ := by
    have := mul_lt_mul_of_pos_right hαi hc
    rwa [inv_mul_cancel₀ hc.ne'] at this
  exact absurd (h1'.trans_le (mul_le_mul_of_nonneg_left hle hα0.le)) (heq ▸ lt_irrefl _)

/-- The exact identity behind the expansion: `κ / α = m₁ - ∫ s² / (κ + s)`. -/
private lemma div_eq_sub_integral (hμ : ∀ᵐ s ∂μ, 0 ≤ s) (h1 : Integrable (fun s => s) μ) {a K : ℝ}
    (hK : 0 < K) (h : a * ∫ s, s / (K + s) ∂μ = 1) :
    K / a = ∫ s, s ∂μ - ∫ s, s ^ 2 / (K + s) ∂μ := by
  have hpt : ∀ᵐ s ∂μ, s ^ 2 / (K + s) = s - K * (s / (K + s)) := by
    filter_upwards [hμ] with s hs
    have := (add_pos_of_pos_of_nonneg hK hs).ne'
    field_simp
    ring
  rw [integral_congr_ae hpt, integral_sub h1 ((integrable_div_add hμ hK).const_mul K),
    integral_const_mul, sub_sub_cancel, eq_div_of_mul_eq (left_ne_zero_of_mul_eq_one h)
      ((mul_comm _ _).trans h), mul_one_div]

/-- **The leading order** ((G.167), (G.173) of the thesis): `κ / α` tends to the mean. -/
theorem tendsto_div_of_ridgeless_selfConsistent (hμ : ∀ᵐ s ∂μ, 0 ≤ s) (h2 : MemLp id 2 μ)
    (hm : 0 < ∫ s, s ∂μ) (hα : Tendsto α l atTop) (hκ : ∀ᶠ i in l, 0 < κ i)
    (h : ∀ᶠ i in l, α i * ∫ s, s / (κ i + s) ∂μ = 1) :
    Tendsto (fun i => κ i / α i) l (𝓝 (∫ s, s ∂μ)) := by
  have h1 : Integrable (fun s => s) μ := h2.integrable one_le_two
  have hinf := tendsto_atTop_of_ridgeless_selfConsistent hμ hm hα hκ h
  have hz : Tendsto (fun i => ∫ s, s ^ 2 / (κ i + s) ∂μ) l (𝓝 0) := by
    have hsq : Integrable (fun s : ℝ => s ^ 2) μ := h2.integrable_sq
    refine squeeze_zero' (hκ.mono fun i hi => integral_nonneg_of_ae ?_) (hκ.mono fun i hi => ?_)
      (hinf.inv_tendsto_atTop.mul_const (∫ s, s ^ 2 ∂μ) |>.trans_eq (by rw [zero_mul]))
    · filter_upwards [hμ] with s hs
      exact div_nonneg (sq_nonneg s) (add_pos_of_pos_of_nonneg hi hs).le
    · rw [Pi.inv_apply, ← integral_const_mul]
      refine integral_mono_of_nonneg ?_ (hsq.const_mul _) ?_
      · filter_upwards [hμ] with s hs
        exact div_nonneg (sq_nonneg s) (add_pos_of_pos_of_nonneg hi hs).le
      · filter_upwards [hμ] with s hs
        rw [inv_mul_eq_div]
        exact div_le_div_of_nonneg_left (sq_nonneg s) hi (le_add_of_nonneg_right hs)
  have hlim := hz.const_sub (∫ s, s ∂μ)
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hκ, h] with i hi heq
  exact (div_eq_sub_integral hμ h1 hi heq).symm

omit [IsFiniteMeasure μ] in
/-- `∫ s² (κ / (κ + s))ⁿ → ∫ s²` as `κ → ∞`. -/
private lemma tendsto_integral_sq_mul_pow (hμ : ∀ᵐ s ∂μ, 0 ≤ s) (h2 : MemLp id 2 μ) (n : ℕ) :
    Tendsto (fun K => ∫ s, s ^ 2 * (K / (K + s)) ^ n ∂μ) atTop (𝓝 (∫ s, s ^ 2 ∂μ)) := by
  have hsq : Integrable (fun s : ℝ => s ^ 2) μ := h2.integrable_sq
  refine tendsto_integral_filter_of_dominated_convergence (fun s => s ^ 2)
    (Eventually.of_forall fun K => ((measurable_id.pow_const 2).mul
      ((measurable_const.div (measurable_const.add measurable_id)).pow_const n)
      ).aestronglyMeasurable) ?_ hsq ?_
  · filter_upwards [eventually_gt_atTop 0] with K hK
    filter_upwards [hμ] with s hs
    have h0 : 0 ≤ K / (K + s) := div_nonneg hK.le (add_pos_of_pos_of_nonneg hK hs).le
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg s) (pow_nonneg h0 n))]
    exact mul_le_of_le_one_right (sq_nonneg s) (pow_le_one₀ h0
      ((div_le_one (add_pos_of_pos_of_nonneg hK hs)).2 (le_add_of_nonneg_right hs)))
  · refine Eventually.of_forall fun s => ?_
    have h : Tendsto (fun K : ℝ => K / (K + s)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun K : ℝ => 1 - s / (K + s)) atTop (𝓝 (1 - 0)) :=
        ((tendsto_atTop_add_const_right _ s tendsto_id).const_div_atTop s).const_sub 1
      rw [sub_zero] at h0
      refine h0.congr' ?_
      filter_upwards [eventually_gt_atTop (-s)] with K hK
      have : K + s ≠ 0 := by linarith
      field_simp
      ring
    simpa using (h.pow n).const_mul (s ^ 2)

/-- **The first correction** ((G.174) of the thesis): `κ - α m₁ → -m₂ / m₁`. -/
theorem tendsto_sub_of_ridgeless_selfConsistent (hμ : ∀ᵐ s ∂μ, 0 ≤ s) (h2 : MemLp id 2 μ)
    (hm : 0 < ∫ s, s ∂μ) (hα : Tendsto α l atTop) (hκ : ∀ᶠ i in l, 0 < κ i)
    (h : ∀ᶠ i in l, α i * ∫ s, s / (κ i + s) ∂μ = 1) :
    Tendsto (fun i => κ i - α i * ∫ s, s ∂μ) l (𝓝 (-((∫ s, s ^ 2 ∂μ) / ∫ s, s ∂μ))) := by
  have h1 : Integrable (fun s => s) μ := h2.integrable one_le_two
  have hinf := tendsto_atTop_of_ridgeless_selfConsistent hμ hm hα hκ h
  have hdiv := tendsto_div_of_ridgeless_selfConsistent hμ h2 hm hα hκ h
  rw [show -((∫ s, s ^ 2 ∂μ) / ∫ s, s ∂μ) = (∫ s, s ∂μ)⁻¹ * -∫ s, s ^ 2 ∂μ by ring]
  refine ((hdiv.inv₀ hm.ne').mul ((tendsto_integral_sq_mul_pow hμ h2 1).comp hinf).neg).congr' ?_
  filter_upwards [hκ, h] with i hi heq
  have hα0 : α i ≠ 0 := left_ne_zero_of_mul_eq_one heq
  have hid := div_eq_sub_integral hμ h1 hi heq
  have hpull : ∫ s, s ^ 2 * (κ i / (κ i + s)) ^ 1 ∂μ = κ i * ∫ s, s ^ 2 / (κ i + s) ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun s => by dsimp only; ring)
  have hid' : κ i = α i * (∫ s, s ∂μ - ∫ s, s ^ 2 / (κ i + s) ∂μ) := by
    rw [← hid, mul_div_cancel₀ _ hα0]
  have hκ0 := hi.ne'
  rw [Function.comp_apply, hpull, inv_div]
  calc α i / κ i * -(κ i * ∫ s, s ^ 2 / (κ i + s) ∂μ)
      = -(α i * ∫ s, s ^ 2 / (κ i + s) ∂μ) := by field_simp
    _ = κ i - α i * ∫ s, s ∂μ := by linear_combination -hid'

/-- **The width factor** ((G.179) of the thesis): `α² ∫ (s / (κ + s))² → m₂ / m₁²`. -/
theorem tendsto_sq_mul_integral_of_ridgeless_selfConsistent (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (h2 : MemLp id 2 μ) (hm : 0 < ∫ s, s ∂μ) (hα : Tendsto α l atTop) (hκ : ∀ᶠ i in l, 0 < κ i)
    (h : ∀ᶠ i in l, α i * ∫ s, s / (κ i + s) ∂μ = 1) :
    Tendsto (fun i => α i ^ 2 * ∫ s, (s / (κ i + s)) ^ 2 ∂μ) l
      (𝓝 ((∫ s, s ^ 2 ∂μ) / (∫ s, s ∂μ) ^ 2)) := by
  have h1 : Integrable (fun s => s) μ := h2.integrable one_le_two
  have hinf := tendsto_atTop_of_ridgeless_selfConsistent hμ hm hα hκ h
  have hdiv := tendsto_div_of_ridgeless_selfConsistent hμ h2 hm hα hκ h
  rw [div_eq_inv_mul, ← inv_pow]
  refine (((hdiv.inv₀ hm.ne').pow 2).mul
    ((tendsto_integral_sq_mul_pow hμ h2 2).comp hinf)).congr' ?_
  filter_upwards [hκ] with i hi
  have hpull : ∫ s, s ^ 2 * (κ i / (κ i + s)) ^ 2 ∂μ = κ i ^ 2 * ∫ s, (s / (κ i + s)) ^ 2 ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun s => by dsimp only; ring)
  rw [Function.comp_apply, hpull, inv_div, div_pow, ← mul_assoc, div_mul_cancel₀]
  exact pow_ne_zero 2 hi.ne'
