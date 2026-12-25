/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.Ridge.RidgeEffectiveRegularization
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Large load asymptotics of the ridgeless self consistent equation

For a spectrum `ξ ≥ 0` on a measure space with `m₁ = ∫ ξ > 0` and `m₂ = ∫ ξ²` finite, the
positive solution `κ` of `α ∫ ξ / (ξ + κ) = 1` satisfies `κ = α m₁ - m₂ / m₁ + o(1)` as
`α → ∞`. The measure may be infinite, such as the counting measure of a trace class operator. These
are the first terms of the large width expansion of Appendix G.5 of
Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural networks*
(2024), (G.167)-(G.179), which posits a Laurent series for `κ` in `1 / α`.

## Main results

* `tendsto_atTop_of_ridgeless_selfConsistent`: `κ → ∞`.
* `tendsto_div_of_ridgeless_selfConsistent`: `κ / α → m₁` (G.173).
* `tendsto_sub_of_ridgeless_selfConsistent`: `κ - α m₁ → -m₂ / m₁` (G.174).
* `tendsto_sq_mul_integral_of_ridgeless_selfConsistent`: `α² ∫ (s / (κ + s))² → m₂ / m₁²`
  (G.179).
* `tendsto_mul_one_sub_div_of_ridgeless_selfConsistent`: `α (1 - μ) / μ → m₂ / m₁²`, where
  `μ = 1 - α ∫ (ξ / (ξ + κ))²`: the width coefficient of Corollary 12.3.5, (12.28).
* `abs_sub_add_div_le_of_ridgeless_selfConsistent`: `|κ - α m₁ + m₂ / m₁| ≤ α m₃ / κ²`.
* `abs_mul_integral_sq_sub_div_le_of_ridgeless_selfConsistent`: (G.179) with a remainder.
-/

public section

open MeasureTheory Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → ℝ} {I : Type*} {l : Filter I}
  {α κ : I → ℝ}

/-- The solution of the self consistent equation diverges at large load. -/
theorem tendsto_atTop_of_ridgeless_selfConsistent (hξ : 0 ≤ᵐ[μ] ξ) (h1 : Integrable ξ μ)
    (hm : 0 < ∫ x, ξ x ∂μ) (hα : Tendsto α l atTop) (hκ : ∀ᶠ i in l, 0 < κ i)
    (h : ∀ᶠ i in l, α i * ∫ x, ξ x / (ξ x + κ i) ∂μ = 1) :
    Tendsto κ l atTop := by
  refine tendsto_atTop.2 fun K => ?_
  set K' := max K 1 with hK'
  have hK0 : 0 < K' := zero_lt_one.trans_le (le_max_right _ _)
  have hc : 0 < ∫ x, ξ x / (ξ x + K') ∂μ :=
    (integral_div_add_pos_iff hξ (h1.div_add_const hξ one_pos) hK0).2 <| pos_iff_ne_zero.2
      fun h0 => hm.ne' (integral_eq_zero_of_ae (Measure.measure_support_eq_zero_iff μ |>.1 h0))
  filter_upwards [hκ, h, hα.eventually_gt_atTop (∫ x, ξ x / (ξ x + K') ∂μ)⁻¹] with i hi heq hαi
  refine (le_max_left K 1).trans (le_of_not_gt fun hlt => ?_)
  have hle : ∫ x, ξ x / (ξ x + K') ∂μ ≤ ∫ x, ξ x / (ξ x + κ i) ∂μ := by
    refine integral_mono_ae (h1.div_add_const hξ hK0) (h1.div_add_const hξ hi) ?_
    filter_upwards [hξ] with x hx
    exact div_le_div_of_nonneg_left hx (add_pos_of_nonneg_of_pos hx hi) (by linarith)
  have hα0 : 0 < α i := (inv_pos.2 hc).trans hαi
  have h1' : 1 < α i * ∫ x, ξ x / (ξ x + K') ∂μ := by
    have := mul_lt_mul_of_pos_right hαi hc
    rwa [inv_mul_cancel₀ hc.ne'] at this
  exact absurd (h1'.trans_le (mul_le_mul_of_nonneg_left hle hα0.le)) (heq ▸ lt_irrefl _)

/-- The exact identity behind the expansion: `κ / α = m₁ - ∫ ξ² / (ξ + κ)`. -/
private lemma div_eq_sub_integral (hξ : 0 ≤ᵐ[μ] ξ) (h1 : Integrable ξ μ) {a K : ℝ} (hK : 0 < K)
    (h : a * ∫ x, ξ x / (ξ x + K) ∂μ = 1) :
    K / a = ∫ x, ξ x ∂μ - ∫ x, ξ x ^ 2 / (ξ x + K) ∂μ := by
  have hpt : (fun x => ξ x ^ 2 / (ξ x + K)) =ᵐ[μ] fun x => ξ x - K * (ξ x / (ξ x + K)) := by
    filter_upwards [hξ] with x hx
    have := (add_pos_of_nonneg_of_pos hx hK).ne'
    rw [mul_div_assoc', eq_sub_iff_add_eq, ← add_div, div_eq_iff this]
    ring
  rw [integral_congr_ae hpt, integral_sub h1 ((h1.div_add_const hξ hK).const_mul K),
    integral_const_mul, sub_sub_cancel, eq_div_of_mul_eq (left_ne_zero_of_mul_eq_one h)
      ((mul_comm _ _).trans h), mul_one_div]

/-- **The leading order** ((G.167), (G.173) of the thesis): `κ / α` tends to the mean. -/
theorem tendsto_div_of_ridgeless_selfConsistent (hξ : 0 ≤ᵐ[μ] ξ) (h1 : Integrable ξ μ)
    (h2 : MemLp ξ 2 μ)
    (hm : 0 < ∫ x, ξ x ∂μ) (hα : Tendsto α l atTop) (hκ : ∀ᶠ i in l, 0 < κ i)
    (h : ∀ᶠ i in l, α i * ∫ x, ξ x / (ξ x + κ i) ∂μ = 1) :
    Tendsto (fun i => κ i / α i) l (𝓝 (∫ x, ξ x ∂μ)) := by
  have hinf := tendsto_atTop_of_ridgeless_selfConsistent hξ h1 hm hα hκ h
  have hz : Tendsto (fun i => ∫ x, ξ x ^ 2 / (ξ x + κ i) ∂μ) l (𝓝 0) := by
    have hpos : ∀ i, 0 < κ i → 0 ≤ᵐ[μ] fun x => ξ x ^ 2 / (ξ x + κ i) := fun i hi => by
      filter_upwards [hξ] with x hx
      exact div_nonneg (sq_nonneg _) (add_pos_of_nonneg_of_pos hx hi).le
    refine squeeze_zero' (hκ.mono fun i hi => integral_nonneg_of_ae (hpos i hi))
      (hκ.mono fun i hi => ?_)
      (hinf.inv_tendsto_atTop.mul_const (∫ x, ξ x ^ 2 ∂μ) |>.trans_eq (by rw [zero_mul]))
    rw [Pi.inv_apply, ← integral_const_mul]
    refine integral_mono_of_nonneg (hpos i hi) (h2.integrable_sq.const_mul _) ?_
    filter_upwards [hξ] with x hx
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hi (le_add_of_nonneg_left hx)
  have hlim := hz.const_sub (∫ x, ξ x ∂μ)
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hκ, h] with i hi heq
  exact (div_eq_sub_integral hξ h1 hi heq).symm

/-- `∫ ξ² (κ / (ξ + κ))ⁿ → ∫ ξ²` as `κ → ∞`. -/
private lemma tendsto_integral_sq_mul_pow (hξ : 0 ≤ᵐ[μ] ξ) (h2 : MemLp ξ 2 μ) (n : ℕ) :
    Tendsto (fun K => ∫ x, ξ x ^ 2 * (K / (ξ x + K)) ^ n ∂μ) atTop (𝓝 (∫ x, ξ x ^ 2 ∂μ)) := by
  have hm : AEMeasurable ξ μ := h2.aestronglyMeasurable.aemeasurable
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ξ x ^ 2)
    (Eventually.of_forall fun K => ((hm.pow_const 2).mul
      ((aemeasurable_const.div (hm.add_const K)).pow_const n)).aestronglyMeasurable)
    ?_ h2.integrable_sq ?_
  · filter_upwards [eventually_gt_atTop 0] with K hK
    filter_upwards [hξ] with x hx
    have hx0 : 0 ≤ ξ x := hx
    have h0 : 0 ≤ K / (ξ x + K) := div_nonneg hK.le (add_pos_of_nonneg_of_pos hx0 hK).le
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg h0 n))]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ h0
      ((div_le_one (add_pos_of_nonneg_of_pos hx0 hK)).2 (le_add_of_nonneg_left hx0)))
  · refine Eventually.of_forall fun x => ?_
    have h : Tendsto (fun K : ℝ => K / (ξ x + K)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun K : ℝ => 1 - ξ x / (ξ x + K)) atTop (𝓝 (1 - 0)) :=
        ((tendsto_atTop_add_const_left _ (ξ x) tendsto_id).const_div_atTop (ξ x)).const_sub 1
      rw [sub_zero] at h0
      refine h0.congr' ?_
      filter_upwards [eventually_gt_atTop (-ξ x)] with K hK
      have : ξ x + K ≠ 0 := by linarith
      field_simp
      ring
    simpa using (h.pow n).const_mul (ξ x ^ 2)

/-- **The first correction** ((G.174) of the thesis): `κ - α m₁ → -m₂ / m₁`. -/
theorem tendsto_sub_of_ridgeless_selfConsistent (hξ : 0 ≤ᵐ[μ] ξ) (h1 : Integrable ξ μ)
    (h2 : MemLp ξ 2 μ)
    (hm : 0 < ∫ x, ξ x ∂μ) (hα : Tendsto α l atTop) (hκ : ∀ᶠ i in l, 0 < κ i)
    (h : ∀ᶠ i in l, α i * ∫ x, ξ x / (ξ x + κ i) ∂μ = 1) :
    Tendsto (fun i => κ i - α i * ∫ x, ξ x ∂μ) l (𝓝 (-((∫ x, ξ x ^ 2 ∂μ) / ∫ x, ξ x ∂μ))) := by
  have hinf := tendsto_atTop_of_ridgeless_selfConsistent hξ h1 hm hα hκ h
  have hdiv := tendsto_div_of_ridgeless_selfConsistent hξ h1 h2 hm hα hκ h
  rw [show -((∫ x, ξ x ^ 2 ∂μ) / ∫ x, ξ x ∂μ) = (∫ x, ξ x ∂μ)⁻¹ * -∫ x, ξ x ^ 2 ∂μ by ring]
  refine ((hdiv.inv₀ hm.ne').mul ((tendsto_integral_sq_mul_pow hξ h2 1).comp hinf).neg).congr' ?_
  filter_upwards [hκ, h] with i hi heq
  have hα0 : α i ≠ 0 := left_ne_zero_of_mul_eq_one heq
  have hid := div_eq_sub_integral hξ h1 hi heq
  have hpull : ∫ x, ξ x ^ 2 * (κ i / (ξ x + κ i)) ^ 1 ∂μ
      = κ i * ∫ x, ξ x ^ 2 / (ξ x + κ i) ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; ring)
  have hid' : κ i = α i * (∫ x, ξ x ∂μ - ∫ x, ξ x ^ 2 / (ξ x + κ i) ∂μ) := by
    rw [← hid, mul_div_cancel₀ _ hα0]
  have hκ0 := hi.ne'
  rw [Function.comp_apply, hpull, inv_div]
  calc α i / κ i * -(κ i * ∫ x, ξ x ^ 2 / (ξ x + κ i) ∂μ)
      = -(α i * ∫ x, ξ x ^ 2 / (ξ x + κ i) ∂μ) := by field_simp
    _ = κ i - α i * ∫ x, ξ x ∂μ := by linear_combination -hid'

/-- **The width factor** ((G.179) of the thesis): `α² ∫ (s / (κ + s))² → m₂ / m₁²`. -/
theorem tendsto_sq_mul_integral_of_ridgeless_selfConsistent (hξ : 0 ≤ᵐ[μ] ξ)
    (h1 : Integrable ξ μ) (h2 : MemLp ξ 2 μ) (hm : 0 < ∫ x, ξ x ∂μ) (hα : Tendsto α l atTop)
    (hκ : ∀ᶠ i in l, 0 < κ i)
    (h : ∀ᶠ i in l, α i * ∫ x, ξ x / (ξ x + κ i) ∂μ = 1) :
    Tendsto (fun i => α i ^ 2 * ∫ x, (ξ x / (ξ x + κ i)) ^ 2 ∂μ) l
      (𝓝 ((∫ x, ξ x ^ 2 ∂μ) / (∫ x, ξ x ∂μ) ^ 2)) := by
  have hinf := tendsto_atTop_of_ridgeless_selfConsistent hξ h1 hm hα hκ h
  have hdiv := tendsto_div_of_ridgeless_selfConsistent hξ h1 h2 hm hα hκ h
  rw [div_eq_inv_mul, ← inv_pow]
  refine (((hdiv.inv₀ hm.ne').pow 2).mul
    ((tendsto_integral_sq_mul_pow hξ h2 2).comp hinf)).congr' ?_
  filter_upwards [hκ] with i hi
  have hpull : ∫ x, ξ x ^ 2 * (κ i / (ξ x + κ i)) ^ 2 ∂μ
      = κ i ^ 2 * ∫ x, (ξ x / (ξ x + κ i)) ^ 2 ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; ring)
  rw [Function.comp_apply, hpull, inv_div, div_pow, ← mul_assoc, div_mul_cancel₀]
  exact pow_ne_zero 2 hi.ne'

/-- **The width factor at large load** (Corollary 12.3.5, (12.28), of Zavatone-Veth's thesis).
With `μ = 1 - α ∫ (ξ / (ξ + κ))²`, the factor `(1 - μ) / μ` that a layer of width `α` times the
number of samples contributes to the learning curve is `(m₂ / m₁²) / α + o(1 / α)`. -/
theorem tendsto_mul_one_sub_div_of_ridgeless_selfConsistent (hξ : 0 ≤ᵐ[μ] ξ)
    (h1 : Integrable ξ μ) (h2 : MemLp ξ 2 μ) (hm : 0 < ∫ x, ξ x ∂μ) (hα : Tendsto α l atTop)
    (hκ : ∀ᶠ i in l, 0 < κ i)
    (h : ∀ᶠ i in l, α i * ∫ x, ξ x / (ξ x + κ i) ∂μ = 1) :
    Tendsto (fun i => α i * (α i * (∫ x, (ξ x / (ξ x + κ i)) ^ 2 ∂μ) /
        (1 - α i * ∫ x, (ξ x / (ξ x + κ i)) ^ 2 ∂μ))) l
      (𝓝 ((∫ x, ξ x ^ 2 ∂μ) / (∫ x, ξ x ∂μ) ^ 2)) := by
  have hsq := tendsto_sq_mul_integral_of_ridgeless_selfConsistent hξ h1 h2 hm hα hκ h
  have hone : Tendsto (fun i => α i * ∫ x, (ξ x / (ξ x + κ i)) ^ 2 ∂μ) l (𝓝 0) := by
    refine (hsq.div_atTop hα).congr' ?_
    filter_upwards [hα.eventually_gt_atTop 0] with i hi
    rw [sq, mul_assoc, mul_div_cancel_left₀ _ hi.ne']
  have := hsq.div (tendsto_const_nhds.sub hone) (by norm_num : (1 : ℝ) - 0 ≠ 0)
  rw [sub_zero, div_one] at this
  exact this.congr fun i => by simp only [Pi.div_apply]; ring

/-- `m₂² ≤ m₁ m₃` for a nonnegative variable with positive mean. -/
private lemma sq_integral_sq_le_mul (hξ : 0 ≤ᵐ[μ] ξ) (h1 : Integrable ξ μ)
    (h2 : Integrable (fun x => ξ x ^ 2) μ) (h3 : Integrable (fun x => ξ x ^ 3) μ)
    (hm : 0 < ∫ x, ξ x ∂μ) :
    (∫ x, ξ x ^ 2 ∂μ) ^ 2 ≤ (∫ x, ξ x ∂μ) * ∫ x, ξ x ^ 3 ∂μ := by
  set t := (∫ x, ξ x ^ 2 ∂μ) / ∫ x, ξ x ∂μ with ht
  have h0 : 0 ≤ ∫ x, ξ x * (ξ x - t) ^ 2 ∂μ :=
    integral_nonneg_of_ae <| hξ.mono fun x hx => mul_nonneg hx (sq_nonneg _)
  have hexp : ∫ x, ξ x * (ξ x - t) ^ 2 ∂μ
      = (∫ x, ξ x ^ 3 ∂μ) - 2 * t * (∫ x, ξ x ^ 2 ∂μ) + t ^ 2 * ∫ x, ξ x ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub h3 (h2.const_mul _), ← integral_add (h3.sub' (h2.const_mul _))
        (h1.const_mul _)]
    exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; ring)
  have ht' : t * ∫ x, ξ x ∂μ = ∫ x, ξ x ^ 2 ∂μ := div_mul_cancel₀ _ hm.ne'
  rw [hexp] at h0
  nlinarith [mul_nonneg hm.le h0]

/-- `∫ ξ^(n+1) / (ξ + K)` lies between `0` and `(∫ ξ^(n+1)) / K`. -/
private lemma integral_pow_div_add_mem (hξ : 0 ≤ᵐ[μ] ξ) (n : ℕ)
    (h : Integrable (fun x => ξ x ^ (n + 1)) μ) {K : ℝ} (hK : 0 < K) :
    ∫ x, ξ x ^ (n + 1) / (ξ x + K) ∂μ ∈ Set.Icc 0 ((∫ x, ξ x ^ (n + 1) ∂μ) / K) := by
  have h0 : 0 ≤ᵐ[μ] fun x => ξ x ^ (n + 1) / (ξ x + K) := hξ.mono fun x hx =>
    div_nonneg (pow_nonneg hx _) (add_pos_of_nonneg_of_pos hx hK).le
  refine ⟨integral_nonneg_of_ae h0, ?_⟩
  rw [← integral_div]
  refine integral_mono_of_nonneg h0 (h.div_const _) (hξ.mono fun x hx => ?_)
  exact div_le_div_of_nonneg_left (pow_nonneg hx _) hK (le_add_of_nonneg_left hx)

/-- **A remainder bound for the large width expansion**: with a finite third moment `m₃`,
`|κ - α m₁ + m₂ / m₁| ≤ α m₃ / κ²` at every load. Since `κ ~ α m₁`, the remainder is
`O(1 / α)`. -/
theorem abs_sub_add_div_le_of_ridgeless_selfConsistent (hξ : 0 ≤ᵐ[μ] ξ) (h1 : Integrable ξ μ)
    (h2 : Integrable (fun x => ξ x ^ 2) μ) (h3 : Integrable (fun x => ξ x ^ 3) μ)
    (hm : 0 < ∫ x, ξ x ∂μ) {a K : ℝ} (hK : 0 < K) (h : a * ∫ x, ξ x / (ξ x + K) ∂μ = 1) :
    |K - a * ∫ x, ξ x ∂μ + (∫ x, ξ x ^ 2 ∂μ) / ∫ x, ξ x ∂μ|
      ≤ a * (∫ x, ξ x ^ 3 ∂μ) / K ^ 2 := by
  set m₁ := ∫ x, ξ x ∂μ with hm₁
  set m₂ := ∫ x, ξ x ^ 2 ∂μ with hm₂
  set m₃ := ∫ x, ξ x ^ 3 ∂μ with hm₃
  set D := ∫ x, ξ x ^ 2 / (ξ x + K) ∂μ with hD
  set E := ∫ x, ξ x ^ 3 / (ξ x + K) ∂μ with hE
  obtain ⟨hD0, hD1⟩ := integral_pow_div_add_mem hξ 1 h2 hK
  obtain ⟨hE0, hE1⟩ := integral_pow_div_add_mem hξ 2 h3 hK
  have ha : 0 < a := pos_of_mul_pos_left (h ▸ one_pos) <| integral_nonneg_of_ae <|
    hξ.mono fun x hx => div_nonneg hx (add_pos_of_nonneg_of_pos hx hK).le
  have hid : K / a = m₁ - D := div_eq_sub_integral hξ h1 hK h
  have hKD : K * D = m₂ - E := by
    have hpt : (fun x => K * (ξ x ^ 2 / (ξ x + K))) =ᵐ[μ]
        fun x => ξ x ^ 2 - ξ x ^ 3 / (ξ x + K) := hξ.mono fun x hx => by
      have : ξ x + K ≠ 0 := (add_pos_of_nonneg_of_pos hx hK).ne'
      field_simp
      ring
    have hEint : Integrable (fun x => ξ x ^ 3 / (ξ x + K)) μ := by
      refine (h2.sub' (h2.const_mul 0)).mono' ((h3.aestronglyMeasurable.aemeasurable.div
        (h1.aemeasurable.add_const K)).aestronglyMeasurable) (hξ.mono fun x hx => ?_)
      have hx0 : (0 : ℝ) ≤ ξ x := hx
      have hpos := add_pos_of_nonneg_of_pos hx0 hK
      rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg hx0 _) hpos.le), zero_mul, sub_zero,
        div_le_iff₀ hpos]
      nlinarith [pow_nonneg hx0 2]
    rw [hD, ← integral_const_mul, integral_congr_ae hpt, integral_sub h2 hEint]
  have hmD : 0 < m₁ - D := hid ▸ div_pos hK ha
  have hrem : K - a * m₁ + m₂ / m₁ = (m₂ * D - m₁ * E) / -(m₁ * (m₁ - D)) := by
    have hKa : K = a * (m₁ - D) := by rw [← hid, mul_div_cancel₀ _ ha.ne']
    have haD : a * D * (m₁ - D) = m₂ - E := by rw [← hKD, hKa]; ring
    have hne : -(m₁ * (m₁ - D)) ≠ 0 := neg_ne_zero.2 (mul_ne_zero hm.ne' hmD.ne')
    rw [eq_div_iff hne, hKa]
    field_simp
    linear_combination m₁ * haD
  have h23 : m₂ ^ 2 ≤ m₁ * m₃ := sq_integral_sq_le_mul hξ h1 h2 h3 hm
  have hm₂0 : 0 ≤ m₂ := integral_nonneg fun x => sq_nonneg _
  have hnum : |m₂ * D - m₁ * E| ≤ m₁ * m₃ / K := by
    have hx : m₂ * D ≤ m₁ * m₃ / K := by
      refine (mul_le_mul_of_nonneg_left hD1 hm₂0).trans ?_
      rw [← mul_div_assoc, ← sq]
      exact div_le_div_of_nonneg_right h23 hK.le
    have hy : m₁ * E ≤ m₁ * m₃ / K := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hE1 hm.le
    exact abs_sub_le_iff.2 ⟨by linarith [mul_nonneg hm.le hE0], by linarith [mul_nonneg hm₂0 hD0]⟩
  rw [hrem, abs_div, abs_neg, abs_of_pos (mul_pos hm hmD), div_le_iff₀ (mul_pos hm hmD), ← hid]
  refine hnum.trans_eq ?_
  field_simp

/-- The second moment of `ξ / (ξ + K)` is `m₂ / K²` up to `2 m₃ / K³`. -/
private lemma abs_sq_mul_integral_sq_div_sub_le (hξ : 0 ≤ᵐ[μ] ξ) (h1 : Integrable ξ μ)
    (h2 : Integrable (fun x => ξ x ^ 2) μ) (h3 : Integrable (fun x => ξ x ^ 3) μ) {K : ℝ}
    (hK : 0 < K) :
    |K ^ 2 * ∫ x, (ξ x / (ξ x + K)) ^ 2 ∂μ - ∫ x, ξ x ^ 2 ∂μ|
      ≤ 2 * (∫ x, ξ x ^ 3 ∂μ) / K := by
  have hm : AEStronglyMeasurable (fun x => (ξ x / (ξ x + K)) ^ 2) μ :=
    ((h1.aemeasurable.div (h1.aemeasurable.add_const K)).pow_const 2).aestronglyMeasurable
  have hpt : ∀ᵐ x ∂μ, 0 ≤ ξ x ^ 2 - K ^ 2 * (ξ x / (ξ x + K)) ^ 2 ∧
      ξ x ^ 2 - K ^ 2 * (ξ x / (ξ x + K)) ^ 2 ≤ 2 / K * ξ x ^ 3 := hξ.mono fun x hx => by
    have hx0 : (0 : ℝ) ≤ ξ x := hx
    have hpos := add_pos_of_nonneg_of_pos hx0 hK
    have e : ξ x ^ 2 - K ^ 2 * (ξ x / (ξ x + K)) ^ 2
        = ξ x ^ 3 * (ξ x + 2 * K) / (ξ x + K) ^ 2 := by
      field_simp
      ring
    rw [e, div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos hpos 2) hK]
    refine ⟨by positivity, ?_⟩
    have h := mul_le_mul_of_nonneg_left (show (ξ x + 2 * K) * K ≤ 2 * (ξ x + K) ^ 2 by
      nlinarith [mul_nonneg hx0 hK.le, sq_nonneg (ξ x)]) (pow_nonneg hx0 3)
    linear_combination h
  have hi : Integrable (fun x => K ^ 2 * (ξ x / (ξ x + K)) ^ 2) μ := by
    refine h2.mono' (hm.const_mul _) (hpt.mono fun x hx => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    linarith [hx.1]
  rw [← integral_const_mul, abs_sub_comm, ← integral_sub h2 hi,
    abs_of_nonneg (integral_nonneg_of_ae (hpt.mono fun x hx => hx.1)), mul_div_right_comm,
    ← integral_const_mul]
  exact integral_mono_ae (h2.sub hi) (h3.const_mul _) (hpt.mono fun x hx => hx.2)

/-- **(G.179) with a remainder**: `|α ∫ (ξ / (ξ + κ))² - (m₂ / m₁²) / α|` is at most
`2 (m₃ + m₂² / m₁) α / κ³`, which is `O(α⁻²)` since `κ ∼ α m₁`. -/
theorem abs_mul_integral_sq_sub_div_le_of_ridgeless_selfConsistent (hξ : 0 ≤ᵐ[μ] ξ)
    (h1 : Integrable ξ μ) (h2 : Integrable (fun x => ξ x ^ 2) μ)
    (h3 : Integrable (fun x => ξ x ^ 3) μ) (hm : 0 < ∫ x, ξ x ∂μ) {a K : ℝ} (hK : 0 < K)
    (h : a * ∫ x, ξ x / (ξ x + K) ∂μ = 1) :
    |a * ∫ x, (ξ x / (ξ x + K)) ^ 2 ∂μ - (∫ x, ξ x ^ 2 ∂μ) / (∫ x, ξ x ∂μ) ^ 2 / a|
      ≤ 2 * ((∫ x, ξ x ^ 3 ∂μ) + (∫ x, ξ x ^ 2 ∂μ) ^ 2 / ∫ x, ξ x ∂μ) * a / K ^ 3 := by
  set m₁ := ∫ x, ξ x ∂μ with hm₁
  set m₂ := ∫ x, ξ x ^ 2 ∂μ with hm₂
  set m₃ := ∫ x, ξ x ^ 3 ∂μ with hm₃
  set B := ∫ x, (ξ x / (ξ x + K)) ^ 2 ∂μ with hB
  set e := ∫ x, ξ x ^ 2 / (ξ x + K) ∂μ with he
  obtain ⟨he0, he1⟩ : e ∈ Set.Icc 0 (m₂ / K) := integral_pow_div_add_mem hξ 1 h2 hK
  have ha : 0 < a := pos_of_mul_pos_left (h ▸ one_pos) <| integral_nonneg_of_ae <|
    hξ.mono fun x hx => div_nonneg hx (add_pos_of_nonneg_of_pos hx hK).le
  have hKa : K = a * (m₁ - e) := by
    rw [← show K / a = m₁ - e from div_eq_sub_integral hξ h1 hK h, mul_div_cancel₀ _ ha.ne']
  have hme : e ≤ m₁ := by
    have : 0 < m₁ - e := pos_of_mul_pos_right (hKa ▸ hK) ha.le
    linarith
  have hδ := abs_sq_mul_integral_sq_div_sub_le hξ h1 h2 h3 hK
  rw [← hm₂, ← hm₃, ← hB] at hδ
  have hnum : |K ^ 2 * B - m₂ / m₁ ^ 2 * (m₁ - e) ^ 2| ≤ 2 * (m₃ + m₂ ^ 2 / m₁) / K := by
    have hm₂0 : 0 ≤ m₂ := integral_nonneg fun x => sq_nonneg _
    have hcor : |m₂ - m₂ / m₁ ^ 2 * (m₁ - e) ^ 2| ≤ 2 * (m₂ ^ 2 / m₁) / K := by
      have e1 : m₂ - m₂ / m₁ ^ 2 * (m₁ - e) ^ 2 = m₂ / m₁ ^ 2 * (e * (2 * m₁ - e)) := by
        field_simp
        ring
      have h2m : 0 ≤ 2 * m₁ - e := by linarith
      rw [e1, abs_of_nonneg (mul_nonneg (by positivity) (mul_nonneg he0 h2m))]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul he1 (by linarith : 2 * m₁ - e ≤ 2 * m₁)
        h2m (div_nonneg hm₂0 hK.le)) (by positivity)).trans_eq ?_
      field_simp
    refine (abs_sub_le _ m₂ _).trans ((add_le_add hδ hcor).trans_eq (by ring))
  have e2 : a * B - m₂ / m₁ ^ 2 / a = (K ^ 2 * B - m₂ / m₁ ^ 2 * (m₁ - e) ^ 2) * (a / K ^ 2) := by
    have : m₁ - e ≠ 0 := right_ne_zero_of_mul (hKa ▸ hK.ne')
    rw [hKa]
    field_simp
  rw [e2, abs_mul, abs_of_nonneg (div_nonneg ha.le (sq_nonneg K))]
  refine (mul_le_mul_of_nonneg_right hnum (div_nonneg ha.le (sq_nonneg K))).trans_eq ?_
  field_simp
