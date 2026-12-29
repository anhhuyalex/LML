/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.Ridge.RidgeSelfConsistent
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The self-consistent equation of random features ridge regression

Ridge regression on `p` random features with `n` samples and penalty `λ`, for a kernel whose
spectrum is a measure `μ` on `[0, ∞)`, has an effective regularisation `ν` which solves
`1 + n / p - √((1 - n / p)² + 4 λ / (p ν)) = (2 / p) df ν`, where `df ν = ∫ s / (s + ν) ∂μ` is the
effective dimension. The equation is equivalent to `λ = ν (n - df ν) (1 - df ν / p)` with
`df ν < n` and `df ν < p`, which makes existence, uniqueness and the limits elementary.

## Main results

* `MeasureTheory.randomFeatures_equation_iff`: the two forms of the equation.
* `MeasureTheory.existsUnique_randomFeatures`: there is exactly one positive solution.
* `MeasureTheory.tendsto_randomFeatures_kernelLimit`: as `p → ∞` the solutions converge to the
  solution of the kernel ridge equation `λ = ν (n - df ν)`.
* `MeasureTheory.tendsto_randomFeatures_variance_kernelLimit`: the limits of the variance
  functions `χ` and `Υ` as `p → ∞`.
* `MeasureTheory.tendsto_randomFeatures_approximationLimit`: as `n → ∞` they converge to the
  solution of `df ν = p`.
* `MeasureTheory.tendsto_randomFeatures_ridgeless`: as `λ → 0` they converge to the solution of
  `df ν = min n p`.
* `MeasureTheory.integral_div_add_sq_div_sub_eq_inv`: at `df ν = p` the coefficient
  `χ ν = (∫ s / (s + ν)²) / (p - ∫ (s / (s + ν))²)` equals `ν⁻¹`.

## References

* L. Defilippis, B. Loureiro and T. Misiakiewicz, *Dimension-free deterministic equivalents and
  scaling laws for random feature regression*, NeurIPS (2024), Definition 1.
* B. Loureiro, *Statistical physics of two-layer neural networks*, HDR thesis (2025),
  Definition 2.1.1 and Corollaries 2.1.1 and 2.1.2.
-/

@[expose] public section

open Set Filter Topology

namespace MeasureTheory

variable {μ : Measure ℝ} {n p lam ν : ℝ}

/-- The effective dimension `∫ s / (s + ν) ∂μ`. -/
local notation "𝐝[" ν "]" => ∫ s, s / (s + ν) ∂μ

private theorem sqrt_equation_iff {a d c : ℝ} (hc : 0 < c) :
    1 + a - √((1 - a) ^ 2 + 4 * c) = 2 * d ↔ d < a ∧ d < 1 ∧ c = (a - d) * (1 - d) := by
  have hr : (0 : ℝ) ≤ (1 - a) ^ 2 + 4 * c := by positivity
  constructor
  · intro h
    have h1 : √((1 - a) ^ 2 + 4 * c) = 1 + a - 2 * d := by linarith
    have h2 := Real.sq_sqrt hr
    rw [h1] at h2
    have hprod : c = (a - d) * (1 - d) := by linear_combination (-1 / 4 : ℝ) * h2
    have hsum : 0 ≤ (a - d) + (1 - d) := by
      have := Real.sqrt_nonneg ((1 - a) ^ 2 + 4 * c)
      linarith
    have hpos : 0 < (a - d) * (1 - d) := hprod ▸ hc
    rcases mul_pos_iff.1 hpos with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact ⟨by linarith, by linarith, hprod⟩
    · linarith
  · rintro ⟨h1, h2, h3⟩
    have h4 : (1 - a) ^ 2 + 4 * c = (1 + a - 2 * d) ^ 2 := by rw [h3]; ring
    rw [h4, Real.sqrt_sq (by linarith)]
    ring

/-- **The random features equation** in product form. -/
theorem randomFeatures_equation_iff (hp : 0 < p) (hlam : 0 < lam) (hν : 0 < ν) (d : ℝ) :
    1 + n / p - √((1 - n / p) ^ 2 + 4 * (lam / (p * ν))) = 2 / p * d ↔
      d < n ∧ d < p ∧ lam = ν * (n - d) * (1 - d / p) := by
  rw [show 2 / p * d = 2 * (d / p) by ring, sqrt_equation_iff (div_pos hlam (mul_pos hp hν)),
    div_lt_div_iff_of_pos_right hp, div_lt_one hp]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  have h : (n / p - d / p) * (1 - d / p) = ν * (n - d) * (1 - d / p) / (p * ν) := by
    field_simp
  rw [h, div_left_inj₀ (mul_pos hp hν).ne']

/-- The right-hand side `ν (n - df ν) (1 - df ν / p)` increases strictly where `df ν < min n p`. -/
private theorem randomFeatures_lt (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (hμi : Integrable (fun s => s / (s + 1)) μ) (hp : 0 < p) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (han : 𝐝[a] < n) (hap : 𝐝[a] < p) :
    a * (n - 𝐝[a]) * (1 - 𝐝[a] / p) < b * (n - 𝐝[b]) * (1 - 𝐝[b] / p) := by
  have h : 𝐝[b] ≤ 𝐝[a] :=
    integral_div_add_le_integral_div_add (ξ := id) (ξ' := id) hμ hμi .rfl ha hab.le
  have h1 : 0 < 1 - 𝐝[a] / p := sub_pos.2 ((div_lt_one hp).2 hap)
  have h2 : 1 - 𝐝[a] / p ≤ 1 - 𝐝[b] / p := by gcongr
  exact mul_lt_mul (mul_lt_mul hab (by linarith) (sub_pos.2 han) (ha.trans hab).le) h2 h1
    (mul_nonneg (ha.trans hab).le (by linarith))

/-- A solution lies below every point at which the right-hand side exceeds the penalty. -/
private theorem randomFeatures_solution_lt (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (hμi : Integrable (fun s => s / (s + 1)) μ) (hp : 0 < p) {a b : ℝ} (hb : 0 < b)
    (hbn : 𝐝[b] < n) (hbp : 𝐝[b] < p) (he : lam = a * (n - 𝐝[a]) * (1 - 𝐝[a] / p))
    (hlt : lam < b * (n - 𝐝[b]) * (1 - 𝐝[b] / p)) : a < b := by
  refine not_le.1 fun hc => ?_
  rcases hc.eq_or_lt with hc | hc
  · rw [← hc] at he
    linarith
  have := randomFeatures_lt hμ hμi hp hb hc hbn hbp
  linarith

private theorem continuousOn_randomFeatures (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (hμi : Integrable (fun s => s / (s + 1)) μ) (n p : ℝ) :
    ContinuousOn (fun ν => ν * (n - 𝐝[ν]) * (1 - 𝐝[ν] / p)) (Ioi 0) := by
  have h : ContinuousOn (fun ν => ∫ s, s / (s + ν) ∂μ) (Ioi 0) := fun x hx =>
    (continuousAt_integral_div_add (ξ := id) hμ hμi hx).continuousWithinAt
  exact (continuousOn_id.mul (continuousOn_const.sub h)).mul
    (continuousOn_const.sub (h.div_const p))

/-- A large regularisation at which the effective dimension is small and the right-hand side
exceeds the penalty. -/
private theorem exists_randomFeatures_ge (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (hμi : Integrable (fun s => s / (s + 1)) μ) (hn : 0 < n) (hp : 0 < p) (lam a : ℝ) :
    ∃ b, a ≤ b ∧ 0 < b ∧ 𝐝[b] ≤ min n p / 2 ∧ lam ≤ b * (n - 𝐝[b]) * (1 - 𝐝[b] / p) := by
  have hm : 0 < min n p / 2 := half_pos (lt_min hn hp)
  obtain ⟨b, hb, hd⟩ : ∃ b, max (max a 1) (4 * lam / n) ≤ b ∧ 𝐝[b] ≤ min n p / 2 :=
    ((eventually_ge_atTop _).and
      ((tendsto_integral_div_add_atTop_of_integrable (ξ := id) hμ
        hμi).eventually_le_const hm)).exists
  have hb0 : 0 < b := one_pos.trans_le ((le_max_right _ _).trans ((le_max_left _ _).trans hb))
  refine ⟨b, (le_max_left _ _).trans ((le_max_left _ _).trans hb), hb0, hd, ?_⟩
  have h1 : n / 2 ≤ n - 𝐝[b] := by
    have := min_le_left n p
    linarith
  have h2 : 1 / 2 ≤ 1 - 𝐝[b] / p := by
    have h3 : 𝐝[b] / p ≤ 1 / 2 := by
      rw [div_le_iff₀ hp]
      have := min_le_right n p
      linarith
    linarith
  have h4 : 4 * lam ≤ b * n := (div_le_iff₀ hn).1 ((le_max_right _ _).trans hb)
  have h5 : b * (n / 2) * (1 / 2) ≤ b * (n - 𝐝[b]) * (1 - 𝐝[b] / p) :=
    mul_le_mul (mul_le_mul_of_nonneg_left h1 hb0.le) h2 (by norm_num)
      (mul_nonneg hb0.le ((half_pos hn).le.trans h1))
  linarith

/-- A small regularisation at which the effective dimension is at most `min n p` and the
right-hand side is at most the penalty. -/
private theorem exists_randomFeatures_le (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (hμi : Integrable (fun s => s / (s + 1)) μ) (hn : 0 < n) (hp : 0 < p) (hlam : 0 < lam)
    {b : ℝ} (hb0 : 0 < b) (hb : 𝐝[b] ≤ min n p / 2) :
    ∃ a ∈ Ioc 0 b, 𝐝[a] ≤ min n p ∧ a * (n - 𝐝[a]) * (1 - 𝐝[a] / p) ≤ lam := by
  have hm : 0 < min n p := lt_min hn hp
  by_cases h : ∃ a0, 0 < a0 ∧ min n p ≤ 𝐝[a0]
  · obtain ⟨a0, ha0, h0⟩ := h
    have ha0b : a0 ≤ b := by
      by_contra hc
      have : 𝐝[a0] ≤ 𝐝[b] := integral_div_add_le_integral_div_add (ξ := id) (ξ' := id) hμ hμi
        .rfl hb0 (not_le.1 hc).le
      linarith
    obtain ⟨a, ha, hda⟩ := intermediate_value_Icc' ha0b
      (fun x hx => (continuousAt_integral_div_add (ξ := id) hμ hμi
        (ha0.trans_le hx.1)).continuousWithinAt)
      (show min n p ∈ Icc 𝐝[b] 𝐝[a0] from ⟨by linarith, h0⟩)
    replace hda : 𝐝[a] = min n p := hda
    refine ⟨a, ⟨ha0.trans_le ha.1, ha.2⟩, hda.le, le_of_eq_of_le ?_ hlam.le⟩
    rw [hda]
    rcases min_choice n p with h1 | h1 <;> rw [h1]
    · rw [sub_self, mul_zero, zero_mul]
    · rw [div_self hp.ne', sub_self, mul_zero]
  · push Not at h
    set a := min (lam / n) b with ha
    have ha0 : 0 < a := lt_min (div_pos hlam hn) hb0
    have hd := h a ha0
    have hd0 : 0 ≤ 𝐝[a] := integral_div_add_nonneg (ξ := id) hμ ha0
    refine ⟨a, ⟨ha0, min_le_right _ _⟩, hd.le, ?_⟩
    have h1 : a * (n - 𝐝[a]) ≤ a * n := mul_le_mul_of_nonneg_left (by linarith) ha0.le
    have h2 : 1 - 𝐝[a] / p ≤ 1 := sub_le_self _ (div_nonneg hd0 hp.le)
    have h3 : 0 ≤ 1 - 𝐝[a] / p :=
      sub_nonneg.2 ((div_le_one hp).2 (hd.le.trans (min_le_right _ _)))
    refine (mul_le_mul h1 h2 h3 (mul_nonneg ha0.le hn.le)).trans ?_
    rw [mul_one]
    exact (le_div_iff₀ hn).1 (min_le_left _ _)

/-- **The random features equation has exactly one positive solution.** -/
theorem existsUnique_randomFeatures (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (hμi : Integrable (fun s => s / (s + 1)) μ) (hn : 0 < n) (hp : 0 < p) (hlam : 0 < lam) :
    ∃! ν, 0 < ν ∧ 𝐝[ν] < n ∧ 𝐝[ν] < p ∧ lam = ν * (n - 𝐝[ν]) * (1 - 𝐝[ν] / p) := by
  obtain ⟨b, -, hb0, hdb, hGb⟩ := exists_randomFeatures_ge hμ hμi hn hp lam 0
  obtain ⟨a, ⟨ha0, hab⟩, hda, hGa⟩ := exists_randomFeatures_le hμ hμi hn hp hlam hb0 hdb
  obtain ⟨ν, hν, h⟩ := intermediate_value_Icc hab
    ((continuousOn_randomFeatures hμ hμi n p).mono fun x hx => ha0.trans_le hx.1) ⟨hGa, hGb⟩
  dsimp only at h
  have hν0 : 0 < ν := ha0.trans_le hν.1
  have hdν : 𝐝[ν] ≤ min n p :=
    (integral_div_add_le_integral_div_add (ξ := id) (ξ' := id) hμ hμi .rfl ha0 hν.1).trans hda
  have hn' : 𝐝[ν] < n := (hdν.trans (min_le_left _ _)).lt_of_ne fun h1 => by
    rw [h1, sub_self, mul_zero, zero_mul] at h
    exact hlam.ne h
  have hp' : 𝐝[ν] < p := (hdν.trans (min_le_right _ _)).lt_of_ne fun h1 => by
    rw [h1, div_self hp.ne', sub_self, mul_zero] at h
    exact hlam.ne h
  refine ⟨ν, ⟨hν0, hn', hp', h.symm⟩, fun y ⟨hy, hyn, hyp, he⟩ => ?_⟩
  rcases lt_trichotomy y ν with h1 | h1 | h1
  · exact absurd (randomFeatures_lt hμ hμi hp hy h1 hyn hyp) (by rw [← he, h]; exact lt_irrefl _)
  · exact h1
  · exact absurd (randomFeatures_lt hμ hμi hp hν0 h1 hn' hp') (by rw [← he, h]; exact lt_irrefl _)

/-- **The kernel limit**: when the number of features tends to infinity, the effective
regularisation converges to the one of kernel ridge regression. -/
theorem tendsto_randomFeatures_kernelLimit (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (hμi : Integrable (fun s => s / (s + 1)) μ) (hlam : 0 < lam) {νK : ℝ} (hK : 0 < νK)
    (hKe : lam = νK * (n - 𝐝[νK])) {ν : ℝ → ℝ}
    (h : ∀ᶠ p in atTop, 0 < ν p ∧ 𝐝[ν p] < n ∧ 𝐝[ν p] < p ∧
      lam = ν p * (n - 𝐝[ν p]) * (1 - 𝐝[ν p] / p)) :
    Tendsto ν atTop (𝓝 νK) := by
  have hKn : 𝐝[νK] < n := sub_pos.1 (pos_of_mul_pos_right (hKe ▸ hlam) hK.le)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [h, eventually_gt_atTop 0] with p ⟨h0, hn, hp, he⟩ hp0
    refine ha.trans_le (not_lt.1 fun hc => ?_)
    have h1 : ν p * (n - 𝐝[ν p]) < νK * (n - 𝐝[νK]) := by
      have h2 : 𝐝[νK] ≤ 𝐝[ν p] :=
        integral_div_add_le_integral_div_add (ξ := id) (ξ' := id) hμ hμi .rfl h0 hc.le
      exact mul_lt_mul hc (by linarith) (sub_pos.2 hn) hK.le
    have h3 : 1 - 𝐝[ν p] / p ≤ 1 :=
      sub_le_self _ (div_nonneg (integral_div_add_nonneg (ξ := id) hμ h0) hp0.le)
    have h4 := mul_le_of_le_one_right (mul_nonneg h0.le (sub_pos.2 hn).le) h3
    linarith
  have hb0 : 0 < b := hK.trans hb
  have hdb : 𝐝[b] ≤ 𝐝[νK] :=
    integral_div_add_le_integral_div_add (ξ := id) (ξ' := id) hμ hμi .rfl hK hb.le
  have hGb : lam < b * (n - 𝐝[b]) := hKe.trans_lt
    (mul_lt_mul hb (by linarith) (sub_pos.2 hKn) hb0.le)
  have hlim : Tendsto (fun p => b * (n - 𝐝[b]) * (1 - 𝐝[b] / p)) atTop
      (𝓝 (b * (n - 𝐝[b]))) := by
    simpa using ((tendsto_const_nhds (x := 𝐝[b])).div_atTop tendsto_id).const_sub 1
      |>.const_mul (b * (n - 𝐝[b]))
  filter_upwards [h, hlim.eventually_const_lt hGb, eventually_gt_atTop 0,
    eventually_gt_atTop 𝐝[b]] with p ⟨h0, hn, hp, he⟩ hG hp0 hdp
  exact randomFeatures_solution_lt hμ hμi hp0 hb0 (hdb.trans_lt hKn) hdp he hG

private theorem integrable_sq_div_add (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (hμi : Integrable (fun s => s / (s + 1)) μ) (hν : 0 < ν) :
    Integrable (fun s => (s / (s + ν)) ^ 2) μ := by
  refine (integrable_div_add_of_pos (ξ := id) hμ hμi hν).mono'
    (by fun_prop : Measurable fun s : ℝ => (s / (s + ν)) ^ 2).aestronglyMeasurable
    (hμ.mono fun s hs => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_of_le_one (div_nonneg hs (add_nonneg hs hν.le))
    (div_le_one_of_le₀ (le_add_of_nonneg_right hν.le) (add_nonneg hs hν.le)) two_ne_zero

/-- `df₁ ν - df₂ ν = ν ∫ s / (s + ν)² ∂μ`. -/
private theorem integral_div_add_sub_integral_sq (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (hμi : Integrable (fun s => s / (s + 1)) μ) (hν : 0 < ν) :
    𝐝[ν] - ∫ s, (s / (s + ν)) ^ 2 ∂μ = ν * ∫ s, s / (s + ν) ^ 2 ∂μ := by
  have h1 : Integrable (fun s => s / (s + ν)) μ :=
    integrable_div_add_of_pos (ξ := id) hμ hμi hν
  rw [← integral_sub h1 (integrable_sq_div_add hμ hμi hν), ← integral_const_mul]
  refine integral_congr_ae (hμ.mono fun s hs => ?_)
  have : s + ν ≠ 0 := (add_pos_of_nonneg_of_pos hs hν).ne'
  field_simp
  ring

/-- **The variance functions in the kernel limit**: as `p → ∞` along the solutions,
`χ = (∫ s / (s + ν)²) / (p - df₂ ν)` tends to zero and
`Υ = p / n * ((1 - x)² + x² df₂ ν / (p - df₂ ν))`, where `x = ν₁ / ν₂ = 1 - df₁ ν / p` and
`df₂ ν = ∫ (s / (s + ν))² ∂μ`, tends to `df₂ νK / n`. -/
theorem tendsto_randomFeatures_variance_kernelLimit (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (hμi : Integrable (fun s => s / (s + 1)) μ) (hn : 0 < n) (hlam : 0 < lam) {νK : ℝ}
    (hK : 0 < νK) (hKe : lam = νK * (n - 𝐝[νK])) {ν : ℝ → ℝ}
    (h : ∀ᶠ p in atTop, 0 < ν p ∧ 𝐝[ν p] < n ∧ 𝐝[ν p] < p ∧
      lam = ν p * (n - 𝐝[ν p]) * (1 - 𝐝[ν p] / p)) :
    Tendsto (fun p => (∫ s, s / (s + ν p) ^ 2 ∂μ) / (p - ∫ s, (s / (s + ν p)) ^ 2 ∂μ))
        atTop (𝓝 0) ∧
      Tendsto (fun p => p / n * ((1 - (1 - 𝐝[ν p] / p)) ^ 2 + (1 - 𝐝[ν p] / p) ^ 2 *
          ((∫ s, (s / (s + ν p)) ^ 2 ∂μ) / (p - ∫ s, (s / (s + ν p)) ^ 2 ∂μ))))
        atTop (𝓝 ((∫ s, (s / (s + νK)) ^ 2 ∂μ) / n)) := by
  have hνlim := tendsto_randomFeatures_kernelLimit hμ hμi hlam hK hKe h
  have hd : Tendsto (fun p => 𝐝[ν p]) atTop (𝓝 𝐝[νK]) :=
    (continuousAt_integral_div_add (ξ := id) hμ hμi hK).tendsto.comp hνlim
  have hd2 : Tendsto (fun p => ∫ s, (s / (s + ν p)) ^ 2 ∂μ) atTop
      (𝓝 (∫ s, (s / (s + νK)) ^ 2 ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s => s / (s + νK / 2))
      (.of_forall fun p =>
        (by fun_prop : Measurable fun s : ℝ => (s / (s + ν p)) ^ 2).aestronglyMeasurable) ?_
      (integrable_div_add_of_pos (ξ := id) hμ hμi (half_pos hK)) (hμ.mono fun s hs => ?_)
    · filter_upwards [hνlim.eventually_const_lt (half_lt_self hK)] with p hp
      refine hμ.mono fun s hs => ?_
      have h0 : 0 < ν p := (half_pos hK).trans hp
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine (pow_le_of_le_one (div_nonneg hs (add_nonneg hs h0.le))
        (div_le_one_of_le₀ (le_add_of_nonneg_right h0.le) (add_nonneg hs h0.le))
        two_ne_zero).trans ?_
      exact div_le_div_of_nonneg_left hs (add_pos_of_nonneg_of_pos hs (half_pos hK))
        (by linarith)
    · exact (tendsto_const_nhds.div (hνlim.const_add s)
        (add_pos_of_nonneg_of_pos hs hK).ne').pow 2
  have hgap : Tendsto (fun p => p - ∫ s, (s / (s + ν p)) ^ 2 ∂μ) atTop atTop :=
    (tendsto_id.atTop_add hd2.neg).congr fun p => (sub_eq_add_neg p _).symm
  constructor
  · refine Tendsto.div_atTop (((hd.sub hd2).div hνlim hK.ne').congr' ?_) hgap
    filter_upwards [h] with p ⟨h0, _⟩
    rw [Pi.div_apply, integral_div_add_sub_integral_sq hμ hμi h0,
      mul_div_cancel_left₀ _ h0.ne']
  have hx := hd.div_atTop tendsto_id
  have hy := hd2.div_atTop tendsto_id
  have hlim := (((hd.mul hx).add ((((hx.const_sub 1).pow 2).mul hd2).div (hy.const_sub 1)
    (by norm_num))).div_const n)
  rw [mul_zero, zero_add, sub_zero, one_pow, one_mul, div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0, hgap.eventually_gt_atTop 0] with p hp0 hp2
  have h1 : p - ∫ s, (s / (s + ν p)) ^ 2 ∂μ ≠ 0 := hp2.ne'
  simp only [Pi.div_apply, id_eq]
  field_simp
  ring

/-- **The approximation limit**: when the number of samples tends to infinity, the effective
regularisation converges to the solution of `df ν = p`. -/
theorem tendsto_randomFeatures_approximationLimit (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (hμi : Integrable (fun s => s / (s + 1)) μ) (hp : 0 < p) {νA : ℝ}
    (hA : 0 < νA) (hAe : 𝐝[νA] = p) {ν : ℝ → ℝ}
    (h : ∀ᶠ n in atTop, 0 < ν n ∧ 𝐝[ν n] < n ∧ 𝐝[ν n] < p ∧
      lam = ν n * (n - 𝐝[ν n]) * (1 - 𝐝[ν n] / p)) :
    Tendsto ν atTop (𝓝 νA) := by
  have hpos : μ (Ioi 0) ≠ 0 :=
    measure_Ioi_ne_zero_of_integral_div_add_ne_zero (ν := νA) hμ (hAe ▸ hp.ne')
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [h] with m ⟨h0, _, hmp, _⟩
    refine ha.trans (not_le.1 fun hc => ?_)
    have := integral_div_add_le_integral_div_add (ξ := id) (ξ' := id) hμ hμi .rfl h0 hc
    simp only [id_eq] at this
    linarith
  have hb0 : 0 < b := hA.trans hb
  have hdb : 𝐝[b] < p := hAe ▸ strictAntiOn_integral_div_add hμ hμi hpos hA hb0 hb
  have hfac : 0 < 1 - 𝐝[b] / p := sub_pos.2 ((div_lt_one hp).2 hdb)
  have hlim : Tendsto (fun m : ℝ => b * (m - 𝐝[b]) * (1 - 𝐝[b] / p)) atTop atTop :=
    ((tendsto_atTop_add_const_right _ (-𝐝[b]) tendsto_id).const_mul_atTop hb0).atTop_mul_const
      hfac
  filter_upwards [h, hlim.eventually_gt_atTop lam, eventually_gt_atTop 𝐝[b]] with m
    ⟨h0, hn, hmp, he⟩ hG hdm
  exact randomFeatures_solution_lt hμ hμi hp hb0 hdm hdb he hG

/-- **The ridgeless limit**: as the penalty vanishes, the effective regularisation converges to
the solution of `df ν = min n p`. -/
theorem tendsto_randomFeatures_ridgeless (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (hμi : Integrable (fun s => s / (s + 1)) μ) (hn : 0 < n) (hp : 0 < p) {ν₀ : ℝ}
    (h0 : 0 < ν₀) (h0e : 𝐝[ν₀] = min n p) {ν : ℝ → ℝ}
    (h : ∀ lam, 0 < lam → 0 < ν lam ∧ 𝐝[ν lam] < n ∧ 𝐝[ν lam] < p ∧
      lam = ν lam * (n - 𝐝[ν lam]) * (1 - 𝐝[ν lam] / p)) :
    Tendsto ν (𝓝[>] 0) (𝓝 ν₀) := by
  have hm : 0 < min n p := lt_min hn hp
  have hpos : μ (Ioi 0) ≠ 0 :=
    measure_Ioi_ne_zero_of_integral_div_add_ne_zero (ν := ν₀) hμ (h0e ▸ hm.ne')
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    obtain ⟨hl, hln, hlp, -⟩ := h lam hlam
    refine ha.trans (not_le.1 fun hc => ?_)
    have h1 := integral_div_add_le_integral_div_add (ξ := id) (ξ' := id) hμ hμi .rfl hl
      hc
    simp only [id_eq] at h1
    exact (lt_min hln hlp).not_ge (h0e ▸ h1)
  have hb0 : 0 < b := h0.trans hb
  have hdb : 𝐝[b] < min n p := h0e ▸ strictAntiOn_integral_div_add hμ hμi hpos h0 hb0 hb
  have hdn := hdb.trans_le (min_le_left _ _)
  have hdp := hdb.trans_le (min_le_right _ _)
  have hG : 0 < b * (n - 𝐝[b]) * (1 - 𝐝[b] / p) :=
    mul_pos (mul_pos hb0 (sub_pos.2 hdn)) (sub_pos.2 ((div_lt_one hp).2 hdp))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hG)]
    with lam (hlam : 0 < lam) (hsmall : lam < _)
  obtain ⟨hl, -, -, he⟩ := h lam hlam
  exact randomFeatures_solution_lt hμ hμi hp hb0 hdn hdp he hsmall

/-- **At `df ν = p` the variance coefficient `χ ν` equals `ν⁻¹`**: the identity behind the
underparametrised and approximation limits. -/
theorem integral_div_add_sq_div_sub_eq_inv (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (hμi : Integrable (fun s => s / (s + 1)) μ) (hν : 0 < ν) (hd : 𝐝[ν] = p)
    (hχ : (∫ s, (s / (s + ν)) ^ 2 ∂μ) ≠ p) :
    (∫ s, s / (s + ν) ^ 2 ∂μ) / (p - ∫ s, (s / (s + ν)) ^ 2 ∂μ) = ν⁻¹ := by
  have h3 : p - ∫ s, (s / (s + ν)) ^ 2 ∂μ = ν * ∫ s, s / (s + ν) ^ 2 ∂μ :=
    hd ▸ integral_div_add_sub_integral_sq hμ hμi hν
  have h4 : ν * ∫ s, s / (s + ν) ^ 2 ∂μ ≠ 0 := h3 ▸ sub_ne_zero.2 hχ.symm
  rw [h3, div_mul_cancel_right₀ (right_ne_zero_of_mul h4)]

end MeasureTheory
