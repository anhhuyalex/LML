/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.IsoperimetricProfile
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.MillsRatio
import TauCeti.Probability.Hazard

/-!
# The Gaussian isoperimetric function near zero under scaling

Let `I = φ ∘ Φ⁻¹` be the Gaussian isoperimetric function and `ρ (x) = I (x) / x`. If `x` is the
probability that a standard Gaussian variable exceeds `t`, then `ρ (x)` is the hazard rate at `t`.
We show that `ρ (x) ^ 2` has nearly the slope `-2` as a function of `log x`: for all `x` and `y` in
`(0, 1)` the difference `|ρ (x) ^ 2 - ρ (y) ^ 2|` is at most `2 |log x - log y|`, and
`ρ (ε a) ^ 2 - ρ (ε) ^ 2` tends to `-2 log a` as `ε` decreases to `0`. So
`ρ (ε) (ρ (ε a) - ρ (ε))` tends to `- log a`. This is the second term of the expansion of `I` at
zero, and it turns isoperimetric inequalities into inequalities for the entropy.

## Main results

* `TauCeti.Probability.abs_sq_gaussianIsoperimetricProfile_div_sub_sq_le`.
* `TauCeti.Probability.tendsto_gaussianIsoperimetricProfile_div_atTop`.
* `TauCeti.Probability.tendsto_gaussianIsoperimetricProfile_div_mul_sub`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Lemma 10.3 and Exercise 10.10.
-/

public section

open Filter ProbabilityTheory Real Set
open scoped Topology

namespace TauCeti.Probability

variable {x y : ℝ}

/-- A point of `(0, 1)` is a Gaussian tail, and `I (x) / x` is the hazard rate there. -/
private lemma exists_tail_eq (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∃ t, 1 - cdf (gaussianReal 0 1) t = x ∧ gaussianIsoperimetricProfile x / x =
      gaussianHazard t := by
  refine ⟨MeasureTheory.Measure.quantile (gaussianReal 0 1) (1 - x), ?_⟩
  have h : cdf (gaussianReal 0 1) (MeasureTheory.Measure.quantile (gaussianReal 0 1) (1 - x)) =
      1 - x := cdf_quantile_gaussianReal 0 one_ne_zero ⟨sub_pos.2 hx.2, sub_lt_self 1 hx.1⟩
  refine ⟨by rw [h, sub_sub_cancel], ?_⟩
  have h' := gaussianIsoperimetricProfile_cdf
    (MeasureTheory.Measure.quantile (gaussianReal 0 1) (1 - x))
  rw [h, gaussianIsoperimetricProfile_one_sub] at h'
  rw [gaussianHazard_def, h, sub_sub_cancel, h']

/-- The point at which the Gaussian tail is `x` tends to infinity as `x` decreases to `0`. -/
private lemma eventually_lt_of_tail_eq (K : ℝ) :
    ∀ᶠ x in 𝓝[>] 0, ∀ t, 1 - cdf (gaussianReal 0 1) t = x → K < t := by
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (cdf_gaussianReal_lt_one 0 one_ne_zero K))]
    with x hx t ht
  by_contra! h
  linarith only [monotone_cdf (gaussianReal 0 1) h, hx.2, ht]

/-- The mean value theorem for the squared hazard rate and the logarithm of the tail. -/
private lemma exists_sq_gaussianHazard_sub_eq (s t : ℝ) : ∃ ξ, min s t ≤ ξ ∧
    gaussianHazard s ^ 2 - gaussianHazard t ^ 2 = 2 * (gaussianHazard ξ * (gaussianHazard ξ - ξ)) *
      (log (1 - cdf (gaussianReal 0 1) t) - log (1 - cdf (gaussianReal 0 1) s)) := by
  have hF (x : ℝ) : HasDerivAt (fun x => gaussianHazard x ^ 2)
      (2 * gaussianHazard x * (gaussianHazard x * (gaussianHazard x - x))) x := by
    simpa using (hasDerivAt_gaussianHazard x).fun_pow 2
  have hG (x : ℝ) : HasDerivAt (fun x ↦ log (1 - cdf (gaussianReal 0 1) x))
      (-gaussianHazard x) x := by
    simpa only [gaussianHazard_def, neg_neg] using (hasDerivAt_neg_log_one_sub_cdf
      (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x)
      (cdf_gaussianReal_lt_one 0 one_ne_zero x)).fun_neg
  have key {s t : ℝ} (hst : s < t) : ∃ ξ, s ≤ ξ ∧
      gaussianHazard s ^ 2 - gaussianHazard t ^ 2 =
        2 * (gaussianHazard ξ * (gaussianHazard ξ - ξ)) *
          (log (1 - cdf (gaussianReal 0 1) t) - log (1 - cdf (gaussianReal 0 1) s)) := by
    obtain ⟨ξ, hξ, h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope _ _ hst
      (HasDerivAt.continuousOn fun x _ => hF x) (fun x _ => hF x) _ _
      (HasDerivAt.continuousOn fun x _ => hG x) (fun x _ => hG x)
    refine ⟨ξ, hξ.1.le, mul_left_cancel₀ (gaussianHazard_pos ξ).ne' ?_⟩
    linear_combination -h
  rcases lt_trichotomy s t with h | rfl | h
  · rw [min_eq_left h.le]
    exact key h
  · exact ⟨s, (min_self s).le, by simp⟩
  · rw [min_eq_right h.le]
    obtain ⟨ξ, hξ, h⟩ := key h
    exact ⟨ξ, hξ, by linear_combination -h⟩

/-- The derivative of the hazard rate tends to one. -/
private lemma tendsto_gaussianHazard_mul_sub :
    Tendsto (fun t => gaussianHazard t * (gaussianHazard t - t)) atTop (𝓝 1) := by
  have hlim : Tendsto (fun t : ℝ => 1 - 2 / t ^ 2) atTop (𝓝 1) := by
    simpa using ((tendsto_pow_atTop two_ne_zero).const_div_atTop (2 : ℝ)).const_sub (1 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_
    (.of_forall fun t => (gaussianHazard_mul_sub_lt_one t).le)
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht0 : 0 < t := one_pos.trans_le ht
  have hs : t + 4 / t - 8 / t ^ 3 ≤ √(t ^ 2 + 8) := by
    refine le_sqrt_of_sq_le ?_
    have h : t ^ 2 + 8 - (t + 4 / t - 8 / t ^ 3) ^ 2 = 64 * (t ^ 2 - 1) / t ^ 6 := by
      field
    have h2 : 0 ≤ 64 * (t ^ 2 - 1) / t ^ 6 :=
      div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 (one_le_pow₀ ht))) (by positivity)
    linarith only [h, h2]
  have h1 : 1 / t - 2 / t ^ 3 ≤ gaussianHazard t - t := by
    have h : 1 / t - 2 / t ^ 3 = (4 / t - 8 / t ^ 3) / 4 := by ring
    linarith only [h, hs, three_mul_add_sqrt_sq_add_eight_div_four_lt_gaussianHazard t]
  calc 1 - 2 / t ^ 2 = t * (1 / t - 2 / t ^ 3) := by field
    _ ≤ t * (gaussianHazard t - t) := mul_le_mul_of_nonneg_left h1 ht0.le
    _ ≤ gaussianHazard t * (gaussianHazard t - t) :=
      mul_le_mul_of_nonneg_right (lt_gaussianHazard t).le (sub_pos.2 (lt_gaussianHazard t)).le

/-- **The square of `I (x) / x` is a Lipschitz function of `log x`** with the constant `2`. -/
theorem abs_sq_gaussianIsoperimetricProfile_div_sub_sq_le (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    |(gaussianIsoperimetricProfile x / x) ^ 2 - (gaussianIsoperimetricProfile y / y) ^ 2| ≤
      2 * |log x - log y| := by
  obtain ⟨s, hs, hs'⟩ := exists_tail_eq hx
  obtain ⟨t, ht, ht'⟩ := exists_tail_eq hy
  obtain ⟨ξ, -, h⟩ := exists_sq_gaussianHazard_sub_eq s t
  have h2 : |2 * (gaussianHazard ξ * (gaussianHazard ξ - ξ))| ≤ 2 := by
    rw [abs_of_pos (mul_pos two_pos (gaussianHazard_mul_sub_pos ξ))]
    exact mul_le_of_le_one_right two_pos.le (gaussianHazard_mul_sub_lt_one ξ).le
  rw [hs, ht] at h
  rw [hs', ht', h, abs_mul]
  exact mul_le_mul h2 (abs_sub_comm _ _).le (abs_nonneg _) two_pos.le

/-- The quotient `I (x) / x` is antitone on `(0, 1)`. -/
theorem antitoneOn_gaussianIsoperimetricProfile_div :
    AntitoneOn (fun x => gaussianIsoperimetricProfile x / x) (Ioo 0 1) := by
  intro x hx y hy hxy
  obtain ⟨s, hs, hs'⟩ := exists_tail_eq hx
  obtain ⟨t, ht, ht'⟩ := exists_tail_eq hy
  obtain ⟨ξ, -, h⟩ := exists_sq_gaussianHazard_sub_eq s t
  beta_reduce
  rw [hs', ht']
  refine (pow_le_pow_iff_left₀ (gaussianHazard_pos t).le (gaussianHazard_pos s).le two_ne_zero).1
    (sub_nonneg.1 ?_)
  rw [h, hs, ht]
  exact mul_nonneg (mul_nonneg two_pos.le (gaussianHazard_mul_sub_pos ξ).le)
    (sub_nonneg.2 (log_le_log hx.1 hxy))

/-- The quotient `I (x) / x` tends to infinity as `x` decreases to `0`. -/
theorem tendsto_gaussianIsoperimetricProfile_div_atTop :
    Tendsto (fun x => gaussianIsoperimetricProfile x / x) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.2 fun K => ?_
  filter_upwards [eventually_lt_of_tail_eq K, Ioo_mem_nhdsGT one_pos] with x hxK hx
  obtain ⟨t, ht, ht'⟩ := exists_tail_eq hx
  exact ht' ▸ ((hxK t ht).trans (lt_gaussianHazard t)).le

/-- Multiplication by a positive number preserves convergence to `0` from the right. -/
private lemma tendsto_mul_const_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun ε : ℝ => ε * a) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun ε hε => mul_pos hε ha⟩
  simpa using (tendsto_id.mul_const a).mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)))

/-- The difference of the squares of `I (x) / x` at the points `ε a` and `ε` tends to `-2 log a`. -/
private lemma tendsto_sq_gaussianIsoperimetricProfile_div_sub {a : ℝ} (ha : 0 < a) :
    Tendsto (fun ε => (gaussianIsoperimetricProfile (ε * a) / (ε * a)) ^ 2 -
      (gaussianIsoperimetricProfile ε / ε) ^ 2) (𝓝[>] 0) (𝓝 (-2 * log a)) := by
  have hεa : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * a ∈ Ioo (0 : ℝ) 1 :=
    tendsto_mul_const_nhdsGT_zero ha (Ioo_mem_nhdsGT one_pos)
  choose! t ht ht' using fun x (hx : x ∈ Ioo (0 : ℝ) 1) => exists_tail_eq hx
  choose! ξ hξ h using exists_sq_gaussianHazard_sub_eq
  have htop : Tendsto t (𝓝[>] 0) atTop := by
    refine tendsto_atTop.2 fun K => ?_
    filter_upwards [eventually_lt_of_tail_eq K, Ioo_mem_nhdsGT one_pos] with x hxK hx
      using (hxK _ (ht x hx)).le
  have hmul := tendsto_mul_const_nhdsGT_zero ha
  have hξt : Tendsto (fun ε => ξ (t (ε * a)) (t ε)) (𝓝[>] 0) atTop := by
    refine tendsto_atTop.2 fun K => ?_
    filter_upwards [(htop.comp hmul).eventually_ge_atTop K, htop.eventually_ge_atTop K]
      with ε h1 h2 using (le_min h1 h2).trans (hξ _ _)
  have hlim := ((tendsto_gaussianHazard_mul_sub.comp hξt).const_mul 2).mul_const (-log a)
  rw [mul_one, mul_neg, ← neg_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [hεa, Ioo_mem_nhdsGT one_pos] with ε h1 h2
  have h' := h (t (ε * a)) (t ε)
  rw [ht _ h1, ht _ h2, log_mul h2.1.ne' ha.ne'] at h'
  rw [ht' _ h1, ht' _ h2, h']
  simp only [Function.comp_apply]
  ring

/-- **The quotient `I (x) / x` varies slowly at zero**: its values at the points `ε a` and `ε` have
a ratio that tends to `1`. -/
theorem tendsto_gaussianIsoperimetricProfile_div_div {a : ℝ} (ha : 0 < a) :
    Tendsto (fun ε => (gaussianIsoperimetricProfile (ε * a) / (ε * a)) /
      (gaussianIsoperimetricProfile ε / ε)) (𝓝[>] 0) (𝓝 1) := by
  have hr := tendsto_gaussianIsoperimetricProfile_div_atTop
  have h := ((tendsto_sq_gaussianIsoperimetricProfile_div_sub ha).div_atTop
    ((tendsto_pow_atTop two_ne_zero).comp hr)).const_add 1
  rw [add_zero] at h
  have h2 := (continuous_sqrt.tendsto 1).comp h
  rw [sqrt_one] at h2
  refine h2.congr' ?_
  filter_upwards [hr.eventually_gt_atTop 0, self_mem_nhdsWithin] with ε hε h0
  have h0' : 0 ≤ gaussianIsoperimetricProfile (ε * a) / (ε * a) :=
    div_nonneg (gaussianIsoperimetricProfile_nonneg _) (mul_pos h0 ha).le
  simp only [Function.comp_apply]
  rw [sub_div, div_self (pow_pos hε 2).ne', add_sub_cancel, ← div_pow]
  exact sqrt_sq (div_nonneg h0' hε.le)

/-- The product `ρ (x) (ρ (y) - ρ (x))` with `ρ (x) = I (x) / x` is at most `2 |log y - log x|` in
absolute value. -/
theorem abs_gaussianIsoperimetricProfile_div_mul_sub_le (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    |gaussianIsoperimetricProfile x / x *
      (gaussianIsoperimetricProfile y / y - gaussianIsoperimetricProfile x / x)| ≤
        2 * |log y - log x| := by
  have h0 {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) : 0 < gaussianIsoperimetricProfile z / z :=
    div_pos (gaussianIsoperimetricProfile_pos_iff.2 hz) hz.1
  refine le_trans ?_ (abs_sq_gaussianIsoperimetricProfile_div_sub_sq_le hy hx)
  rw [sq_sub_sq, abs_mul, abs_mul]
  refine mul_le_mul_of_nonneg_right (abs_le_abs_of_nonneg (h0 hx).le ?_) (abs_nonneg _)
  exact le_add_of_nonneg_left (h0 hy).le

/-- **The second term of the Gaussian isoperimetric function at zero.** With `ρ (x) = I (x) / x` the
product `ρ (ε) (ρ (ε a) - ρ (ε))` tends to `- log a` as `ε` decreases to `0`. -/
theorem tendsto_gaussianIsoperimetricProfile_div_mul_sub {a : ℝ} (ha : 0 < a) :
    Tendsto (fun ε => gaussianIsoperimetricProfile ε / ε *
      (gaussianIsoperimetricProfile (ε * a) / (ε * a) - gaussianIsoperimetricProfile ε / ε))
      (𝓝[>] 0) (𝓝 (-log a)) := by
  have hr := tendsto_gaussianIsoperimetricProfile_div_atTop
  have h := (tendsto_sq_gaussianIsoperimetricProfile_div_sub ha).div
    ((tendsto_gaussianIsoperimetricProfile_div_div ha).add_const 1) (by norm_num)
  have he : -2 * log a / (1 + 1) = -log a := by ring
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [hr.eventually_gt_atTop 0, self_mem_nhdsWithin] with ε hε h0
  have h0' : 0 ≤ gaussianIsoperimetricProfile (ε * a) / (ε * a) :=
    div_nonneg (gaussianIsoperimetricProfile_nonneg _) (mul_pos h0 ha).le
  simp only [Pi.div_apply]
  generalize gaussianIsoperimetricProfile (ε * a) / (ε * a) = p at *
  generalize gaussianIsoperimetricProfile ε / ε = q at *
  have hpq : p / q + 1 ≠ 0 := by positivity
  rw [div_eq_iff hpq]
  field

end TauCeti.Probability
