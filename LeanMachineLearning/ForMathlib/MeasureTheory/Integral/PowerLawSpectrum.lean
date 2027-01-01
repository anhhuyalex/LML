/-
Copyright (c) 2027 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.Ridge.RidgeEffectiveRegularization

/-!
# The ridge parameter of a power law spectrum

The spectrum is `ζ u ^ (-p)` for `u` uniform on `(0, 1]`, the limit of the eigenvalues
`ζ (n / j) ^ p`, `j ≤ n`. The ridge parameter `κ` with `1 / α` degrees of freedom solves
`∫ s / (s + κ) = 1 / α`. It has no closed form; this file gives its behaviour at both ends.

## Main results

* `MeasureTheory.integral_rpow_div_one_add_rpow`:
  `∫₀^∞ x ^ q / (1 + x ^ p) = (π / p) / sin (π (q + 1) / p)`.
* `MeasureTheory.existsUnique_powerLaw_ridgeParameter`: `κ` exists and is unique for `α > 1`.
* `MeasureTheory.tendsto_powerLaw_ridgeParameter_div_rpow`: for `p > 1`,
  `κ / α ^ p → ζ ((π / p) / sin (π / p)) ^ p` as `α → ∞`.
* `MeasureTheory.tendsto_powerLaw_ridgeParameter_div_one_sub_inv`: `κ / (1 - 1 / α) → ζ (p + 1)`
  as `α → 1`.
-/

public section

open MeasureTheory Set Filter Real
open scoped Topology

namespace MeasureTheory

/-- `∫₀^∞ x ^ q / (1 + x ^ p) = (π / p) / sin (π (q + 1) / p)` for `-1 < q` and `q + 1 < p`, by
writing `1 / a = ∫₀^∞ e ^ (-a t)` and Euler's reflection formula. -/
theorem integral_rpow_div_one_add_rpow {p q : ℝ} (hq : -1 < q) (hpq : q + 1 < p) :
    ∫ x in Ioi (0 : ℝ), x ^ q / (1 + x ^ p) = π / p / sin (π * ((q + 1) / p)) := by
  have hp : 0 < p := by linarith
  set s := (q + 1) / p with hs
  have hs0 : 0 < s := div_pos (by linarith) hp
  have hs1 : s < 1 := (div_lt_one hp).2 hpq
  have hG : 0 < 1 / p * Gamma s := mul_pos (one_div_pos.2 hp) (Gamma_pos_of_pos hs0)
  have hof {f : ℝ → ℝ} {v : ℝ} (hf : ∫ x in Ioi 0, f x = v) (hv : 0 < v)
      (h0 : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x) :
      ∫⁻ x in Ioi 0, ENNReal.ofReal (f x) = ENNReal.ofReal v := by
    rw [← hf, ofReal_integral_eq_lintegral_ofReal
      (Integrable.of_integral_ne_zero (hf ▸ hv.ne'))
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ h0))]
  have hx : ∀ x ∈ Ioi (0 : ℝ), ENNReal.ofReal (x ^ q / (1 + x ^ p)) =
      ∫⁻ t in Ioi 0, ENNReal.ofReal (x ^ q * exp (-(1 + x ^ p) * t)) := fun x (hx : 0 < x) => by
    have ha : 0 < 1 + x ^ p := by positivity
    refine (hof ?_ (by positivity) fun t _ => by positivity).symm
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos ha) 0, mul_zero, exp_zero,
      neg_div_neg_eq, mul_one_div]
  have ht : ∀ t ∈ Ioi (0 : ℝ),
      ∫⁻ x in Ioi 0, ENNReal.ofReal (x ^ q * exp (-(1 + x ^ p) * t)) =
        ENNReal.ofReal (1 / p * Gamma s * (exp (-t) * t ^ (-s))) := fun t (ht : 0 < t) => by
    refine hof ?_ (mul_pos hG (by positivity)) fun x (hx : 0 < x) => by positivity
    have e (x : ℝ) : x ^ q * exp (-(1 + x ^ p) * t) =
        exp (-t) * (x ^ q * exp (-t * x ^ p)) := by
      rw [show -(1 + x ^ p) * t = -t + -t * x ^ p by ring, exp_add]
      ring
    simp only [e]
    rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_rpow hp hq ht, neg_div, ← hs]
    ring
  have hΓ : ∫ t in Ioi (0 : ℝ), exp (-t) * t ^ (-s) = Gamma (1 - s) := by
    rw [Gamma_eq_integral (sub_pos.2 hs1), sub_sub_cancel_left]
  have htot : ∫⁻ x in Ioi 0, ENNReal.ofReal (x ^ q / (1 + x ^ p)) =
      ENNReal.ofReal (1 / p * Gamma s * Gamma (1 - s)) := by
    rw [setLIntegral_congr_fun measurableSet_Ioi hx, lintegral_lintegral_swap (by fun_prop),
      setLIntegral_congr_fun measurableSet_Ioi ht]
    refine hof ?_ (mul_pos hG (Gamma_pos_of_pos (sub_pos.2 hs1))) fun t (ht : 0 < t) =>
      mul_nonneg hG.le (by positivity)
    rw [integral_const_mul, hΓ]
  rw [integral_eq_lintegral_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x (hx : 0 < x) => by positivity))
    (by fun_prop : Measurable fun x : ℝ => x ^ q / (1 + x ^ p)).aestronglyMeasurable,
    htot, ENNReal.toReal_ofReal
    (mul_pos hG (Gamma_pos_of_pos (sub_pos.2 hs1))).le, mul_assoc, Gamma_mul_Gamma_one_sub]
  ring

/-- `F c = ∫₀¹ du / (1 + c u ^ p)`, the degrees of freedom at `κ = c ζ`. -/
local notation "F[" p ", " c "]" => ∫ u in Ioc (0 : ℝ) 1, (1 + c * u ^ p)⁻¹

private lemma integrableOn_inv_one_add_mul_rpow {p c : ℝ} (hp : 0 ≤ p) (hc : 0 ≤ c) :
    IntegrableOn (fun u : ℝ => (1 + c * u ^ p)⁻¹) (Ioc 0 1) := by
  refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
  refine ContinuousOn.inv₀ (by fun_prop (disch := assumption)) fun u hu => ?_
  have := mul_nonneg hc (rpow_nonneg hu.1 p)
  positivity

/-- The degrees of freedom of the power law spectrum at `κ`. -/
private lemma integral_powerLaw_div {p ζ κ : ℝ} (hζ : 0 < ζ) :
    ∫ u in Ioc (0 : ℝ) 1, ζ * u ^ (-p) / (ζ * u ^ (-p) + κ) = F[p, κ / ζ] := by
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  have h : u ^ p ≠ 0 := (rpow_pos_of_pos hu.1 p).ne'
  simp only [rpow_neg hu.1.le]
  field_simp

/-- `1 - F c` is between `c / ((p + 1) (1 + c))` and `c / (p + 1)`. -/
private lemma one_sub_integral_mem_Icc {p c : ℝ} (hp : 0 ≤ p) (hc : 0 ≤ c) :
    1 - F[p, c] ∈ Icc (c / (1 + c) / (p + 1)) (c / (p + 1)) := by
  have hi := integrableOn_inv_one_add_mul_rpow hp hc
  have hpow : IntegrableOn (fun u : ℝ => u ^ p) (Ioc 0 1) :=
    (continuous_rpow_const hp).integrableOn_Ioc
  have hm : ∫ u in Ioc (0 : ℝ) 1, u ^ p = (p + 1)⁻¹ := by
    rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith)),
      one_rpow, zero_rpow (by linarith), sub_zero, one_div]
  have h1 : 1 - F[p, c] = ∫ u in Ioc (0 : ℝ) 1, (1 - (1 + c * u ^ p)⁻¹) := by
    rw [integral_sub (integrable_const _) hi]
    simp
  have hbd : ∀ u ∈ Ioc (0 : ℝ) 1, c / (1 + c) * u ^ p ≤ 1 - (1 + c * u ^ p)⁻¹ ∧
      1 - (1 + c * u ^ p)⁻¹ ≤ c * u ^ p := fun u hu => by
    have hu0 : 0 ≤ u ^ p := rpow_nonneg hu.1.le p
    have hu1 : u ^ p ≤ 1 := rpow_le_one hu.1.le hu.2 hp
    have hd : 0 < 1 + c * u ^ p := by positivity
    have e : 1 - (1 + c * u ^ p)⁻¹ = c * u ^ p / (1 + c * u ^ p) := by
      field_simp
      ring
    rw [e, div_mul_eq_mul_div]
    exact ⟨div_le_div_of_nonneg_left (mul_nonneg hc hu0) hd
      (by linarith [mul_le_of_le_one_right hc hu1]),
      div_le_self (mul_nonneg hc hu0) (by linarith [mul_nonneg hc hu0])⟩
  have hsub : IntegrableOn (fun u : ℝ => 1 - (1 + c * u ^ p)⁻¹) (Ioc 0 1) :=
    (integrable_const _).sub hi
  have hl : c / (1 + c) / (p + 1) = ∫ u in Ioc (0 : ℝ) 1, c / (1 + c) * u ^ p := by
    rw [integral_const_mul, hm, div_eq_mul_inv _ (p + 1)]
  have hr : c / (p + 1) = ∫ u in Ioc (0 : ℝ) 1, c * u ^ p := by
    rw [integral_const_mul, hm, div_eq_mul_inv]
  rw [h1, hl, hr]
  exact ⟨setIntegral_mono_on (hpow.const_mul _) hsub measurableSet_Ioc fun u hu => (hbd u hu).1,
    setIntegral_mono_on hsub (hpow.const_mul _) measurableSet_Ioc fun u hu => (hbd u hu).2⟩

/-- `c ^ (1 / p) F c → ∫₀^∞ dv / (1 + v ^ p)` as `c → ∞`. -/
private lemma tendsto_rpow_mul_integral {p : ℝ} (hp : 1 < p) :
    Tendsto (fun c => c ^ p⁻¹ * F[p, c]) atTop (𝓝 (π / p / sin (π / p))) := by
  have hp0 : 0 < p := one_pos.trans hp
  have hI : ∫ v in Ioi (0 : ℝ), (1 + v ^ p)⁻¹ = π / p / sin (π / p) := by
    have h := integral_rpow_div_one_add_rpow (p := p) (q := 0) (by norm_num) (by linarith)
    simpa only [rpow_zero, one_div, zero_add, ← div_eq_mul_inv] using h
  have hpos : 0 < π / p / sin (π / p) :=
    div_pos (div_pos pi_pos hp0) (sin_pos_of_pos_of_lt_pi (div_pos pi_pos hp0)
      (div_lt_self pi_pos hp))
  have hint : IntegrableOn (fun v : ℝ => (1 + v ^ p)⁻¹) (Ioi 0) :=
    Integrable.of_integral_ne_zero (hI ▸ hpos.ne')
  have h := (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id).comp
    (tendsto_rpow_atTop (inv_pos.2 hp0))
  rw [hI] at h
  refine h.congr' ((eventually_gt_atTop 0).mono fun c hc => ?_)
  change ∫ v in (0 : ℝ)..c ^ p⁻¹, (1 + v ^ p)⁻¹ = c ^ p⁻¹ * F[p, c]
  have hd : 0 < c ^ p⁻¹ := rpow_pos_of_pos hc _
  have e : F[p, c] = ∫ u in (0 : ℝ)..1, (1 + (c ^ p⁻¹ * u) ^ p)⁻¹ := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    simp only [mul_rpow hd.le hu.1.le, rpow_inv_rpow hc.le hp0.ne']
  rw [e, intervalIntegral.integral_comp_mul_left (fun v => (1 + v ^ p)⁻¹) hd.ne', mul_zero,
    mul_one, smul_eq_mul, mul_inv_cancel_left₀ hd.ne']

/-- **The ridge parameter of a power law spectrum exists and is unique** for `α > 1`. -/
theorem existsUnique_powerLaw_ridgeParameter {p ζ α : ℝ} (hζ : 0 < ζ) (hα : 1 < α) :
    ∃! κ : ℝ, 0 < κ ∧ ∫ u in Ioc (0 : ℝ) 1, ζ * u ^ (-p) / (ζ * u ^ (-p) + κ) = α⁻¹ := by
  have hpos : ∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) 1), 0 < ζ * u ^ (-p) :=
    (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun u hu =>
      mul_pos hζ (rpow_pos_of_pos hu.1 _))
  have hint : IntegrableOn (fun u : ℝ => ζ * u ^ (-p) / (ζ * u ^ (-p) + 1)) (Ioc 0 1) := by
    refine (integrable_const (1 : ℝ)).mono'
      (by fun_prop : Measurable fun u : ℝ =>
        ζ * u ^ (-p) / (ζ * u ^ (-p) + 1)).aestronglyMeasurable (hpos.mono fun u hu => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).2 (by linarith)
  have hsupp : ENNReal.ofReal α⁻¹ <
      volume.restrict (Ioc (0 : ℝ) 1) (Function.support fun u => ζ * u ^ (-p)) := by
    have h : Function.support (fun u => ζ * u ^ (-p)) ∈ ae (volume.restrict (Ioc (0 : ℝ) 1)) :=
      hpos.mono fun u hu => hu.ne'
    rw [measure_of_measure_compl_eq_zero (mem_ae_iff.1 h), Measure.restrict_apply_univ,
      Real.volume_Ioc, sub_zero]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (inv_lt_one_of_one_lt₀ hα)
  have h := existsUnique_integral_div_add_add_div_eq (μ := volume.restrict (Ioc (0 : ℝ) 1))
    (ξ := fun u => ζ * u ^ (-p)) (n := α⁻¹) (lam := 0) (hpos.mono fun u hu => hu.le) hint
    (inv_pos.2 (one_pos.trans hα)) le_rfl (.inr hsupp)
  simpa only [zero_div, add_zero] using h

/-- **Large `α`.** For `p > 1` the ridge parameter of the power law spectrum `ζ u ^ (-p)` grows
like `ζ ((π / p) / sin (π / p)) ^ p α ^ p`. -/
theorem tendsto_powerLaw_ridgeParameter_div_rpow {p ζ : ℝ} (hp : 1 < p) (hζ : 0 < ζ) {κ : ℝ → ℝ}
    (hκ : ∀ᶠ α in atTop, 0 < κ α ∧
      ∫ u in Ioc (0 : ℝ) 1, ζ * u ^ (-p) / (ζ * u ^ (-p) + κ α) = α⁻¹) :
    Tendsto (fun α => κ α / α ^ p) atTop (𝓝 (ζ * (π / p / sin (π / p)) ^ p)) := by
  have hp0 : 0 < p := one_pos.trans hp
  have h : ∀ᶠ α in atTop, 1 < α ∧ 0 < κ α / ζ ∧ F[p, κ α / ζ] = α⁻¹ := by
    filter_upwards [hκ, eventually_gt_atTop 1] with α hα h1
    exact ⟨h1, div_pos hα.1 hζ, integral_powerLaw_div hζ ▸ hα.2⟩
  have hc : Tendsto (fun α => κ α / ζ) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right _ (-1) tendsto_id)
    filter_upwards [h] with α ⟨h1, hc, hF⟩
    have h2 := (one_sub_integral_mem_Icc hp0.le hc.le).2
    rw [hF] at h2
    have h3 : 1 - α⁻¹ ≤ κ α / ζ / 1 :=
      h2.trans (div_le_div_of_nonneg_left hc.le one_pos (by linarith))
    have hFge : (1 + κ α / ζ)⁻¹ ≤ F[p, κ α / ζ] := by
      have h4 := setIntegral_mono_on (integrableOn_const (C := (1 + κ α / ζ)⁻¹)
        (s := Ioc (0 : ℝ) 1) (μ := volume) (by simp))
        (integrableOn_inv_one_add_mul_rpow hp0.le hc.le) measurableSet_Ioc fun u hu => by
          have := mul_nonneg hc.le (rpow_nonneg hu.1.le p)
          exact inv_anti₀ (by positivity)
            (by linarith [mul_le_of_le_one_right hc.le (rpow_le_one hu.1.le hu.2 hp0.le)])
      simpa using h4
    rw [hF] at hFge
    have := (inv_le_inv₀ (by positivity) (one_pos.trans h1)).1 hFge
    simpa only [id, ← sub_eq_add_neg] using sub_le_iff_le_add'.2 this
  have hlim := (((tendsto_rpow_mul_integral hp).comp hc).rpow_const (p := p)
    (.inr hp0.le)).const_mul ζ
  refine hlim.congr' ?_
  filter_upwards [h] with α ⟨h1, hc, hF⟩
  have hα : 0 < α := one_pos.trans h1
  rw [Function.comp_apply, hF, mul_rpow (rpow_nonneg hc.le _) (inv_nonneg.2 hα.le),
    rpow_inv_rpow hc.le hp0.ne', inv_rpow hα.le]
  field_simp

/-- **`α` near `1`.** The ridge parameter of the power law spectrum `ζ u ^ (-p)` vanishes like
`ζ (p + 1) (1 - 1 / α)`. -/
theorem tendsto_powerLaw_ridgeParameter_div_one_sub_inv {p ζ : ℝ} (hp : 0 ≤ p) (hζ : 0 < ζ)
    {κ : ℝ → ℝ} (hκ : ∀ᶠ α in 𝓝[>] 1, 0 < κ α ∧
      ∫ u in Ioc (0 : ℝ) 1, ζ * u ^ (-p) / (ζ * u ^ (-p) + κ α) = α⁻¹) :
    Tendsto (fun α => κ α / (1 - α⁻¹)) (𝓝[>] 1) (𝓝 (ζ * (p + 1))) := by
  have hp1 : 0 < p + 1 := by linarith
  have h : ∀ᶠ α in 𝓝[>] (1 : ℝ), 0 < 1 - α⁻¹ ∧ 0 < κ α / ζ ∧
      1 - α⁻¹ ∈ Icc (κ α / ζ / (1 + κ α / ζ) / (p + 1)) (κ α / ζ / (p + 1)) := by
    filter_upwards [hκ, self_mem_nhdsWithin] with α hα (h1 : 1 < α)
    have hc : 0 < κ α / ζ := div_pos hα.1 hζ
    refine ⟨sub_pos.2 (inv_lt_one_of_one_lt₀ h1), hc, ?_⟩
    have := one_sub_integral_mem_Icc hp hc.le
    have hF : F[p, κ α / ζ] = α⁻¹ := integral_powerLaw_div (p := p) hζ ▸ hα.2
    rwa [hF] at this
  have hy : Tendsto (fun α : ℝ => (p + 1) * (1 - α⁻¹)) (𝓝[>] 1) (𝓝 0) := by
    have h0 : ContinuousAt (fun α : ℝ => (p + 1) * (1 - α⁻¹)) 1 :=
      continuousAt_const.mul (continuousAt_const.sub (continuousAt_inv₀ one_ne_zero))
    simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
  -- `c / (1 + c) ≤ y` gives `c ≤ y / (1 - y)`
  have hc0 : Tendsto (fun α => κ α / ζ) (𝓝[>] 1) (𝓝 0) := by
    have hu : Tendsto (fun α : ℝ => (p + 1) * (1 - α⁻¹) / (1 - (p + 1) * (1 - α⁻¹))) (𝓝[>] 1)
        (𝓝 (0 / (1 - 0))) := hy.div (tendsto_const_nhds.sub hy) (by norm_num)
    rw [zero_div] at hu
    refine squeeze_zero' (h.mono fun α hα => hα.2.1.le) ?_ hu
    filter_upwards [h, hy.eventually_lt_const one_pos] with α ⟨_, hc, h2⟩ h3
    have h4 := (div_le_iff₀ hp1).1 h2.1
    rw [div_le_iff₀ (by positivity)] at h4
    rw [le_div_iff₀ (sub_pos.2 h3)]
    nlinarith
  have hup : Tendsto (fun α => ζ * ((p + 1) * (1 + κ α / ζ))) (𝓝[>] 1) (𝓝 (ζ * (p + 1))) := by
    have h1 : Tendsto (fun α => 1 + κ α / ζ) (𝓝[>] 1) (𝓝 1) := by
      simpa using tendsto_const_nhds.add hc0
    simpa using (h1.const_mul (p + 1)).const_mul ζ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  all_goals
    filter_upwards [h] with α ⟨hy0, hc, h2⟩
    have e : κ α / (1 - α⁻¹) = ζ * (κ α / ζ / (1 - α⁻¹)) := by field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hζ.le
  · rw [le_div_iff₀ hy0, mul_comm]
    exact (le_div_iff₀ hp1).1 h2.2
  · rw [div_le_iff₀ hy0]
    have h4 := (div_le_iff₀ hp1).1 h2.1
    rw [div_le_iff₀ (by positivity)] at h4
    linarith

end MeasureTheory
