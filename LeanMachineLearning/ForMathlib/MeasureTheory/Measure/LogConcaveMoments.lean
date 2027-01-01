/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Borell
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.GammaUpperBounds
import LeanMachineLearning.ForMathlib.Probability.Moments.TailMoment

/-!
# Moments of seminorms under a log-concave measure

Under a log-concave probability measure the moments of a seminorm are comparable, with constants
that do not depend on the dimension. This follows from Borell's lemma, which gives exponential
tails.

## Main results

* `Seminorm.eLpNorm_le_mul_eLpNorm`: the `L^r` norm of a seminorm is at most `e 9^(1/q) r` times the
  `L^q` norm.
* `LinearMap.eLpNorm_le_mul_eLpNorm`: the same for linear functionals.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 4.18.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set

open scoped ENNReal Topology

namespace Seminorm

variable {E : Type*} [MeasurableSpace E] [AddCommGroup E] [Module ℝ E] {μ : Measure E}

/-- **Exponential tails of seminorms**, with the event `u ≤ p`. -/
private theorem measureReal_le_le_exp [IsProbabilityMeasure μ] (p : Seminorm ℝ E)
    (hμ : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → μ.HasPrekopaLeindler θ) {q : ℝ≥0∞} (hq : q ≠ 0)
    (h0 : eLpNorm p q μ ≠ 0) (htop : eLpNorm p q μ ≠ ∞) {u : ℝ} (hu : 0 < u) :
    μ.real {x | u ≤ p x} ≤
      Real.exp (1 - u / (9 ^ (1 / q.toReal) * (eLpNorm p q μ).toReal)) := by
  set σ := (eLpNorm p q μ).toReal
  have hσ : 0 < σ := ENNReal.toReal_pos h0 htop
  have hc : ContinuousAt (fun v : ℝ ↦ Real.exp (1 - v / (9 ^ (1 / q.toReal) * σ))) u := by
    fun_prop
  refine ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio u)))
    (eventually_nhdsWithin_of_forall fun v hv ↦ ?_)
  have h := p.measure_setOf_mul_eLpNorm_lt_le hμ hq (v / σ)
  rw [div_div, mul_comm σ] at h
  refine ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le
    (le_trans (measure_mono fun x hx ↦ ?_) h)
  have h1 : ENNReal.ofReal (v / σ) * eLpNorm p q μ = ENNReal.ofReal v := by
    rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul' hσ.le, div_mul_cancel₀ _ hσ.ne']
  change ENNReal.ofReal (v / σ) * eLpNorm p q μ < ENNReal.ofReal (p x)
  rw [h1]
  exact (ENNReal.ofReal_lt_ofReal_iff (hu.trans_le hx)).2 (lt_of_lt_of_le hv hx)

/-- **Reverse Hölder inequality for seminorms.** Let `μ` be a probability measure with the
Prékopa–Leindler property, for instance a log-concave probability measure, and let `p` be a
seminorm. For `r ≥ 1` and any `q ∈ (0, ∞]`, the `L^r` norm of `p` is at most
`e * 9 ^ (1 / q) * r` times its `L^q` norm. -/
theorem eLpNorm_le_mul_eLpNorm [IsProbabilityMeasure μ] (p : Seminorm ℝ E)
    (hp : AEStronglyMeasurable p μ)
    (hμ : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → μ.HasPrekopaLeindler θ) {q : ℝ≥0∞} (hq : q ≠ 0) {r : ℝ}
    (hr : 1 ≤ r) :
    eLpNorm p (ENNReal.ofReal r) μ ≤
      ENNReal.ofReal (Real.exp 1 * 9 ^ (1 / q.toReal) * r) * eLpNorm p q μ := by
  have hr0 : 0 < r := one_pos.trans_le hr
  have hK : 0 < Real.exp 1 * (9 : ℝ) ^ (1 / q.toReal) * r := by positivity
  rcases eq_or_ne (eLpNorm p q μ) 0 with h0 | h0
  · rw [eLpNorm_congr_ae ((eLpNorm_eq_zero_iff hq).1 h0)]
    simp
  rcases eq_or_ne (eLpNorm p q μ) ∞ with htop | htop
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hK).ne']
    exact le_top
  set s := (9 : ℝ) ^ (1 / q.toReal) * (eLpNorm p q μ).toReal
  have hs : 0 < s := mul_pos (by positivity) (ENNReal.toReal_pos h0 htop)
  obtain ⟨hi, hle⟩ := integral_norm_rpow_le_of_measureReal_norm_ge_le hp hs hr0 one_pos
    (A := Real.exp 1) fun u hu ↦ by
      simpa only [Real.norm_of_nonneg (apply_nonneg p _), Real.rpow_one, ← Real.exp_add,
        ← sub_eq_add_neg] using p.measureReal_le_le_exp hμ hq h0 htop hu
  rw [div_one] at hle
  have hm : MemLp p (ENNReal.ofReal r) μ := by
    rw [← integrable_norm_rpow_iff hp (by simpa using hr0) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hr0.le]
    exact hi
  rw [hm.eLpNorm_eq_integral_rpow_norm (by simpa using hr0) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr0.le, ← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul hK.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ∫ x, ‖p x‖ ^ r ∂μ ≤ (Real.exp 1 * r * s) ^ r := by
    refine hle.trans ?_
    rw [Real.mul_rpow (by positivity) hs.le, Real.mul_rpow (Real.exp_pos 1).le hr0.le]
    gcongr
    · exact Real.self_le_rpow_of_one_le (Real.one_le_exp zero_le_one) hr
    · exact Real.Gamma_add_one_le_rpow_self hr
  refine (Real.rpow_le_rpow (by positivity) h1 (inv_pos.2 hr0).le).trans_eq ?_
  rw [Real.rpow_rpow_inv (by positivity) hr0.ne']
  ring

end Seminorm

namespace LinearMap

variable {E : Type*} [MeasurableSpace E] [AddCommGroup E] [Module ℝ E] {μ : Measure E}

/-- **Reverse Hölder inequality for linear functionals** under a probability measure with the
Prékopa–Leindler property. The measure need not be centered. -/
theorem eLpNorm_le_mul_eLpNorm [IsProbabilityMeasure μ] (ℓ : E →ₗ[ℝ] ℝ)
    (hℓ : AEStronglyMeasurable ℓ μ)
    (hμ : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → μ.HasPrekopaLeindler θ) {q : ℝ≥0∞} (hq : q ≠ 0) {r : ℝ}
    (hr : 1 ≤ r) :
    eLpNorm ℓ (ENNReal.ofReal r) μ ≤
      ENNReal.ofReal (Real.exp 1 * 9 ^ (1 / q.toReal) * r) * eLpNorm ℓ q μ := by
  have h := ((normSeminorm ℝ ℝ).comp ℓ).eLpNorm_le_mul_eLpNorm hℓ.norm hμ hq hr
  have hc : ⇑((normSeminorm ℝ ℝ).comp ℓ) = fun x ↦ ‖ℓ x‖ := rfl
  rwa [hc, eLpNorm_norm, eLpNorm_norm] at h

end LinearMap
