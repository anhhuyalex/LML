/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Tail bounds from domination of the stop-loss functions

If `𝔼 (X - s)₊ ≤ 𝔼 (Y - s)₊` for all `s ≥ 0` and `Y` has an exponential tail
`ℙ(Y > u) ≤ c₁ e^{-c₂ u}`, then `ℙ(X ≥ s) ≤ c₁ e^{1 - c₂ s}`: domination costs only a factor `e`.
Applied to `X₊^α` and `Y₊^α` this is Panchenko's lemma, used to pass tail bounds through
symmetrization.

## Main results

* `MeasureTheory.lintegral_ofReal_sub_le_of_exponential_tail`: the stop-loss of a variable with an
  exponential tail.
* `MeasureTheory.lintegral_ofReal_le_mul_one_add_log`: if `P (s < Y) ≤ K e ^ (-s / c)` for `s ≥ 0`,
  then `𝔼 Y₊ ≤ c (1 + log K)`.
* `MeasureTheory.measure_ge_le_of_lintegral_ofReal_sub_le`: the tail bound from stop-loss
  domination.
* `MeasureTheory.measure_ge_le_of_lintegral_ofReal_rpow_sub_le`: Panchenko's lemma.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Lemma 7.6.
* D. Panchenko, *Symmetrization approach to concentration inequalities for empirical processes*,
  Ann. Probab. 31 (2003), Lemma 1.
-/

public section

open Real Set
open scoped ENNReal

namespace MeasureTheory

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
  {X : Ω → ℝ} {Y : Ω' → ℝ} {c₁ c₂ s : ℝ}

/-- A variable whose tail above `s` is at most `c₁ e^{-c₂ u}` has `𝔼 (Y - s)₊ ≤ c₁ e^{-c₂ s} / c₂`.
-/
theorem lintegral_ofReal_sub_le_of_exponential_tail (hc₂ : 0 < c₂)
    (htail : ∀ u, 0 < u → ν {ω | s + u < Y ω} ≤ ENNReal.ofReal (c₁ * exp (-c₂ * (s + u)))) :
    ∫⁻ ω, ENNReal.ofReal (Y ω - s) ∂ν ≤ ENNReal.ofReal (c₁ * exp (-c₂ * s) / c₂) := by
  wlog hc₁ : 0 ≤ c₁ generalizing c₁
  · have h0 (x : ℝ) (hx : 0 ≤ x) : ENNReal.ofReal (c₁ * x) = ENNReal.ofReal (0 * x) := by
      rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc₁) hx),
        zero_mul, ENNReal.ofReal_zero]
    rw [mul_div_assoc, h0 _ (div_nonneg (exp_nonneg _) hc₂.le), ← mul_div_assoc]
    exact this (fun u hu => (htail u hu).trans_eq (h0 _ (exp_nonneg _))) le_rfl
  -- a measurable minorant with the same lower integral, so that `Y` need not be measurable
  obtain ⟨g, hg, hgY, hgint⟩ :=
    exists_measurable_le_lintegral_eq ν fun ω => ENNReal.ofReal (Y ω - s)
  have htop (ω : Ω') : g ω ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hgY ω)
  have hg' : ∫⁻ ω, g ω ∂ν = ∫⁻ ω, ENNReal.ofReal (g ω).toReal ∂ν :=
    lintegral_congr fun ω => (ENNReal.ofReal_toReal (htop ω)).symm
  rw [hgint, hg', lintegral_eq_lintegral_meas_lt ν (f := fun ω => (g ω).toReal)
    (ae_of_all _ fun ω => ENNReal.toReal_nonneg) hg.ennreal_toReal.aemeasurable]
  have hint : IntegrableOn (fun u => c₁ * exp (-c₂ * s) * exp (-c₂ * u)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hc₂) 0).const_mul _
  calc ∫⁻ u in Ioi 0, ν {ω | u < (g ω).toReal}
      ≤ ∫⁻ u in Ioi 0, ENNReal.ofReal (c₁ * exp (-c₂ * s) * exp (-c₂ * u)) := by
        refine setLIntegral_mono' measurableSet_Ioi fun u (hu : 0 < u) => ?_
        have h : {ω | u < (g ω).toReal} ⊆ {ω | s + u < Y ω} := fun ω (hω : u < (g ω).toReal) => by
          have h1 : (g ω).toReal ≤ max (Y ω - s) 0 := by
            rw [← ENNReal.toReal_ofReal']
            exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hgY ω)
          rcases lt_max_iff.1 (hω.trans_le h1) with h2 | h2
          · exact lt_sub_iff_add_lt'.1 h2
          · exact absurd h2 (not_lt_of_gt hu)
        rw [mul_assoc, ← Real.exp_add, ← mul_add]
        exact (measure_mono h).trans (htail u hu)
    _ = ENNReal.ofReal (c₁ * exp (-c₂ * s) / c₂) := by
        have hval : ∫ u in Ioi 0, c₁ * exp (-c₂ * s) * exp (-c₂ * u) =
            c₁ * exp (-c₂ * s) / c₂ := by
          rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.2 hc₂)]
          simp [div_eq_mul_inv]
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun u => mul_nonneg (mul_nonneg hc₁ (exp_nonneg _)) (exp_nonneg _)), hval]

/-- **The mean of a variable with an exponential tail.** If `P (s < Y) ≤ K e ^ (-s / c)` for all
`s ≥ 0`, with `K ≥ 1`, then `𝔼 Y₊ ≤ c (1 + log K)`. -/
theorem lintegral_ofReal_le_mul_one_add_log {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    (h : ∀ s, 0 ≤ s → P {ω | s < Y ω} ≤ ENNReal.ofReal (K * exp (-s / c))) :
    ∫⁻ ω, ENNReal.ofReal (Y ω) ∂P ≤ ENNReal.ofReal (c * (1 + log K)) := by
  have hlog : 0 ≤ c * log K := mul_nonneg hc.le (log_nonneg hK)
  have h1 := lintegral_ofReal_sub_le_of_exponential_tail (ν := P) (Y := Y) (c₁ := K) (c₂ := c⁻¹)
    (s := c * log K) (inv_pos.2 hc) fun u hu ↦
      (h _ (add_nonneg hlog hu.le)).trans_eq (by rw [neg_mul, inv_mul_eq_div, neg_div])
  have h2 : K * exp (-c⁻¹ * (c * log K)) / c⁻¹ = c := by
    rw [neg_mul, inv_mul_cancel_left₀ hc.ne', exp_neg, exp_log (zero_lt_one.trans_le hK),
      mul_inv_cancel₀ (zero_lt_one.trans_le hK).ne', one_div, inv_inv]
  calc ∫⁻ ω, ENNReal.ofReal (Y ω) ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (Y ω - c * log K) + ENNReal.ofReal (c * log K)) ∂P :=
        lintegral_mono fun ω ↦ (congrArg ENNReal.ofReal (sub_add_cancel _ _).symm).trans_le
          ENNReal.ofReal_add_le
    _ = (∫⁻ ω, ENNReal.ofReal (Y ω - c * log K) ∂P) + ENNReal.ofReal (c * log K) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal c + ENNReal.ofReal (c * log K) := by
        gcongr; exact h1.trans_eq (by rw [h2])
    _ = _ := by rw [← ENNReal.ofReal_add hc.le hlog, mul_add, mul_one]

/-- **A tail bound from stop-loss domination**: if `𝔼 (X - t)₊ ≤ 𝔼 (Y - t)₊` for all `t ≥ 0` and
`ℙ(Y > u) ≤ c₁ e^{-c₂ u}` with `c₁ ≥ 1`, then `ℙ(X ≥ s) ≤ c₁ e^{1 - c₂ s}`. -/
theorem measure_ge_le_of_lintegral_ofReal_sub_le [IsZeroOrProbabilityMeasure μ]
    (hX : AEMeasurable X μ) (hc₁ : 1 ≤ c₁) (hc₂ : 0 < c₂)
    (hdom : ∀ t, 0 ≤ t → ∫⁻ ω, ENNReal.ofReal (X ω - t) ∂μ ≤
      ∫⁻ ω, ENNReal.ofReal (Y ω - t) ∂ν)
    (htail : ∀ u, 0 < u → ν {ω | u < Y ω} ≤ ENNReal.ofReal (c₁ * exp (-c₂ * u))) :
    μ {ω | s ≤ X ω} ≤ ENNReal.ofReal (c₁ * exp (1 - c₂ * s)) := by
  rcases lt_or_ge s c₂⁻¹ with hs | hs
  · refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
    refine hc₁.trans (le_mul_of_one_le_right (zero_le_one.trans hc₁) (one_le_exp ?_))
    have h := mul_le_mul_of_nonneg_left hs.le hc₂.le
    rw [mul_inv_cancel₀ hc₂.ne'] at h
    exact sub_nonneg.2 h
  set t := s - c₂⁻¹ with ht
  have ht0 : 0 ≤ t := sub_nonneg.2 hs
  have ha : 0 < c₂⁻¹ := inv_pos.2 hc₂
  have hmarkov : ENNReal.ofReal c₂⁻¹ * μ {ω | s ≤ X ω} ≤ ∫⁻ ω, ENNReal.ofReal (X ω - t) ∂μ := by
    have h : {ω | s ≤ X ω} ⊆ {ω | ENNReal.ofReal c₂⁻¹ ≤ ENNReal.ofReal (X ω - t)} :=
      fun ω (hω : s ≤ X ω) => ENNReal.ofReal_le_ofReal (by rw [ht]; linarith only [hω])
    exact (mul_le_mul_right (measure_mono h) _).trans
      (mul_meas_ge_le_lintegral₀ (hX.sub_const t).ennreal_ofReal (ENNReal.ofReal c₂⁻¹))
  have h := hmarkov.trans ((hdom t ht0).trans
    (lintegral_ofReal_sub_le_of_exponential_tail hc₂
      fun u hu => htail _ (add_pos_of_nonneg_of_pos ht0 hu)))
  have heq : c₁ * exp (-c₂ * t) / c₂ = c₂⁻¹ * (c₁ * exp (1 - c₂ * s)) := by
    rw [ht, div_eq_inv_mul]
    congr 3
    rw [mul_sub, neg_mul, neg_mul, mul_inv_cancel₀ hc₂.ne']
    ring
  rw [heq, ENNReal.ofReal_mul ha.le] at h
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 ha).ne' ENNReal.ofReal_ne_top).1 h

/-- **Panchenko's lemma** ([van Handel], Lemma 7.6): if `𝔼 (X₊^α - t)₊ ≤ 𝔼 (Y₊^α - t)₊` for all
`t ≥ 0` and `ℙ(Y ≥ u) ≤ c₁ e^{-c₂ u^α}` with `c₁ ≥ 1`, then
`ℙ(X ≥ u) ≤ c₁ e^{1 - c₂ u^α}`. The assumption holds when `𝔼 Φ(X) ≤ 𝔼 Φ(Y)` for every
increasing convex `Φ` and `α ≥ 1`. -/
theorem measure_ge_le_of_lintegral_ofReal_rpow_sub_le [IsZeroOrProbabilityMeasure μ] {α u : ℝ}
    (hX : AEMeasurable X μ) (hα : 0 < α) (hc₁ : 1 ≤ c₁) (hc₂ : 0 < c₂)
    (hdom : ∀ t, 0 ≤ t → ∫⁻ ω, ENNReal.ofReal (max (X ω) 0 ^ α - t) ∂μ ≤
      ∫⁻ ω, ENNReal.ofReal (max (Y ω) 0 ^ α - t) ∂ν)
    (htail : ∀ v, 0 < v → ν {ω | v ≤ Y ω} ≤ ENNReal.ofReal (c₁ * exp (-c₂ * v ^ α)))
    (hu : 0 ≤ u) :
    μ {ω | u ≤ X ω} ≤ ENNReal.ofReal (c₁ * exp (1 - c₂ * u ^ α)) := by
  have hX' : AEMeasurable (fun ω => max (X ω) 0 ^ α) μ :=
    (hX.max aemeasurable_const).pow_const α
  refine le_trans (measure_mono fun ω (hω : u ≤ X ω) => ?_)
    (measure_ge_le_of_lintegral_ofReal_sub_le (s := u ^ α) hX' hc₁ hc₂ hdom
      fun v hv => ?_)
  · exact rpow_le_rpow hu (hω.trans (le_max_left _ _)) hα.le
  · have hv' : 0 < v ^ α⁻¹ := rpow_pos_of_pos hv _
    refine le_trans (measure_mono fun ω (hω : v < max (Y ω) 0 ^ α) => ?_)
      ((htail _ hv').trans_eq (by rw [rpow_inv_rpow hv.le hα.ne']))
    have h := rpow_lt_rpow hv.le hω (inv_pos.2 hα)
    rw [rpow_rpow_inv (le_max_right _ _) hα.ne'] at h
    exact ((lt_max_iff.1 h).resolve_right (not_lt_of_gt hv')).le

end MeasureTheory
