/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.InverseLogConcavity
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Interpolation of `Lᵖ` norms between `L¹` and `L²`

Tau Ceti's `MeasureTheory.eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow` interpolates `Lᵖ` seminorms.
This file records the case `p ∈ [1, 2]`, and integrates the bound along the exponents
`1 + exp (-2 α t)` that hypercontractivity produces; this is the analytic step in the proof of
Talagrand's `L¹`–`L²` inequality.

## Main results

* `MeasureTheory.lpNorm_le_lpNorm_one_rpow_mul_lpNorm_two_rpow`: interpolation between `L¹` and
  `L²`.
* `MeasureTheory.lpNorm_le_mul_exp_mul_of_lpNorm_le`: interpolation between `L²` and a large
  exponent.
* `MeasureTheory.sq_lpNorm_two_eq_integral_norm_sq`: the square of the `L²` norm.
* `MeasureTheory.sum_sq_lpNorm_two_div_log_le`: Jensen's inequality for the sums in Talagrand's
  `L¹`–`L²` inequality.
* `MeasureTheory.sq_lpNorm_le_sq_lpNorm_two_mul_exp`: on a probability space,
  `‖f‖_p² ≤ ‖f‖₂² exp (-(2 - p) log (‖f‖₂ / ‖f‖₁))` for `p ∈ [1, 2]`.
* `MeasureTheory.integral_Ioi_le_lpNorm_two_sq_div_log`: if
  `F t ≤ exp (-t) ‖g‖²_{1 + exp (-2 α t)}` with `α ∈ (0, 1/2]`, then
  `∫ F ≤ ‖g‖₂² / (α (1 + log (‖g‖₂ / ‖g‖₁)))`.
* `MeasureTheory.integral_Ioc_le_lpNorm_two_sq_div_log`: the same over a bounded interval, without
  the factor `exp (-t)`.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, proof of
  Theorem 8.17, where the constant is `e²`, and Problem 8.11.
-/

public section

open Filter Real Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {Ω F : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup F]

/-- **Logarithmic convexity of the `Lᵖ` norms** in `1 / p`, for real-valued norms. -/
theorem lpNorm_le_lpNorm_rpow_mul_lpNorm_rpow {f : Ω → F} {p₀ p₁ p : ℝ≥0∞}
    (h₀ : MemLp f p₀ μ)
    (h₁ : MemLp f p₁ μ) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) :
    lpNorm f p μ ≤ lpNorm f p₀ μ ^ (1 - θ) * lpNorm f p₁ μ ^ θ := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hθ.2) h₀.eLpNorm_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg hθ.1 h₁.eLpNorm_ne_top))
    (eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow hθ hp)
  rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at h

/-- **Interpolation between `L²` and a large exponent**: if `‖f‖_L ≤ A e^{L/2} ‖f‖₂`, then
`‖f‖_r ≤ A e · e^{L (1/2 - 1/r)} ‖f‖₂` for all `r ∈ [2, L]`. The factor `e` does not depend on `L`.
-/
theorem lpNorm_le_mul_exp_mul_of_lpNorm_le {f : Ω → F} {A L r : ℝ} (h2 : MemLp f 2 μ)
    (hL : MemLp f (ENNReal.ofReal L) μ) (hr : 2 ≤ r) (hrL : r ≤ L) (hA : 1 ≤ A * exp 1)
    (h : lpNorm f (ENNReal.ofReal L) μ ≤ A * exp (L / 2) * lpNorm f 2 μ) :
    lpNorm f (ENNReal.ofReal r) μ ≤
      A * exp 1 * exp (L * (1 / 2 - 1 / r)) * lpNorm f 2 μ := by
  have hr0 : 0 < r := by linarith
  have hL0 : 0 < L := by linarith
  have hN : 0 ≤ lpNorm f 2 μ := lpNorm_nonneg
  rcases (hr.trans hrL).eq_or_lt with rfl | hL2
  · obtain rfl : r = 2 := le_antisymm hrL hr
    simpa using le_mul_of_one_le_left hN hA
  have hA0 : 0 < A := (pos_iff_pos_of_mul_pos (one_pos.trans_le hA)).2 (exp_pos 1)
  set θ : ℝ := (1 / 2 - 1 / r) / (1 / 2 - 1 / L) with hθ
  have hd : 0 < 1 / 2 - 1 / L := sub_pos.2 (one_div_lt_one_div_of_lt two_pos hL2)
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.2 (one_div_le_one_div_of_le two_pos hr)) hd.le
  have hθ1 : θ ≤ 1 := (div_le_one hd).2 (sub_le_sub_left (one_div_le_one_div_of_le hr0 hrL) _)
  have hθe : θ * (1 / 2 - 1 / L) = 1 / 2 - 1 / r := div_mul_cancel₀ _ hd.ne'
  clear_value θ
  have hexp : (ENNReal.ofReal r)⁻¹ =
      ENNReal.ofReal (1 - θ) * 2⁻¹ + ENNReal.ofReal θ * (ENNReal.ofReal L)⁻¹ := by
    have e2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    rw [e2, ← ENNReal.ofReal_inv_of_pos hr0, ← ENNReal.ofReal_inv_of_pos hL0,
      ← ENNReal.ofReal_mul (sub_nonneg.2 hθ1)]
    rw [← ENNReal.ofReal_mul hθ0, ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.2 hθ1)
      (by positivity)) (by positivity)]
    congr 1
    simp only [one_div] at hθe
    linear_combination hθe
  refine (lpNorm_le_lpNorm_rpow_mul_lpNorm_rpow h2 hL ⟨hθ0, hθ1⟩ hexp).trans ?_
  have h1 := rpow_le_rpow lpNorm_nonneg h hθ0
  rw [mul_rpow (by positivity) hN] at h1
  refine (mul_le_mul_of_nonneg_left h1 (rpow_nonneg hN _)).trans ?_
  have e : lpNorm f 2 μ ^ (1 - θ) * lpNorm f 2 μ ^ θ = lpNorm f 2 μ := by
    rw [← rpow_add_of_nonneg hN (sub_nonneg.2 hθ1) hθ0, sub_add_cancel, rpow_one]
  have e3 : (A * exp (L / 2)) ^ θ =
      (A * exp 1) ^ θ * exp (L * (1 / 2 - 1 / r)) := by
    rw [mul_rpow hA0.le (exp_nonneg _), mul_rpow hA0.le (exp_nonneg _),
      ← exp_mul]
    rw [← exp_mul, mul_assoc, ← exp_add]
    congr 2
    rw [← hθe]
    field_simp
    ring
  rw [e3, mul_left_comm, e]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (exp_nonneg _)) hN
  exact (rpow_le_rpow_of_exponent_le hA hθ1).trans_eq (rpow_one _)

/-- **Interpolation between `L¹` and `L²`** on a finite measure space: for `p ∈ [1, 2]`,
`‖f‖_p ≤ ‖f‖₁^{2/p - 1} ‖f‖₂^{2 - 2/p}`. -/
theorem lpNorm_le_lpNorm_one_rpow_mul_lpNorm_two_rpow [IsFiniteMeasure μ] {f : Ω → F}
    (hf : MemLp f 2 μ) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    lpNorm f (ENNReal.ofReal p) μ ≤
      lpNorm f 1 μ ^ (2 / p - 1) * lpNorm f 2 μ ^ (2 - 2 / p) := by
  have hp : 0 < p := by linarith
  have hθ0 : 0 ≤ 2 / p - 1 := by rw [sub_nonneg, le_div_iff₀ hp]; linarith
  have hθ : 0 ≤ 2 - 2 / p := by rw [sub_nonneg, div_le_iff₀ hp]; linarith
  have hexp : (ENNReal.ofReal p)⁻¹ =
      ENNReal.ofReal (1 - (2 - 2 / p)) * 1⁻¹ + ENNReal.ofReal (2 - 2 / p) * 2⁻¹ := by
    have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    rw [inv_one, mul_one, h2]
    rw [← ENNReal.ofReal_mul hθ, ← ENNReal.ofReal_add (by linarith) (mul_nonneg hθ (by norm_num)),
      ← ENNReal.ofReal_inv_of_pos hp]
    congr 1
    field_simp
    ring
  have h := lpNorm_le_lpNorm_rpow_mul_lpNorm_rpow (hf.mono_exponent one_le_two) hf
    ⟨hθ, by linarith⟩ hexp
  rwa [show 1 - (2 - 2 / p) = 2 / p - 1 by ring] at h

/-- The square of the `L²` norm is the integral of the square of the norm. -/
theorem sq_lpNorm_two_eq_integral_norm_sq {f : Ω → F} (hf : AEStronglyMeasurable f μ) :
    lpNorm f 2 μ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ :=
  lpNorm_natCast_pow_eq_integral_norm_pow hf two_ne_zero

/-- On a probability space, `log (‖f‖₂ / ‖f‖₁)` is nonnegative, also when `f = 0`. -/
theorem log_lpNorm_two_div_lpNorm_one_nonneg [IsProbabilityMeasure μ] {f : Ω → F}
    (hf : MemLp f 2 μ) : 0 ≤ log (lpNorm f 2 μ / lpNorm f 1 μ) := by
  have hle := lpNorm_le_lpNorm_of_exponent_le one_le_two hf
  rcases (lpNorm_nonneg (f := f) (p := 1) (μ := μ)).eq_or_lt with h | h
  · rw [← h, div_zero, log_zero]
  · exact log_nonneg ((one_le_div h).2 hle)

/-- **Jensen's inequality for the bound in the `L¹`–`L²` inequality** (van Handel,
Problem 8.11(b)): on a probability space, `∑ ‖gᵢ‖₂² / (1 + log (‖gᵢ‖₂ / ‖gᵢ‖₁))` is at most
`B / (1 + log (B / A) / 2)`, where `A = ∑ ‖gᵢ‖₁²` and `B = ∑ ‖gᵢ‖₂²`. -/
theorem sum_sq_lpNorm_two_div_log_le [IsProbabilityMeasure μ] {ι : Type*} (s : Finset ι)
    {g : ι → Ω → F} (hg : ∀ i ∈ s, MemLp (g i) 2 μ) :
    ∑ i ∈ s, lpNorm (g i) 2 μ ^ 2 / (1 + log (lpNorm (g i) 2 μ / lpNorm (g i) 1 μ)) ≤
      (∑ i ∈ s, lpNorm (g i) 2 μ ^ 2) /
        (1 + log ((∑ i ∈ s, lpNorm (g i) 2 μ ^ 2) / ∑ i ∈ s, lpNorm (g i) 1 μ ^ 2) / 2) := by
  refine sum_sq_div_one_add_log_le s (fun i _ => lpNorm_nonneg)
    (fun i hi => lpNorm_le_lpNorm_of_exponent_le one_le_two (hg i hi)) fun i hi h => ?_
  rw [lpNorm_eq_zero (hg i hi) two_ne_zero]
  exact (lpNorm_eq_zero ((hg i hi).mono_exponent one_le_two) one_ne_zero).1 h

/-- **The gain of an `Lᵖ` norm over the `L²` norm** on a probability space: for `p ∈ [1, 2]`,
`‖f‖_p² ≤ ‖f‖₂² exp (-(2 - p) log (‖f‖₂ / ‖f‖₁))`. -/
theorem sq_lpNorm_le_sq_lpNorm_two_mul_exp [IsProbabilityMeasure μ] {f : Ω → F}
    (hf : MemLp f 2 μ) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    lpNorm f (ENNReal.ofReal p) μ ^ 2 ≤
      lpNorm f 2 μ ^ 2 * exp (-((2 - p) * log (lpNorm f 2 μ / lpNorm f 1 μ))) := by
  have hL := log_lpNorm_two_div_lpNorm_one_nonneg hf
  have h := lpNorm_le_lpNorm_one_rpow_mul_lpNorm_two_rpow hf hp1 hp2
  set A := lpNorm f 1 μ with hA
  set B := lpNorm f 2 μ with hB
  rcases (lpNorm_nonneg : 0 ≤ lpNorm f 1 μ).eq_or_lt with h0 | hApos
  · have hae : f =ᵐ[μ] 0 :=
      (lpNorm_eq_zero (hf.mono_exponent one_le_two) one_ne_zero).1 h0.symm
    rw [← toReal_eLpNorm, eLpNorm_congr_ae hae, eLpNorm_zero]
    rw [ENNReal.toReal_zero, zero_pow two_ne_zero]
    positivity
  rw [← hA] at hApos
  have hBpos : 0 < B := hApos.trans_le (lpNorm_le_lpNorm_of_exponent_le one_le_two hf)
  set L := log (B / A) with hLdef
  have hAeq : A = B * exp (-L) := by
    rw [exp_neg, hLdef, exp_log (div_pos hBpos hApos)]
    field_simp
  have hbound : A ^ (2 / p - 1) * B ^ (2 - 2 / p) = B * exp (-(L * (2 / p - 1))) := by
    rw [hAeq, mul_rpow hBpos.le (exp_pos _).le, ← exp_mul, mul_right_comm]
    rw [← rpow_add hBpos, show 2 / p - 1 + (2 - 2 / p) = 1 by ring, rpow_one, neg_mul]
  have hθ : 2 - p ≤ 2 * (2 / p - 1) := by
    have hp : 0 < p := by linarith
    rw [show 2 * (2 / p - 1) = (2 - p) * (2 / p) by field_simp]
    exact le_mul_of_one_le_right (by linarith) ((one_le_div hp).2 hp2)
  refine (pow_le_pow_left₀ lpNorm_nonneg (h.trans_eq hbound) 2).trans ?_
  rw [mul_pow, ← exp_natCast_mul]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (sq_nonneg B)
  have := mul_le_mul_of_nonneg_left hθ hL
  push_cast
  linarith

/-- `∫₀^∞ exp (-b t) exp (-L (1 - exp (-b t))) dt = (1 - exp (-L)) / (b L)`, with its
integrability. -/
private theorem integral_exp_mul_exp_one_sub_exp {b L : ℝ} (hb : 0 < b) (hL : 0 < L) :
    IntegrableOn (fun t => exp (-(b * t)) * exp (-(L * (1 - exp (-(b * t)))))) (Ioi 0) ∧
      ∫ t in Ioi 0, exp (-(b * t)) * exp (-(L * (1 - exp (-(b * t))))) =
        (1 - exp (-L)) / (b * L) := by
  set G : ℝ → ℝ := fun t => -exp (-(L * (1 - exp (-(b * t))))) / (b * L) with hG
  have hderiv (t : ℝ) :
      HasDerivAt G (exp (-(b * t)) * exp (-(L * (1 - exp (-(b * t)))))) t := by
    have h1 : HasDerivAt (fun s => exp (-(b * s))) (exp (-(b * t)) * -b) t := by
      simpa using ((hasDerivAt_id t).const_mul b).fun_neg.exp
    have h2 := (((h1.const_sub 1).const_mul L).fun_neg.exp).fun_neg.div_const (b * L)
    refine h2.congr_deriv ?_
    field_simp
  have hlim : Tendsto G atTop (𝓝 (-exp (-L) / (b * L))) := by
    have h0 : Tendsto (fun t => exp (-(b * t))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hb)
    have h1 : Tendsto (fun t => -(L * (1 - exp (-(b * t))))) atTop (𝓝 (-L)) := by
      simpa using ((h0.const_sub 1).const_mul L).neg
    exact (h1.rexp.neg).div_const _
  have hpos (t : ℝ) : 0 ≤ exp (-(b * t)) * exp (-(L * (1 - exp (-(b * t))))) := by positivity
  have hint := integrableOn_Ioi_deriv_of_nonneg' (a := (0 : ℝ))
    (fun t _ => hderiv t) (fun t _ => hpos t) hlim
  refine ⟨hint, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ => hderiv t) (fun t _ => hpos t) hlim, hG]
  simp only [mul_zero, neg_zero, exp_zero, sub_self]
  ring

/-- The elementary bound `(1 - exp (-L)) (1 + L) ≤ 2 L` for `L ≥ 0`. -/
private theorem one_sub_exp_neg_mul_one_add_le {L : ℝ} (hL : 0 ≤ L) :
    (1 - exp (-L)) * (1 + L) ≤ 2 * L := by
  have h1 : 1 - exp (-L) ≤ L := by linarith [add_one_le_exp (-L)]
  have h2 : 1 - exp (-L) ≤ 1 := by linarith [exp_pos (-L)]
  have h3 : 0 ≤ 1 - exp (-L) := by
    linarith [exp_le_one_iff.2 (neg_nonpos.2 hL)]
  rcases le_total L 1 with h | h
  · exact (mul_le_mul h1 (by linarith : 1 + L ≤ 2) (by linarith) hL).trans_eq (by ring)
  · exact (mul_le_mul h2 le_rfl (by linarith) zero_le_one).trans (by linarith)

/-- The integral of `c exp (-b t) exp (-L (1 - exp (-b t)))` is at most `2 c / (b (1 + L))`. -/
private theorem integral_Ioi_le_of_le_exp_one_sub_exp {b L c : ℝ} (hb : 0 < b) (hL : 0 ≤ L)
    (hc : 0 ≤ c) {F : ℝ → ℝ} (hF0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ F t)
    (hF : ∀ t ∈ Ioi (0 : ℝ),
      F t ≤ c * (exp (-(b * t)) * exp (-(L * (1 - exp (-(b * t))))))) :
    ∫ t in Ioi 0, F t ≤ 2 * c / (b * (1 + L)) := by
  have hint : IntegrableOn (fun t => exp (-(b * t)) * exp (-(L * (1 - exp (-(b * t))))))
        (Ioi 0) ∧
      ∫ t in Ioi 0, exp (-(b * t)) * exp (-(L * (1 - exp (-(b * t))))) ≤ 2 / (b * (1 + L)) := by
    rcases hL.eq_or_lt with rfl | hL'
    · simp only [zero_mul, neg_zero, exp_zero, mul_one, add_zero, ← neg_mul]
      refine ⟨integrableOn_exp_mul_Ioi (neg_neg_of_pos hb) 0, ?_⟩
      rw [integral_exp_mul_Ioi (neg_neg_of_pos hb), mul_zero, exp_zero, neg_div_neg_eq]
      exact div_le_div_of_nonneg_right one_le_two hb.le
    · obtain ⟨h1, h2⟩ := integral_exp_mul_exp_one_sub_exp hb hL'
      refine ⟨h1, h2.le.trans ?_⟩
      rw [div_le_div_iff₀ (mul_pos hb hL') (mul_pos hb (by linarith))]
      have := mul_le_mul_of_nonneg_left (one_sub_exp_neg_mul_one_add_le hL) hb.le
      linear_combination this
  refine (integral_mono_of_nonneg ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall hF0))
    (hint.1.const_mul c) ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall hF))).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hint.2 hc).trans_eq (by ring)

/-- **The time integral of hypercontractive bounds**: if `α ∈ (0, 1/2]` and
`0 ≤ F t ≤ exp (-t) ‖g‖²_{1 + exp (-2 α t)}` for `t > 0`, then
`∫₀^∞ F ≤ ‖g‖₂² / (α (1 + log (‖g‖₂ / ‖g‖₁)))`. -/
theorem integral_Ioi_le_lpNorm_two_sq_div_log [IsProbabilityMeasure μ] {g : Ω → F}
    (hg : MemLp g 2 μ) {α : ℝ} (hα : 0 < α) (hα2 : α ≤ 1 / 2) {G : ℝ → ℝ}
    (hG0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ G t)
    (hG : ∀ t ∈ Ioi (0 : ℝ),
      G t ≤ exp (-t) * lpNorm g (ENNReal.ofReal (1 + exp (-(2 * α * t)))) μ ^ 2) :
    ∫ t in Ioi 0, G t ≤ lpNorm g 2 μ ^ 2 / (α * (1 + log (lpNorm g 2 μ / lpNorm g 1 μ))) := by
  refine (integral_Ioi_le_of_le_exp_one_sub_exp (b := 2 * α) (c := lpNorm g 2 μ ^ 2)
    (L := log (lpNorm g 2 μ / lpNorm g 1 μ)) (by positivity)
    (log_lpNorm_two_div_lpNorm_one_nonneg hg) (sq_nonneg _) hG0
    fun t ht => (hG t ht).trans ?_).trans_eq
      (by rw [mul_assoc 2 α, mul_div_mul_left _ _ two_ne_zero])
  have he1 : exp (-(2 * α * t)) ≤ 1 :=
    exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by positivity) (le_of_lt ht)))
  have h := sq_lpNorm_le_sq_lpNorm_two_mul_exp hg
    (le_add_of_nonneg_right (exp_pos (-(2 * α * t))).le) (by linarith)
  have hexp : exp (-t) ≤ exp (-(2 * α * t)) := by
    refine exp_le_exp.2 (neg_le_neg ?_)
    exact (mul_le_mul_of_nonneg_right (by linarith : 2 * α ≤ 1) (le_of_lt ht)).trans_eq
      (one_mul t)
  refine (mul_le_mul hexp h (sq_nonneg _) (exp_pos _).le).trans_eq ?_
  rw [show 2 - (1 + exp (-(2 * α * t))) = 1 - exp (-(2 * α * t)) by ring,
    mul_comm (1 - exp (-(2 * α * t)))]
  ring

/-- **The time integral of hypercontractive bounds over a bounded interval**: if `b > 0` and
`0 ≤ G t ≤ ‖g‖²_{1 + exp (-b t)}` for `t ∈ (0, T]`, then
`∫₀ᵀ G ≤ (2 exp (b T) / b) ‖g‖₂² / (1 + log (‖g‖₂ / ‖g‖₁))`. -/
theorem integral_Ioc_le_lpNorm_two_sq_div_log [IsProbabilityMeasure μ] {g : Ω → F}
    (hg : MemLp g 2 μ) {b T : ℝ} (hb : 0 < b) {G : ℝ → ℝ} (hGi : IntegrableOn G (Ioc 0 T))
    (hG0 : ∀ t ∈ Ioc 0 T, 0 ≤ G t)
    (hG : ∀ t ∈ Ioc 0 T, G t ≤ lpNorm g (ENNReal.ofReal (1 + exp (-(b * t)))) μ ^ 2) :
    ∫ t in Ioc 0 T, G t ≤
      2 * exp (b * T) / b * (lpNorm g 2 μ ^ 2 / (1 + log (lpNorm g 2 μ / lpNorm g 1 μ))) := by
  -- the function `exp (-b t) G t` on `(0, T]`, in the time `s = b t`
  set H : ℝ → ℝ := fun s ↦ (Ioc 0 T).indicator (fun t ↦ exp (-(b * t)) * G t) (s / b) with hH
  have h := integral_Ioi_le_lpNorm_two_sq_div_log (G := H) hg one_half_pos le_rfl
    (fun s _ ↦ indicator_nonneg (fun t ht ↦ mul_nonneg (exp_pos _).le (hG0 t ht)) _)
    fun s _ ↦ indicator_apply_le' (fun hs ↦ ?_) fun _ ↦ by positivity
  · have hcv := integral_comp_mul_left_Ioi' H 0 hb
    simp only [hH, mul_zero, mul_div_cancel_left₀ _ hb.ne', smul_eq_mul] at hcv
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self] at hcv
    have hle : exp (-(b * T)) * ∫ t in Ioc 0 T, G t ≤ ∫ t in Ioc 0 T, exp (-(b * t)) * G t := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hGi.const_mul _) ?_ measurableSet_Ioc fun t ht ↦ ?_
      · exact hGi.bdd_mul (c := 1) (by fun_prop) <| (ae_restrict_mem measurableSet_Ioc).mono
          fun t ht ↦ by simpa using mul_nonneg hb.le ht.1.le
      · have := hG0 t ht
        gcongr
        exact ht.2
    rw [exp_neg] at hle
    have := (inv_mul_le_iff₀ (exp_pos _)).1 (hle.trans ((le_div_iff₀' hb).2 (hcv.trans_le h)))
    refine this.trans_eq ?_
    rw [← div_div]
    ring
  · rw [show 2 * (1 / 2) * s = b * (s / b) by field_simp]
    refine mul_le_mul (exp_le_exp.2 ?_) (hG _ hs) (hG0 _ hs) (exp_pos _).le
    rw [mul_div_cancel₀ _ hb.ne']

end MeasureTheory
