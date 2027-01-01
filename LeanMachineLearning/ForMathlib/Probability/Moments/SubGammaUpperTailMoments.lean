/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import TauCeti.Probability.Moments.SubGamma
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.GammaUpperBounds
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.QuantileTail
import Mathlib.Analysis.Complex.Exponential
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Moments of sub-gamma variables from the upper tail

Let `X` be sub-gamma with the variance factor `v` and the scale factor `c`, that is,
`log E exp (t X) ≤ v t² / (2 (1 - c t))` for `0 ≤ t < 1 / c`. Then
`P (X > √(2 v s) + c s) ≤ exp (-s)`, so the positive part of `X` is dominated by `√(2 v T) + c T`
for an exponential variable `T`. This gives the moments of the positive part, with the constant `1`.
The bound of the variance follows from an expansion at `t = 0` and Fatou's lemma.

## Main results

* `TauCeti.HasSubgammaMGF.eLpNorm_posPart_le`: `‖X⁺‖_q ≤ √(q v) + c q` for `q ≥ 2`.
* `TauCeti.HasSubgammaMGF.lintegral_sq_le`: `E X² ≤ v` for a centered variable.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 2.21.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ} {v c : ℝ≥0}

/-- The `L^q` norm of a multiple of a power of an exponential variable. -/
private theorem eLpNorm_rpow_expMeasure_le {a q r : ℝ} (ha : 0 ≤ a) (hq : 0 < q) (hr : 0 < r)
    (hrq : 1 ≤ r * q) :
    eLpNorm (fun t : ℝ ↦ a * t ^ r) (ENNReal.ofReal q) (expMeasure 1) ≤
      ENNReal.ofReal (a * (r * q) ^ r) := by
  have hpos : ∀ᵐ t ∂expMeasure 1, 0 < t := ae_pos_expMeasure 1
  have hcongr : (fun t : ℝ ↦ ‖a * t ^ r‖ ^ q) =ᵐ[expMeasure 1] fun t ↦ a ^ q * t ^ (r * q) :=
    hpos.mono fun t ht ↦ by
      simp only
      rw [norm_of_nonneg (by positivity), mul_rpow ha (by positivity), ← rpow_mul ht.le]
  have hrq0 : 0 < r * q := mul_pos hr hq
  have hi : Integrable (fun t : ℝ ↦ a ^ q * t ^ (r * q)) (expMeasure 1) :=
    ((integrable_rpow_expMeasure_iff one_pos _).2 (by linarith)).const_mul _
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ a * t ^ r) (expMeasure 1) := by fun_prop
  have hL : MemLp (fun t : ℝ ↦ a * t ^ r) (ENNReal.ofReal q) (expMeasure 1) := by
    rw [← integrable_norm_rpow_iff hm (by simpa using hq) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hq.le]
    exact hi.congr hcongr.symm
  have hm1 : ∫ t : ℝ, t ^ (r * q) ∂expMeasure 1 = Gamma (r * q + 1) := by
    rw [integral_rpow_expMeasure one_pos (by linarith), one_rpow, div_one, add_comm 1]
  rw [hL.eLpNorm_eq_integral_rpow_norm (by simpa using hq) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq.le, integral_congr_ae hcongr]
  rw [integral_const_mul, hm1]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_rpow (by positivity) (Gamma_pos_of_pos (by positivity)).le, ← rpow_mul ha,
    mul_inv_cancel₀ hq.ne', rpow_one]
  refine mul_le_mul_of_nonneg_left ?_ ha
  refine (rpow_le_rpow (Gamma_pos_of_pos (by positivity)).le (Gamma_add_one_le_rpow_self hrq)
    (inv_pos.2 hq).le).trans_eq ?_
  rw [← rpow_mul hrq0.le, mul_assoc, mul_inv_cancel₀ hq.ne', mul_one]

/-- The positive part of a sub-gamma variable is dominated by `√(2 v T) + c T` for an exponential
variable `T`, in the `L^q` norm. -/
private theorem HasSubgammaMGF.eLpNorm_posPart_le_expMeasure (h : HasSubgammaMGF X v c μ) {q : ℝ}
    (hq : 0 < q) :
    eLpNorm (fun ω ↦ max (X ω) 0) (ENNReal.ofReal q) μ ≤
      eLpNorm (fun t ↦ √(2 * v * t) + c * t) (ENNReal.ofReal q) (expMeasure 1) := by
  have := h.isFiniteMeasure
  have hqe : ENNReal.ofReal q ≠ 0 := by simpa using hq
  have hX : AEMeasurable X μ := h.aemeasurable
  set f : ℝ → ℝ := fun t ↦ √(2 * v * t) + c * t with hf
  have h1 := lintegral_le_mul_lintegral_mul_exp_neg (W := fun ω ↦ max (X ω) 0 ^ q)
    (h := fun t ↦ f t ^ q) (A := 1) ((hX.max aemeasurable_const).pow_const q) (by fun_prop)
    (fun s _ ↦ (measure_mono (subset_univ _)).trans h.measure_univ_le_one) fun t ht ↦ by
      have ht0 : 0 ≤ f t := add_nonneg (sqrt_nonneg _) (mul_nonneg c.coe_nonneg ht.le)
      rw [ENNReal.coe_one, one_mul, ← ofReal_measureReal]
      refine ENNReal.ofReal_le_ofReal ((measureReal_mono fun ω hω ↦ ?_).trans
        (h.measureReal_gt_sqrt_add_le t))
      exact (lt_max_iff.1 ((rpow_lt_rpow_iff ht0 (le_max_right _ _) hq).1 hω)).resolve_right
        ht0.not_gt
  have hfm : AEStronglyMeasurable f (expMeasure 1) :=
    (by fun_prop : Measurable f).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqe ENNReal.ofReal_ne_top
      (hX.max aemeasurable_const).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hqe ENNReal.ofReal_ne_top hfm,
    ENNReal.toReal_ofReal hq.le]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have he {x : ℝ} (hx : 0 ≤ x) : ‖x‖ₑ ^ q = ENNReal.ofReal (x ^ q) := by
    rw [eNorm_of_nonneg hx, ENNReal.ofReal_rpow_of_nonneg hx hq.le]
  simp only [he (le_max_right _ _)]
  refine h1.trans_eq ?_
  have hpdf : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
  rw [ENNReal.coe_one, one_mul, expMeasure_eq_withDensity_restrict_Ioi,
    lintegral_withDensity_eq_lintegral_mul₀ hpdf.aemeasurable (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 < t := ht
  simp only [Pi.mul_apply]
  rw [he (add_nonneg (sqrt_nonneg _) (mul_nonneg c.coe_nonneg ht0.le)),
    exponentialPDF_of_nonneg ht0.le, mul_comm]
  simp only [one_mul, hf]

/-- **Moments of the positive part of a sub-gamma variable**: `‖X⁺‖_q ≤ √(q v) + c q` for `q ≥ 2`.
Only the upper tail of `X` is used. -/
theorem HasSubgammaMGF.eLpNorm_posPart_le (h : HasSubgammaMGF X v c μ) {q : ℝ} (hq : 2 ≤ q) :
    eLpNorm (fun ω ↦ max (X ω) 0) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (√(q * v) + c * q) := by
  have hq0 : 0 < q := two_pos.trans_le hq
  have h3 : (fun t ↦ √(2 * v * t) + c * t) =ᵐ[expMeasure 1]
      (fun t ↦ √(2 * v) * t ^ (1 / 2 : ℝ)) + fun t : ℝ ↦ (c : ℝ) * t ^ (1 : ℝ) :=
    (ae_pos_expMeasure 1).mono fun t ht ↦ by
      simp only [Pi.add_apply, rpow_one, ← sqrt_eq_rpow, sqrt_mul (by positivity : 0 ≤ 2 * (v : ℝ))]
  refine (h.eLpNorm_posPart_le_expMeasure hq0).trans ?_
  rw [eLpNorm_congr_ae h3]
  refine (eLpNorm_add_le (ENNReal.one_le_ofReal.2 (one_le_two.trans hq))).trans ((add_le_add
    (eLpNorm_rpow_expMeasure_le (sqrt_nonneg _) hq0 one_half_pos (by linarith))
    (eLpNorm_rpow_expMeasure_le c.coe_nonneg hq0 one_pos (by linarith))).trans_eq ?_)
  rw [← ENNReal.ofReal_add (mul_nonneg (sqrt_nonneg _) (rpow_nonneg (by linarith) _))
    (mul_nonneg c.coe_nonneg (rpow_nonneg (by linarith) _)), one_mul, rpow_one]
  have h4 : 2 * (v : ℝ) * (1 / 2 * q) = q * v := by ring
  rw [← sqrt_eq_rpow, ← sqrt_mul (by positivity), h4]

/-- The second-order term of the exponential function at `0`. -/
private theorem tendsto_exp_sub_one_sub_mul {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0))
    (ht0 : ∀ n, 0 < t n) (x : ℝ) :
    Tendsto (fun n ↦ (exp (t n * x) - 1 - t n * x) * (2 / t n ^ 2)) atTop (𝓝 (x ^ 2)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using ht.mul_const (|x| ^ 3)))
  have h1 : ∀ᶠ n in atTop, |t n * x| < 1 := by
    have := (ht.mul_const x).abs
    rw [zero_mul, abs_zero] at this
    exact this.eventually_lt_const one_pos
  filter_upwards [h1] with n hn
  have h2 := Real.exp_bound hn.le (n := 3) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  have htn := (ht0 n).ne'
  have h3 : (exp (t n * x) - 1 - t n * x) * (2 / t n ^ 2) - x ^ 2 =
      (exp (t n * x) - (1 + t n * x + (t n * x) ^ 2 / 2)) * (2 / t n ^ 2) := by
    field_simp
    ring
  rw [h3, norm_mul, norm_eq_abs, norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_
  have h4 : t n ^ 3 * |x| ^ 3 * (2 / 9) * (2 / t n ^ 2) = t n * |x| ^ 3 * (4 / 9) := by
    field_simp
    norm_num
  rw [abs_of_pos (ht0 n), mul_pow, h4]
  exact mul_le_of_le_one_right (mul_nonneg (ht0 n).le (by positivity)) (by norm_num)

/-- The mean of the second-order term of `exp (t X)`, for a centered sub-gamma variable. -/
private theorem HasSubgammaMGF.lintegral_exp_sub_one_sub_le [IsProbabilityMeasure μ]
    (h : HasSubgammaMGF X v c μ) (hX : Integrable X μ) (h0 : ∫ ω, X ω ∂μ = 0) {t : ℝ} (ht : 0 < t)
    (hct : c * t < 1) :
    ∫⁻ ω, ENNReal.ofReal ((exp (t * X ω) - 1 - t * X ω) * (2 / t ^ 2)) ∂μ ≤
      ENNReal.ofReal (v / (1 - c * t) * exp (v * t ^ 2 / (2 * (1 - c * t)))) := by
  have hi := h.integrable_exp_mul ht.le hct
  have h2 := integral_sub (hi.sub (integrable_const 1)) (hX.const_mul t)
  simp only [Pi.sub_apply] at h2
  have h1 : ∫ ω, (exp (t * X ω) - 1 - t * X ω) * (2 / t ^ 2) ∂μ =
      (mgf X μ t - 1) * (2 / t ^ 2) := by
    rw [integral_mul_const, h2, integral_sub hi (integrable_const 1)]
    simp [mgf, integral_const_mul, h0]
  have h4 : Integrable (fun ω ↦ (exp (t * X ω) - 1 - t * X ω) * (2 / t ^ 2)) μ :=
    ((hi.sub (integrable_const 1)).sub (hX.const_mul _)).mul_const _
  rw [← ofReal_integral_eq_lintegral_ofReal h4 (ae_of_all _ fun ω ↦
      mul_nonneg (by linarith [add_one_le_exp (t * X ω)]) (by positivity)), h1]
  refine ENNReal.ofReal_le_ofReal ?_
  set u := (v : ℝ) * t ^ 2 / (2 * (1 - c * t)) with hu
  have h3 : exp u - 1 ≤ u * exp u := by
    have := mul_le_mul_of_nonneg_right (one_sub_le_exp_neg u) (exp_pos u).le
    rw [← exp_add, neg_add_cancel, exp_zero] at this
    linarith
  refine (mul_le_mul_of_nonneg_right ((sub_le_sub_right (h.mgf_le ht.le hct) 1).trans h3)
    (by positivity)).trans_eq ?_
  have := (sub_pos.2 hct).ne'
  rw [mul_right_comm, hu]
  congr 1
  field_simp

/-- **The variance of a sub-gamma variable is at most the variance factor**, if the mean is `0`.
Only the moment generating function at positive numbers is used, and the square integrability is a
part of the statement. -/
theorem HasSubgammaMGF.lintegral_sq_le [IsProbabilityMeasure μ] (h : HasSubgammaMGF X v c μ)
    (hX : Integrable X μ) (h0 : ∫ ω, X ω ∂μ = 0) :
    ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂μ ≤ v := by
  set t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have htlim : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht0 (n : ℕ) : 0 < t n := by positivity
  have hct : ∀ᶠ n in atTop, c * t n < 1 := by
    have := htlim.const_mul (c : ℝ)
    rw [mul_zero] at this
    exact this.eventually_lt_const one_pos
  have hblim : Tendsto (fun n ↦ ENNReal.ofReal (v / (1 - c * t n) *
      exp (v * t n ^ 2 / (2 * (1 - c * t n))))) atTop (𝓝 (ENNReal.ofReal v)) := by
    have hc : ContinuousAt (fun t : ℝ ↦ v / (1 - c * t) * exp (v * t ^ 2 / (2 * (1 - c * t)))) 0 :=
      by fun_prop (disch := simp)
    have := hc.tendsto.comp htlim
    simp only [mul_zero, sub_zero, div_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, exp_zero, mul_one] at this
    exact ENNReal.tendsto_ofReal this
  rw [← ENNReal.ofReal_coe_nnreal]
  have hXm := hX.aemeasurable
  calc ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂μ
      = ∫⁻ ω, liminf (fun n ↦
          ENNReal.ofReal ((exp (t n * X ω) - 1 - t n * X ω) * (2 / t n ^ 2))) atTop ∂μ :=
        lintegral_congr fun ω ↦ ((ENNReal.tendsto_ofReal
          (tendsto_exp_sub_one_sub_mul htlim ht0 (X ω))).liminf_eq).symm
    _ ≤ liminf (fun n ↦
          ∫⁻ ω, ENNReal.ofReal ((exp (t n * X ω) - 1 - t n * X ω) * (2 / t n ^ 2)) ∂μ) atTop :=
        lintegral_liminf_le' fun n ↦ by fun_prop
    _ ≤ liminf (fun n ↦ ENNReal.ofReal (v / (1 - c * t n) *
          exp (v * t n ^ 2 / (2 * (1 - c * t n))))) atTop := liminf_le_liminf <|
        hct.mono fun n hn ↦ h.lintegral_exp_sub_one_sub_le hX h0 (ht0 n) hn
    _ = _ := hblim.liminf_eq

end TauCeti
