/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.QuadraticPathValue
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TwoValuePath
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntervalMax
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.TanhSecondMoment
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EntropyStrongConvexity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EvenActivationInstability
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.GaussianHopfield
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.QuadraticFreeEnergyLimit
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetricEquation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetricInstability

/-!
# No replica symmetry in the Gaussian Hopfield model below its critical temperature

The free energy of the Hopfield model with Gaussian patterns, inverse temperature `b` and load `α`
is the minimum of `α W(q) + S(q)` over the monotone paths `q` with a positive denominator, where `W`
is `quadraticPathValue b` and `S` is the Ising entropy (`QuadraticFreeEnergyLimit.lean`). For
`b (1 + √α) ≤ 1` and `b < 1` the minimizer is the path `0`. This file proves that for
`b (1 + √α) > 1` the minimizer is not a constant path.

Let `c > 0` be a constant minimizer, and let `L = b / (1 - b (1 - c))`. The derivative of `W` at
constant paths is `-L² c / 2`, so the equations for a constant minimizer are `c = 𝔼 tanh² (z √r)`
and `r = α L² c`. If the value `c` is replaced by `c - δ` on one half of the unit interval and by
`c + δ` on the other half, then `W` decreases by `L² δ² / 4` to the leading order. So the
Almeida–Thouless number is `α L² 𝔼 (1 - tanh² (z √r))² = (r / c) 𝔼 (1 - tanh² (z √r))²`. It is
larger than `1`, by the same inequality that excludes a constant path in the SK model without a
field.

## Main results

* `SpinGlasses.quadraticPathValue_two_values_le`: the value of a path with two values.
* `SpinGlasses.lt_quadraticPathValue_const_add_isingEntropy`: no constant path is a minimizer.
* `SpinGlasses.not_ae_eq_const_of_quadraticPathValue_add_isingEntropy_eq`: the minimizer is not
  constant almost everywhere.

## References

* F. Camilli, P. Contucci, E. Mingione, *The solution of the Hopfield model with Gaussian patterns*,
  2026, arXiv:2610.32618, for the claim that replica symmetry fails below the critical temperature.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

variable {b c α P : ℝ} {q : ℝ → ℝ}

/-- The partition of the unit interval into two halves. -/
local notation "halves" => twoValues (1 / 2) 1

/-- The function `x ↦ 1 / x` decreases on `(0, K]` with a slope of at least `1 / K²`. -/
private theorem inv_le_inv_sub_sub_mul_inv_sq {x y K : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ K) :
    y⁻¹ ≤ x⁻¹ - (y - x) * (K ^ 2)⁻¹ := by
  have hy0 := hx.trans_le hxy
  have h1 : x⁻¹ - y⁻¹ = (y - x) * (x * y)⁻¹ := by field_simp
  have h2 : x * y ≤ K ^ 2 := by
    rw [sq]; exact mul_le_mul (hxy.trans hy) hy hy0.le (hy0.le.trans hy)
  linarith [mul_le_mul_of_nonneg_left (inv_anti₀ (mul_pos hx hy0) h2) (sub_nonneg.2 hxy)]

/-- **The value of a path with two values.** Let `b ≥ 0`, and let the path have the values
`0 ≤ x ≤ y ≤ 1` on the two halves of `[0, 1]`. If the denominator is positive at `0`, then the value
is smaller than the value at the constant path `(x + y) / 2` by at least
`(y - x)² / 16 (b / (1 - b (1 - y)))²`. -/
theorem quadraticPathValue_two_values_le {x y : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 1) (h0 : 0 < 1 - b * (1 - (x + y) / 2)) :
    quadraticPathValue b (stepPath 2 halves (twoValues x y)) ≤
      quadraticPathValue b (fun _ => (x + y) / 2) -
        (y - x) ^ 2 / 16 * (b / (1 - b * (1 - y))) ^ 2 := by
  set c := (x + y) / 2 with hc
  have hp := (isStepPath_twoValues_one_half hx hxy).isMonotonePath hy
  have hcm : c ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hq := IsMonotonePath.const hcm
  set D := quadraticPathDenom b (stepPath 2 halves (twoValues x y)) with hD
  set D₀ := quadraticPathDenom b (fun _ => c) with hD₀
  have eD (t) : D t = 1 - b * (1 - (max x t + max y t) / 2) := by
    rw [hD, quadraticPathDenom_twoValues ⟨one_half_pos.le, one_half_lt_one.le⟩]; ring
  have eD₀ (t) : D₀ t = 1 - b * (1 - max c t) := quadraticPathDenom_const b c t
  have hle (t : ℝ) : D₀ t ≤ D t := by
    rw [eD, eD₀]
    gcongr
    refine max_le ?_ ?_
    · linarith [le_max_left x t, le_max_left y t]
    · linarith [le_max_right x t, le_max_right y t]
  have hpos (t : ℝ) : 0 < D₀ t := by
    rw [eD₀]; exact h0.trans_le (by gcongr; exact le_max_left c t)
  have hpt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (D t)⁻¹ ≤ (D₀ t)⁻¹ - (D t - D₀ t) * ((1 - b * (1 - y)) ^ 2)⁻¹ := by
    rcases le_or_gt y t with hyt | hyt
    · have hct : c ≤ t := by linarith
      simp [show D t = D₀ t by simp [eD, eD₀, hyt, hxy.trans hyt, hct]]
    have h1 : D t ≤ 1 - b * (1 - y) := by
      rw [eD]; gcongr
      linarith [max_le hxy hyt.le, max_le le_rfl hyt.le]
    exact inv_le_inv_sub_sub_mul_inv_sq (hpos t) (hle t) h1
  have hcD := hp.continuous_quadraticPathDenom hb
  have hcD₀ := hq.continuous_quadraticPathDenom hb
  have i0 : IntervalIntegrable (fun t => (D₀ t)⁻¹) volume 0 1 :=
    (hcD₀.inv₀ fun t => (hpos t).ne').intervalIntegrable _ _
  have i1 : IntervalIntegrable (fun t => (D t)⁻¹) volume 0 1 :=
    (hcD.inv₀ fun t => ((hpos t).trans_le (hle t)).ne').intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => (D t - D₀ t) * ((1 - b * (1 - y)) ^ 2)⁻¹) volume 0 1 :=
    ((hcD.sub hcD₀).mul_const _).intervalIntegrable _ _
  have h5 := intervalIntegral.integral_mono_on zero_le_one i1 (i0.sub i2) hpt
  have h6 : ∫ t in (0 : ℝ)..1, (D t - D₀ t) = b * (y - x) ^ 2 / 8 := by
    have e (t : ℝ) : D t - D₀ t = b * ((max x t + max y t) / 2 - max c t) := by
      rw [eD, eD₀]; ring
    simp only [e, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_max_add_max_div_two_sub_max ⟨hx, hxy.trans hy⟩
      ⟨hx.trans hxy, hy⟩]
    ring
  rw [intervalIntegral.integral_sub i0 i2, intervalIntegral.integral_mul_const, h6] at h5
  rw [quadraticPathValue_def, quadraticPathValue_def]
  refine (mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ b / 2)).trans_eq ?_
  rw [div_pow]
  ring

/-- The gain of a path with two values near `c`, in the form that the instability theorem needs. -/
private theorem eventually_quadraticPathValue_two_values_le (hb : 0 ≤ b) (hc : c < 1)
    (h0 : 0 < 1 - b * (1 - c)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (c, c), 0 ≤ z.1 → z.1 ≤ z.2 → (z.1 + z.2) / 2 = c →
      quadraticPathValue b (stepPath 2 halves (twoValues z.1 z.2)) ≤
        quadraticPathValue b (fun _ => c) -
          (z.2 - z.1) ^ 2 / 4 * ((b / (1 - b * (1 - c))) ^ 2 / 4 - ε) := by
  have hcont : ContinuousAt (fun z : ℝ × ℝ => (b / (1 - b * (1 - z.2))) ^ 2) (c, c) := by
    have := h0.ne'
    fun_prop (disch := assumption)
  filter_upwards [hcont.eventually_const_lt (sub_lt_self _ (mul_pos four_pos hε)),
    (continuous_snd.tendsto (c, c)).eventually_lt_const hc] with z h1 h2 h3 h4 h5
  have h6 := quadraticPathValue_two_values_le hb h3 h4 h2.le (by rwa [h5])
  rw [h5] at h6
  refine h6.trans (sub_le_sub_left ?_ _)
  calc (z.2 - z.1) ^ 2 / 4 * ((b / (1 - b * (1 - c))) ^ 2 / 4 - ε)
      = (z.2 - z.1) ^ 2 / 16 * ((b / (1 - b * (1 - c))) ^ 2 - 4 * ε) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1.le (by positivity)

/-- The constant step path has the same value, denominator and entropy as the constant function. -/
private theorem quadratic_stepPath_const (b c : ℝ) :
    quadraticPathValue b (stepPath 1 (fun p => p) κ[c]) = quadraticPathValue b (fun _ => c) ∧
      quadraticPathDenom b (stepPath 1 (fun p => p) κ[c]) = quadraticPathDenom b (fun _ => c) ∧
        isingEntropy (stepPath 1 (fun p => p) κ[c]) = isingEntropy fun _ => c := by
  have h : stepPath 1 (fun p => p) κ[c] =ᵐ[volume.restrict (Ioo 0 1)] fun _ => c :=
    (ae_restrict_mem measurableSet_Ioo).mono fun u hu => stepPath_const _ hu.1.le
  exact ⟨quadraticPathValue_congr_ae b h, quadraticPathDenom_congr_ae b h, isingEntropy_congr_ae h⟩

/-- The zero path is not a minimizer if `b (1 + √α) > 1` and `b < 1`: the free energy is not
annealed. -/
private theorem lt_quadraticPathValue_zero_add_isingEntropy (hb : 0 ≤ b) (hα : 0 < α)
    (hbα : 1 < b * (1 + √α)) (hb1 : b < 1)
    (hP : ∀ p, IsMonotonePath 1 p → 0 < quadraticPathDenom b p 0 →
      (P : EReal) ≤ ((α * quadraticPathValue b p : ℝ) : EReal) + isingEntropy p) :
    (P : EReal) < ((α * quadraticPathValue b (fun _ => 0) : ℝ) : EReal) +
      isingEntropy fun _ => 0 := by
  obtain ⟨P', p, hp, hp0, hpP, hmin⟩ := exists_quadraticPathValue_add_isingEntropy_eq hb hα
  have h1 := perceptronParisiValue_half_mul_sq_eq_of_isMinimizer hb hb1 hα hp hp0 hpP
    fun p' hp' h => (hmin p' hp' h).1
  have h2 := (perceptronParisiValue_half_mul_sq_eq_iff hα.le hb hb1).not.2 (not_le.2 hbα)
  have h3 := (hmin _ (IsMonotonePath.const (c := 0) (by simp))
    (by simpa [quadraticPathDenom_const] using hb1)).1
  have h4 := quadraticPathValue_const (b := b) (c := 0) (by simp) (by simpa using hb1)
  rw [isingEntropy_zero, add_zero, EReal.coe_le_coe_iff, h4] at h3
  rw [h1] at h2
  have h5 := hP p hp hp0
  rw [hpP, EReal.coe_le_coe_iff] at h5
  rw [isingEntropy_zero, add_zero, EReal.coe_lt_coe_iff, h4]
  refine h5.trans_lt (h3.lt_of_ne fun h => h2 (h.trans ?_))
  simp only [mul_zero, zero_div, sub_zero, mul_one]; ring

/-- **No constant path is a minimizer below the critical temperature.** Let `α > 0`, `b ≥ 0` and
`b (1 + √α) > 1`. Let `P` be a lower bound of `α W(q) + S(q)` over the monotone paths `q` with a
positive denominator, where `W` is `quadraticPathValue b` and `S` is the Ising entropy. Then the
value at every constant path `c ∈ [0, 1]` with a positive denominator is larger than `P`. -/
theorem lt_quadraticPathValue_const_add_isingEntropy (hb : 0 ≤ b) (hα : 0 < α)
    (hbα : 1 < b * (1 + √α)) (hc : c ∈ Icc (0 : ℝ) 1) (h0 : b * (1 - c) < 1)
    (hP : ∀ p, IsMonotonePath 1 p → 0 < quadraticPathDenom b p 0 →
      (P : EReal) ≤ ((α * quadraticPathValue b p : ℝ) : EReal) + isingEntropy p) :
    (P : EReal) < ((α * quadraticPathValue b (fun _ => c) : ℝ) : EReal) +
      isingEntropy fun _ => c := by
  have hκ := quadratic_stepPath_const b
  have h0' : 0 < 1 - b * (1 - c) := sub_pos.2 h0
  rcases hc.1.eq_or_lt with rfl | hc0
  · exact lt_quadraticPathValue_zero_add_isingEntropy hb hα hbα (by simpa using h0) hP
  rcases hc.2.eq_or_lt with rfl | hc1
  · rw [← (hκ 1).2.2, isingEntropy_const_one, EReal.coe_add_top]
    exact EReal.coe_lt_top _
  obtain ⟨r, hcr, hr⟩ := exists_integral_tanh_sq_sqrt_eq ⟨hc0.le, hc1⟩
  have hr0 := hc0.trans_le hcr
  by_contra hmin
  -- the second replica-symmetric equation
  have hD : ContinuousAt (fun v => 1 - b * (1 - v)) c := by fun_prop
  have h1 := eq_mul_of_forall_mul_add_isingEntropy_const_le hr0.le (.inl hr0) hr.symm
    (mul_nonneg (sq_nonneg _) hc0.le) ((hasDerivWithinAt_quadraticPathValue_const hc h0
      ).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ (Iic_mem_nhds hc1))) (α := α) (by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hc1),
      nhdsWithin_le_nhds (hD.eventually_const_lt h0')] with v hv hv1 hv2
    rw [(hκ c).2.2, (hκ v).2.2]
    exact (not_lt.1 hmin).trans (hP _ (IsMonotonePath.const ⟨hv, (mem_Iio.1 hv1).le⟩)
      (by rwa [quadraticPathDenom_const, max_eq_left hv])))
  -- the Almeida–Thouless number is larger than `1`
  have h2 := integral_tanh_sq_lt_sq_mul_integral (Real.sqrt_pos.2 hr0).ne'
  simp only [mul_comm √r, Real.sq_sqrt hr0.le, hr] at h2
  set B := ∫ z, (1 - Real.tanh (z * √r) ^ 2) ^ 2 ∂gaussianReal 0 1
  set A := (b / (1 - b * (1 - c))) ^ 2
  have h3 : 1 < α * A * B := by
    refine lt_of_mul_lt_mul_left ?_ hc0.le
    calc c * 1 < r * B := by rwa [mul_one]
      _ = c * (α * A * B) := by rw [h1]; ring
  obtain ⟨x, y, hx, hxy, hy, hxyc, h4⟩ := exists_two_values_add_isingEntropy_lt
    (V := fun x y => quadraticPathValue b (stepPath 2 halves (twoValues x y)))
    (V₀ := quadraticPathValue b fun _ => c) hα.le hr0 hr.symm
    (fun ε hε => eventually_quadraticPathValue_two_values_le hb hc1 h0' hε) h3
  rw [(hκ c).2.2] at h4
  refine hmin ((hP _ ((isStepPath_twoValues_one_half hx hxy).isMonotonePath hy) ?_).trans_lt h4)
  rw [quadraticPathDenom_twoValues ⟨one_half_pos.le, one_half_lt_one.le⟩, max_eq_left hx,
    max_eq_left (hx.trans hxy)]
  linear_combination h0' - b * hxyc

/-- **The minimizer is not constant below the critical temperature.** Let `α > 0`, `b ≥ 0` and
`b (1 + √α) > 1`. A minimizer of `α W(q) + S(q)` over the monotone paths with a positive denominator
is not equal to a constant almost everywhere on `(0, 1)`. -/
theorem not_ae_eq_const_of_quadraticPathValue_add_isingEntropy_eq (hb : 0 ≤ b) (hα : 0 < α)
    (hbα : 1 < b * (1 + √α)) (hq : IsMonotonePath 1 q) (h0 : 0 < quadraticPathDenom b q 0)
    (hqP : ((α * quadraticPathValue b q : ℝ) : EReal) + isingEntropy q = P)
    (hP : ∀ p, IsMonotonePath 1 p → 0 < quadraticPathDenom b p 0 →
      (P : EReal) ≤ ((α * quadraticPathValue b p : ℝ) : EReal) + isingEntropy p) (c : ℝ) :
    ¬ q =ᵐ[volume.restrict (Ioo 0 1)] fun _ => c := by
  intro h
  have hc := hq.mem_Icc_of_ae_eq_const h
  rw [quadraticPathDenom_congr_ae b h, quadraticPathDenom_const, max_eq_left hc.1] at h0
  have h1 := lt_quadraticPathValue_const_add_isingEntropy hb hα hbα hc (sub_pos.1 h0) hP
  rw [← quadraticPathValue_congr_ae b h, ← isingEntropy_congr_ae h, hqP] at h1
  exact lt_irrefl _ h1

end SpinGlasses
