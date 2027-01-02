/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.GaussianHopfieldGroundState
public import Mathlib.Probability.CDF
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.GaussianCosh
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.GaussianCoshRpow
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FrozenPathBound
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.QuadraticFreeEnergyLimit
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.QuadraticPathValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# The largest energy of the Gaussian Hopfield model: paths with one step

Let `E` be the limit of the largest energy per spin of the Hopfield model with Gaussian patterns and
`M / N → α`. The variational formula at constant paths gives `E ≤ (√α + √(2/π))² / 2`
(`GaussianHopfieldGroundState.lean`). Here a path with one step gives a better bound. Let
`0 < μ`, `0 < c` and `μ + c < 1`. At the inverse temperature `b`, take the path with the value `0`
on `[0, μ / b)` and the value `v` on `[μ / b, 1)`, where `b (1 - μ / b) (1 - v) = c`. The pattern
term of this path is explicit, and its entropy is at most `b B`, if

`log (2 Φ x) ≤ μ B + c x² / (2 μ)` for all `x ≥ 0`,

where `Φ` is the distribution function of the standard Gaussian law. For `b → ∞` this gives

`E ≤ α log ((1 - c) / (1 - c - μ)) / (2 μ) + B`.

For `μ → 0` the best bound of this form is the one from constant paths. With `c = 0.68` and
`μ = 0.16` it gives `E < (1 + α) / 2` for all `α < 0.055`.

## Main results

* `SpinGlasses.le_of_tendsto_integral_abs_max_half_mul_sq`: the bound.
* `SpinGlasses.log_two_mul_cdf_gaussianReal_le`: the numerical inequality for `c = 0.68` and
  `μ = 0.16`.
* `SpinGlasses.le_sub_of_tendsto_integral_abs_max_half_mul_sq`,
  `SpinGlasses.lt_one_add_div_two_of_tendsto_integral_abs_max_half_mul_sq`: an explicit affine
  bound, and `E < (1 + α) / 2` for `0 < α < 0.055`.

## References

No source was found for the bound. The constant paths and the comparison with `(1 + α) / 2` are in

* A. Ali, J. Boursier, H.-B. Chen, F.-H. Ho, V. Issa, J.-C. Mourrat, *Free energy of the Hopfield
  model*, 2026, arXiv:2611.03306, Proposition 1.6.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set Real

namespace SpinGlasses

open scoped IsingPerturbation

variable {α b c μ B P E : ℝ}

/-- **The entropy of the path** with the value `0` on `[0, μ / b)` and the value `v` on
`[μ / b, 1)`, where `b (1 - (1 - μ / b) v) = μ + c`, is at most `b B`. -/
private theorem isingEntropy_one_step_le {v : ℝ} (hμ : 0 < μ) (hμb : μ < b) (hv0 : 0 ≤ v)
    (hv : b * (1 - (1 - μ / b) * v) = μ + c)
    (hB : ∀ x, 0 ≤ x → log (2 * cdf (gaussianReal 0 1) x) ≤ μ * B + c * x ^ 2 / (2 * μ)) :
    isingEntropy (stepPath 2 (twoValues (μ / b) 1) (twoValues 0 v)) ≤ ((b * B : ℝ) : EReal) := by
  have hb : 0 < b := hμ.trans hμb
  have hm : μ / b ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, (div_lt_one hb).2 hμb⟩
  rw [isingEntropy_zero_top hm hv0]
  refine iSup_le fun t => EReal.coe_le_coe_iff.2 ?_
  have ht : (0 : ℝ) ≤ t := t.property
  have h0 := integral_cosh_rpow_gaussianReal_pos (m := 0) (v := 1) (μ / b) √(t : ℝ) 0
  simp only [add_zero] at h0
  have h1 := Real.log_le_log h0 (integral_cosh_rpow_gaussianReal_le_cdf hm.1.le √(t : ℝ))
  have hΦ := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (μ / b * |√(t : ℝ)|)
  rw [mul_right_comm, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
  have h2 := hB (μ / b * |√(t : ℝ)|) (by positivity)
  rw [mul_pow, sq_abs, sq_sqrt ht] at h2
  rw [sq_sqrt ht] at h1
  have h3 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add_left h2 _)) (inv_pos.2 hm.1).le
  have h4 : 1 - (1 - μ / b) * v = (μ + c) / b := by rw [← hv]; field_simp
  rw [h4]
  refine (sub_le_sub_right h3 _).trans_eq ?_
  field_simp
  ring

/-- **The bound at a finite inverse temperature** `b > μ + c`. -/
private theorem le_of_forall_one_step (hα : 0 ≤ α) (hμ : 0 < μ) (hc : 0 < c) (hμc : μ + c < 1)
    (hB : ∀ x, 0 ≤ x → log (2 * cdf (gaussianReal 0 1) x) ≤ μ * B + c * x ^ 2 / (2 * μ))
    (hb : 1 ≤ b)
    (hP : ∀ p, IsMonotonePath 1 p → 0 < quadraticPathDenom b p 0 →
      (P : EReal) ≤ ((α * quadraticPathValue b p : ℝ) : EReal) + isingEntropy p) :
    P ≤ b * (α * (log ((1 - c) / (1 - c - μ)) / (2 * μ)) + B) + α * (-log (1 - c - μ) / 2) := by
  have hb0 : 0 < b := one_pos.trans_le hb
  have hμb : μ < b := by linarith
  have hm : μ / b ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, (div_lt_one hb0).2 hμb⟩
  have hbμ : 0 < b - μ := sub_pos.2 hμb
  obtain ⟨v, hvdef⟩ : ∃ v, v = 1 - c / (b - μ) := ⟨_, rfl⟩
  have hv0 : 0 ≤ v := by
    rw [hvdef, sub_nonneg, div_le_one hbμ]
    linarith
  have hv1 : v ≤ 1 := by
    rw [hvdef]
    linarith [div_nonneg hc.le hbμ.le]
  have hv : b * (1 - (1 - μ / b) * v) = μ + c := by
    rw [hvdef]
    field_simp
    ring
  have e0 : 1 - b * (1 - μ / b * 0 - (1 - μ / b) * v) = 1 - c - μ := by linear_combination -hv
  -- the denominator at `v`
  have hD1 : 1 - b * (1 - v) ≤ 1 - c := by
    have h : c ≤ b * (c / (b - μ)) := by
      rw [← mul_div_assoc, le_div_iff₀ hbμ]
      nlinarith
    rw [hvdef]
    linarith
  have hD0 : 1 - c - μ ≤ 1 - b * (1 - v) := by
    have h : b * (c / (b - μ)) ≤ c + μ := by
      rw [← mul_div_assoc, div_le_iff₀ hbμ]
      nlinarith [mul_pos hμ (by linarith : 0 < 1 - (μ + c)), mul_nonneg hμ.le (sub_nonneg.2 hb)]
    rw [hvdef]
    linarith
  have hpos : 0 < 1 - c - μ := by linarith
  have hpath := isStepPath_twoValues_weight hm le_rfl hv0
  have h := hP _ (hpath.isMonotonePath (by simpa using hv1)) (by
    rw [quadraticPathDenom_twoValues ⟨hm.1.le, hm.2.le⟩, max_self, max_eq_left hv0, e0]
    exact hpos)
  replace h := h.trans (add_le_add_right (isingEntropy_one_step_le hμ hμb hv0 hv hB) _)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, quadraticPathValue_twoValues hm le_rfl hv0 hv1
    (by rw [e0]; exact hpos) (hpos.trans_le hD0), e0] at h
  have h1 : log ((1 - b * (1 - v)) / (1 - c - μ)) / (2 * (μ / b)) ≤
      b * (log ((1 - c) / (1 - c - μ)) / (2 * μ)) := by
    rw [show b * (log ((1 - c) / (1 - c - μ)) / (2 * μ)) =
      log ((1 - c) / (1 - c - μ)) / (2 * (μ / b)) by field_simp]
    exact div_le_div_of_nonneg_right (Real.log_le_log (div_pos (hpos.trans_le hD0) hpos)
      (div_le_div_of_nonneg_right hD1 hpos.le)) (by have := hm.1; positivity)
  have h2 := Real.log_le_log hpos hD0
  have h3 := mul_le_mul_of_nonneg_left (sub_le_sub h1 (div_le_div_of_nonneg_right h2 two_pos.le)) hα
  simp only [mul_zero, zero_div, zero_add] at h
  linarith

/-- **An upper bound for the largest energy of the Gaussian Hopfield model.** Let `M N / N → α > 0`,
and let the largest energy per spin converge in `L¹` to `E`. Let `0 < μ`, `0 < c`, `μ + c < 1`, and
let `log (2 Φ x) ≤ μ B + c x² / (2 μ)` for all `x ≥ 0`. Then
`E ≤ α log ((1 - c) / (1 - c - μ)) / (2 μ) + B`. -/
theorem le_of_tendsto_integral_abs_max_half_mul_sq (hα : 0 < α) (hμ : 0 < μ) (hc : 0 < c)
    (hμc : μ + c < 1)
    (hB : ∀ x, 0 ≤ x → log (2 * cdf (gaussianReal 0 1) x) ≤ μ * B + c * x ^ 2 / (2 * μ))
    {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (hE : Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Function.max (fun σ : Fin N → ℤˣ =>
        ∑ a, patternField[N, σ, x a] ^ 2 / 2) - E| ∂patternLaw[M N, N]) atTop (𝓝 0)) :
    E ≤ α * (log ((1 - c) / (1 - c - μ)) / (2 * μ)) + B := by
  obtain ⟨E', -, hP, hlim⟩ := exists_tendsto_integral_abs_max_half_mul_sq hα
  obtain rfl : E = E' := eq_of_tendsto_integral_norm_sub (E := ℝ)
    (.of_forall fun N => (integrable_max_half_mul_sq (M N) N).const_mul (N : ℝ)⁻¹) hE (hlim M hM)
  set A := α * (log ((1 - c) / (1 - c - μ)) / (2 * μ)) + B with hA
  have hl : Tendsto (fun b : ℝ => A + b⁻¹ * (α * (-log (1 - c - μ) / 2) + log 2)) atTop (𝓝 A) := by
    simpa using (tendsto_inv_atTop_zero.mul_const
      (α * (-log (1 - c - μ) / 2) + log 2)).const_add A
  refine ge_of_tendsto hl ?_
  filter_upwards [eventually_ge_atTop 1] with b hb
  have hb0 : 0 < b := one_pos.trans_le hb
  obtain ⟨P, q, hq, h0, hqP, hmin⟩ := exists_quadraticPathValue_add_isingEntropy_eq hb0.le hα
  have h1 := (hP b hb0 P q hq h0 hqP fun p hp hp0 => (hmin p hp hp0).1).2
  have h2 := mul_le_mul_of_nonneg_left (le_of_forall_one_step hα.le hμ hc hμc hB hb
    fun p hp hp0 => (hmin p hp hp0).1) (inv_pos.2 hb0).le
  rw [← hA, mul_add, inv_mul_cancel_left₀ hb0.ne'] at h2
  linarith

/-- The polynomial inequality behind `log_two_mul_cdf_gaussianReal_le`. -/
private theorem one_add_mul_le_mul_sum {a x : ℝ} (ha : a ≤ 0.7979) (hx : 0 ≤ x) :
    1 + a * (x - x ^ 3 / 6 + x ^ 5 / 40) ≤ 1.06752 * (1 + 0.68 * x ^ 2 / (2 * 0.16) +
      (0.68 * x ^ 2 / (2 * 0.16)) ^ 2 / 2 + (0.68 * x ^ 2 / (2 * 0.16)) ^ 3 / 6) := by
  have h0 : 0 ≤ x - x ^ 3 / 6 + x ^ 5 / 40 := by
    have h : x - x ^ 3 / 6 + x ^ 5 / 40 =
        x * ((x ^ 2 / 10 - 1 / 3) ^ 2 * 5 / 2 + 13 / 18) := by ring
    rw [h]
    positivity
  have h1 := mul_le_mul_of_nonneg_right ha h0
  have h3 : 0 ≤ (x - 0.1639) ^ 2 * (x + 2 * 0.1639) := by positivity
  have h4 : 0 ≤ (x - 0.1639) ^ 2 * (x ^ 2 + 2 * 0.1639 * x + 3 * 0.1639 ^ 2) := by positivity
  have h5 : 0 ≤ x ^ 4 * (x - 1) ^ 2 := by positivity
  have h6 : 0 ≤ (x ^ 3 - 0.1639 ^ 3) ^ 2 := by positivity
  have h7 := sq_nonneg (x - 0.1635)
  have h8 := sq_nonneg (x - 0.1645)
  refine (add_le_add_right h1 1).trans ?_
  norm_num at h3 h4 h6 h7 h8 ⊢
  linarith

/-- **The numerical inequality** for `c = 0.68`, `μ = 0.16` and `B = 0.408365`:
`log (2 Φ x) ≤ μ B + c x² / (2 μ)` for `x ≥ 0`. The two sides are closest at `x ≈ 0.164`, where the
difference is about `4 · 10⁻⁵`. The proof compares Taylor polynomials of `Φ` and of `exp`. -/
theorem log_two_mul_cdf_gaussianReal_le {x : ℝ} (hx : 0 ≤ x) :
    log (2 * cdf (gaussianReal 0 1) x) ≤ 0.16 * 0.408365 + 0.68 * x ^ 2 / (2 * 0.16) := by
  have hΦ := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x
  rcases le_or_gt (x ^ 2) 6 with h6 | h6
  · rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add]
    have hK : (1.06752 : ℝ) ≤ rexp (0.16 * 0.408365) := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 5)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hexp := Real.sum_le_exp_of_nonneg (x := 0.68 * x ^ 2 / (2 * 0.16)) (by positivity) 4
    have ha : √(2 / π) ≤ 0.7979 := by
      rw [sqrt_le_left (by norm_num), div_le_iff₀ pi_pos]
      linarith [pi_gt_d4]
    have hsqrt : x / √(2 * π) = √(2 / π) * x / 2 := by
      rw [sqrt_mul zero_le_two, sqrt_div zero_le_two]
      have h2 : √2 * √2 = 2 := mul_self_sqrt zero_le_two
      field_simp
      linear_combination (-x) * h2
    have h1 :=
      TauCeti.Probability.cdf_gaussianReal_sub_half_le_mul_sum_range_two_mul_add_one hx h6 1
    refine le_trans ?_ ((one_add_mul_le_mul_sum ha hx).trans
      (mul_le_mul hK (le_trans (le_of_eq ?_) hexp) (by positivity) (Real.exp_pos _).le))
    · rw [hsqrt] at h1
      generalize √(2 / π) = r at h1 ⊢
      norm_num [Finset.sum_range_succ, Nat.factorial] at h1
      linear_combination 2 * h1
    · norm_num [Finset.sum_range_succ, Nat.factorial]
  · have h1 := Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left (cdf_le_one (gaussianReal 0 1) x) zero_le_two)
    rw [mul_one] at h1
    have h2 := Real.log_two_lt_d9
    norm_num at h2 ⊢
    linarith

/-- **An explicit bound for the largest energy of the Gaussian Hopfield model:** let
`M N / N → α > 0`, and let the largest energy per spin converge in `L¹` to `E`. Then
`E ≤ (1 + α) / 2 - (0.091635 - 1.66609 α)`. -/
theorem le_sub_of_tendsto_integral_abs_max_half_mul_sq (hα : 0 < α)
    {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (hE : Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Function.max (fun σ : Fin N → ℤˣ =>
        ∑ a, patternField[N, σ, x a] ^ 2 / 2) - E| ∂patternLaw[M N, N]) atTop (𝓝 0)) :
    E ≤ (1 + α) / 2 - (0.091635 - 1.66609 * α) := by
  have h1 := le_of_tendsto_integral_abs_max_half_mul_sq hα (μ := 0.16) (c := 0.68) (B := 0.408365)
    (by norm_num) (by norm_num) (by norm_num) (fun x hx => log_two_mul_cdf_gaussianReal_le hx) hM hE
  have e : ((1 : ℝ) - 0.68) / (1 - 0.68 - 0.16) = 2 := by norm_num
  rw [e, show (2 : ℝ) * 0.16 = 8 / 25 by norm_num] at h1
  have h2 := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le hα.le
  norm_num at h1 h2 ⊢
  linarith

/-- **The largest energy of the Gaussian Hopfield model is below the one of a stored sign pattern**
for `0 < α < 0.055`: let `M N / N → α`, and let the largest energy per spin converge in `L¹` to `E`.
Then `E < (1 + α) / 2`. -/
theorem lt_one_add_div_two_of_tendsto_integral_abs_max_half_mul_sq (hα : 0 < α) (h : α < 0.055)
    {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (hE : Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Function.max (fun σ : Fin N → ℤˣ =>
        ∑ a, patternField[N, σ, x a] ^ 2 / 2) - E| ∂patternLaw[M N, N]) atTop (𝓝 0)) :
    E < (1 + α) / 2 := by
  have h1 := le_sub_of_tendsto_integral_abs_max_half_mul_sq hα hM hE
  norm_num at h h1 ⊢
  linarith

end SpinGlasses
