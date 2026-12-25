/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ComplexProdOneAdd
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Products of independent positive factors near one are asymptotically log-normal

Consider a triangular array of independent positive random variables `X i j` with mean one. If the
row sums of the variances tend to `v` and the row sums of `E (X i j - 1) ^ 4` tend to zero, then `∑
j, log (X i j)` converges in distribution to the Gaussian law with mean `-v / 2` and variance `v`.
So the products `∏ j, X i j`, which have mean one, are asymptotically log-normal.

The proof expands `x ^ (I t)` at `x = 1` with a remainder that is bounded by `|x - 1| ^ 3` for all
`x > 0`. So no truncation of the logarithm near zero is needed.

## Main results

* `Complex.exists_norm_exp_mul_log_sub_le`: the expansion of `x ^ (I t)`.
* `ProbabilityTheory.tendstoInDistribution_sum_log_pi`: the limit theorem.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace Complex

/-- The expansion of `x ^ (I t)` at `x = 1` for `|x - 1| ≤ 1 / 2`. -/
private theorem norm_exp_mul_log_sub_le_of_abs_le (t : ℝ) {y : ℝ} (hy : |y| ≤ 1 / 2) :
    ‖exp (t * Real.log (1 + y) * I) -
        (1 + t * y * I - (t ^ 2 + t * I) / 2 * y ^ 2)‖ ≤
      (8 * |t| ^ 3 * Real.exp |t| + 2 * |t| + 9 / 4 * |t| ^ 2) * |y| ^ 3 := by
  set u := Real.log (1 + y) with hu
  have hy0 := abs_nonneg y
  have h1 : |u - y + y ^ 2 / 2| ≤ 2 * |y| ^ 3 := by
    have h := Real.abs_log_sub_add_sum_range_le (x := -y) (by rw [abs_neg]; linarith) 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, sub_neg_eq_add, ← hu] at h
    calc |u - y + y ^ 2 / 2| ≤ |y| ^ (2 + 1) / (1 - |y|) := by
          refine le_of_eq_of_le (congrArg _ ?_) h
          push_cast
          ring
      _ ≤ 2 * |y| ^ 3 := by
          rw [div_le_iff₀ (by linarith)]
          linear_combination 2 * mul_nonneg (pow_nonneg hy0 3) (sub_nonneg.2 hy)
  have h2 : |u - y| ≤ 3 / 2 * |y| ^ 2 := by
    have h := abs_add_le (u - y + y ^ 2 / 2) (-(y ^ 2 / 2))
    simp only [add_neg_cancel_right, abs_neg, abs_div, abs_pow, abs_two] at h
    nlinarith [sq_nonneg |y|]
  have h3 : |u| ≤ 2 * |y| := by
    have h := abs_add_le (u - y) y
    rw [sub_add_cancel] at h
    nlinarith
  have h4 : |u ^ 2 - y ^ 2| ≤ 9 / 2 * |y| ^ 3 := by
    have h := abs_add_le u y
    rw [sq_sub_sq, abs_mul]
    calc |u + y| * |u - y| ≤ 3 * |y| * (3 / 2 * |y| ^ 2) :=
          mul_le_mul (by linarith) h2 (abs_nonneg _) (by positivity)
      _ = 9 / 2 * |y| ^ 3 := by ring
  have hz : ‖(t * u * I : ℂ)‖ = |t| * |u| := by simp
  have h5 : ‖exp (t * u * I) - (1 + t * u * I + (t * u * I) ^ 2 / 2)‖ ≤
      8 * |t| ^ 3 * Real.exp |t| * |y| ^ 3 := by
    have h := norm_exp_sub_sum_le_norm_mul_exp (t * u * I : ℂ) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hz] at h
    calc _ ≤ (|t| * |u|) ^ 3 * Real.exp (|t| * |u|) := by
          refine le_of_eq_of_le (congrArg _ ?_) h
          simp [Nat.factorial]
      _ ≤ (|t| * (2 * |y|)) ^ 3 * Real.exp |t| := by
          gcongr
          nlinarith [abs_nonneg t]
      _ = _ := by ring
  have h6 : exp (t * u * I) - (1 + t * y * I - (t ^ 2 + t * I) / 2 * y ^ 2) =
      (exp (t * u * I) - (1 + t * u * I + (t * u * I) ^ 2 / 2)) +
        ((t * (u - y + y ^ 2 / 2) : ℝ) * I - (t ^ 2 / 2 * (u ^ 2 - y ^ 2) : ℝ)) := by
    push_cast
    linear_combination (t : ℂ) ^ 2 * u ^ 2 / 2 * I_sq
  refine (congrArg _ h6).trans_le ((norm_add_le _ _).trans ?_)
  have h7 := norm_sub_le ((t * (u - y + y ^ 2 / 2) : ℝ) * I) ((t ^ 2 / 2 * (u ^ 2 - y ^ 2) : ℝ) : ℂ)
  simp only [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_div, abs_pow,
    abs_two] at h7
  have h8 := mul_le_mul_of_nonneg_left h1 (abs_nonneg t)
  have h9 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ |t| ^ 2 / 2)
  linarith

/-- **The second-order expansion of `x ^ (I t)` at `x = 1`** has a remainder of order `|x - 1| ^ 3`,
uniformly in `x > 0`. -/
theorem exists_norm_exp_mul_log_sub_le (t : ℝ) : ∃ C, 0 ≤ C ∧ ∀ x : ℝ, 0 < x →
    ‖exp (t * Real.log x * I) -
        (1 + t * (x - 1) * I - (t ^ 2 + t * I) / 2 * (x - 1) ^ 2)‖ ≤ C * |x - 1| ^ 3 := by
  refine ⟨(8 * |t| ^ 3 * Real.exp |t| + 2 * |t| + 9 / 4 * |t| ^ 2) +
    (16 + 4 * |t| + (|t| ^ 2 + |t|)), by positivity, fun x hx => ?_⟩
  rcases le_or_gt |x - 1| (1 / 2) with h | h
  · have h1 := norm_exp_mul_log_sub_le_of_abs_le t h
    rw [add_sub_cancel, ofReal_sub, ofReal_one] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact le_add_of_nonneg_right (by positivity)
  · have h1 : ‖exp (t * Real.log x * I)‖ = 1 := by
      rw [← ofReal_mul, norm_exp_ofReal_mul_I]
    have h2 : ‖(1 + t * (x - 1) * I - (t ^ 2 + t * I) / 2 * (x - 1) ^ 2 : ℂ)‖ ≤
        1 + |t| * |x - 1| + (|t| ^ 2 + |t|) / 2 * |x - 1| ^ 2 := by
      have hx1 : ‖(x - 1 : ℂ)‖ = |x - 1| := by
        rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
      · simp [hx1]
      · rw [norm_mul, norm_div, norm_pow, hx1]
        gcongr
        · refine (norm_add_le _ _).trans ?_
          simp
        · simp
    refine (norm_sub_le _ _).trans ?_
    rw [h1]
    set y := |x - 1|
    have hy3 : 1 ≤ 8 * y ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) h.le 3]
    have hy1 : y ≤ 4 * y ^ 3 := by nlinarith [mul_pos (by linarith : 0 < y) (by linarith : 0 < y)]
    have hy2 : y ^ 2 ≤ 2 * y ^ 3 := by nlinarith [sq_nonneg y]
    have h3 := mul_le_mul_of_nonneg_left hy1 (abs_nonneg t)
    have h4 := mul_le_mul_of_nonneg_left hy2 (by positivity : 0 ≤ (|t| ^ 2 + |t|) / 2)
    have h5 : 0 ≤ (8 * |t| ^ 3 * Real.exp |t| + 2 * |t| + 9 / 4 * |t| ^ 2) * y ^ 3 := by
      have : 0 ≤ y := abs_nonneg _
      positivity
    linarith

end Complex

namespace ProbabilityTheory

/-- The expectation of an integrable function `φ` minus its quadratic expansion at the mean `1`, for
a law with mean `1`: the linear term does not contribute. -/
private theorem integral_sub_one_add_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] {φ : ℝ → ℂ}
    (hφ : Integrable φ μ) (hi1 : Integrable (fun x : ℝ => x - 1) μ) (h0 : ∫ x : ℝ, (x - 1) ∂μ = 0)
    (hi2 : Integrable (fun x : ℝ => (x - 1) ^ 2) μ) (a b : ℂ) :
    ∫ x, φ x ∂μ - 1 + b * (∫ x, (x - 1) ^ 2 ∂μ : ℝ) =
      ∫ x, (φ x - 1 - a * ((x - 1 : ℝ) : ℂ) + b * (((x - 1) ^ 2 : ℝ) : ℂ)) ∂μ := by
  have hlin : Integrable (fun x : ℝ => a * ((x - 1 : ℝ) : ℂ)) μ :=
    (hi1.ofReal (𝕜 := ℂ)).const_mul a
  have hquad : Integrable (fun x : ℝ => b * (((x - 1) ^ 2 : ℝ) : ℂ)) μ :=
    (hi2.ofReal (𝕜 := ℂ)).const_mul b
  have e1 := integral_add ((hφ.sub (integrable_const 1)).sub hlin) hquad
  have e2 := integral_sub (hφ.sub (integrable_const 1)) hlin
  have e3 := integral_sub hφ (integrable_const (1 : ℂ))
  simp only [Pi.sub_apply] at e1 e2
  have hlin0 : ∫ x, a * ((x - 1 : ℝ) : ℂ) ∂μ = 0 := by
    rw [integral_const_mul, integral_complex_ofReal, h0]
    simp
  have hquad0 : ∫ x, b * (((x - 1) ^ 2 : ℝ) : ℂ) ∂μ = b * (∫ x, (x - 1) ^ 2 ∂μ : ℝ) := by
    rw [integral_const_mul, integral_complex_ofReal]
  rw [e2, e3, hlin0, hquad0] at e1
  rw [e1]
  simp

/-- A positive random variable with mean one: the expansion of the characteristic function of its
logarithm in terms of its variance, with a remainder that is controlled by the fourth moment. -/
theorem exists_norm_integral_exp_mul_log_sub_le (t : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (μ : Measure ℝ)
    [IsProbabilityMeasure μ], (∀ᵐ x ∂μ, 0 < x) → MemLp id 4 μ → ∫ x, x ∂μ = 1 → ∀ δ : ℝ, 0 < δ →
    ‖∫ x, Complex.exp (t * Real.log x * Complex.I) ∂μ - 1 +
        (t ^ 2 + t * Complex.I) / 2 * (∫ x, (x - 1) ^ 2 ∂μ : ℝ)‖ ≤
      C * (δ * ∫ x, (x - 1) ^ 2 ∂μ + δ⁻¹ * ∫ x, (x - 1) ^ 4 ∂μ) := by
  obtain ⟨C, hC, h⟩ := Complex.exists_norm_exp_mul_log_sub_le t
  refine ⟨C, hC, fun μ _ hpos hμ hmean δ hδ => ?_⟩
  have h4 : MemLp (fun x : ℝ => x - 1) 4 μ := hμ.sub (memLp_const 1)
  have hi4 : Integrable (fun x : ℝ => (x - 1) ^ 4) μ := by
    simpa [Even.pow_abs (by decide : Even 4)] using h4.integrable_norm_pow (by norm_num)
  have h2 : MemLp (fun x : ℝ => x - 1) 2 μ := h4.mono_exponent (by norm_num)
  have hi2 : Integrable (fun x : ℝ => (x - 1) ^ 2) μ := h2.integrable_sq
  have hi1 : Integrable (fun x : ℝ => x - 1) μ := h2.integrable one_le_two
  have hexp : Integrable (fun x : ℝ => Complex.exp (t * Real.log x * Complex.I)) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => by
      rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
  have h0 : ∫ x : ℝ, (x - 1) ∂μ = 0 := by
    have h1 := integral_sub (hμ.integrable (by norm_num)) (integrable_const (1 : ℝ))
    simp only [id_eq, hmean, integral_const, probReal_univ, smul_eq_mul, mul_one, sub_self] at h1
    exact h1
  have hsplit := integral_sub_one_add_eq hexp hi1 h0 hi2 (t * Complex.I)
    ((t ^ 2 + t * Complex.I) / 2)
  rw [hsplit]
  refine (norm_integral_le_of_norm_le (((hi2.const_mul δ).add (hi4.const_mul δ⁻¹)).const_mul C)
    ?_).trans_eq ?_
  · filter_upwards [hpos] with x hx
    refine le_trans (le_of_eq (congrArg _ (by push_cast; ring))) ((h x hx).trans
      (mul_le_mul_of_nonneg_left ?_ hC))
    have h5 := two_mul_le_add_sq (δ * |x - 1|) (|x - 1| ^ 2)
    have h6 : |x - 1| ^ 3 = δ⁻¹ * (δ * |x - 1| * |x - 1| ^ 2) := by field_simp
    have h7 : δ * (x - 1) ^ 2 + δ⁻¹ * (x - 1) ^ 4 =
        δ⁻¹ * ((δ * |x - 1|) ^ 2 + (|x - 1| ^ 2) ^ 2) := by
      rw [mul_pow, sq_abs]
      field_simp
    rw [Pi.add_apply, h6, h7]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hδ.le)
    nlinarith [sq_nonneg (δ * |x - 1|), sq_nonneg (|x - 1| ^ 2)]
  · rw [integral_const_mul]
    congr 1
    simp only [Pi.add_apply]
    rw [integral_add (hi2.const_mul δ) (hi4.const_mul δ⁻¹), integral_const_mul, integral_const_mul]

/-- The square of the second moment is at most the fourth moment. -/
private theorem sq_integral_sq_le {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : MemLp id 4 μ) :
    (∫ x, (x - 1) ^ 2 ∂μ) ^ 2 ≤ ∫ x, (x - 1) ^ 4 ∂μ := by
  have h4 : MemLp (fun x : ℝ => x - 1) 4 μ := hμ.sub (memLp_const 1)
  have hi4 : Integrable (fun x : ℝ => (x - 1) ^ 4) μ := by
    simpa [Even.pow_abs (by decide : Even 4)] using h4.integrable_norm_pow (by norm_num)
  have h2 : MemLp (fun x : ℝ => (x - 1) ^ 2) 2 μ :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 (by simpa [← pow_mul] using hi4)
  have h := variance_nonneg (fun x : ℝ => (x - 1) ^ 2) μ
  rw [variance_eq_sub h2] at h
  simpa [← pow_mul] using h

/-- If nonnegative numbers `a i` are at most `C (δ s i + δ⁻¹ r i)` for every `δ > 0`, where `s`
converges and `r` tends to zero, then `a` tends to zero. -/
private theorem tendsto_zero_of_forall_le {ι : Type*} {l : Filter ι} {a s r : ι → ℝ} {C v : ℝ}
    (hC : 0 ≤ C) (ha : ∀ i, 0 ≤ a i) (h : ∀ i δ, 0 < δ → a i ≤ C * (δ * s i + δ⁻¹ * r i))
    (hs : Tendsto s l (𝓝 v)) (hr : Tendsto r l (𝓝 0)) : Tendsto a l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun i => hb.trans_le (ha i),
    fun b hb => ?_⟩
  have hD : 0 < C * |v| + 1 := by positivity
  have hlim : Tendsto (fun i => C * (b / (C * |v| + 1) * s i + (b / (C * |v| + 1))⁻¹ * r i)) l
      (𝓝 (C * (b / (C * |v| + 1) * v + (b / (C * |v| + 1))⁻¹ * 0))) :=
    ((hs.const_mul _).add (hr.const_mul _)).const_mul C
  have hlt : C * (b / (C * |v| + 1) * v + (b / (C * |v| + 1))⁻¹ * 0) < b := by
    have hquot : C * (b / (C * |v| + 1) * v + (b / (C * |v| + 1))⁻¹ * 0) =
        C * b * v / (C * |v| + 1) := by ring
    rw [hquot, div_lt_iff₀ hD]
    nlinarith [mul_nonneg (mul_nonneg hC hb.le) (sub_nonneg.2 (le_abs_self v))]
  exact (hlim.eventually_lt_const hlt).mono fun i hi => (h i _ (by positivity)).trans_lt hi

variable {ι : Type*} {l : Filter ι} {κ : ι → Type*} [∀ i, Fintype (κ i)]
  (μ : ∀ i, κ i → Measure ℝ) [∀ i j, IsProbabilityMeasure (μ i j)]
  (hpos : ∀ i j, ∀ᵐ x ∂μ i j, 0 < x) (hμ : ∀ i j, MemLp id 4 (μ i j))
  (hmean : ∀ i j, ∫ x, x ∂μ i j = 1) {v : ℝ≥0}
  (hvar : Tendsto (fun i => ∑ j, ∫ x, (x - 1) ^ 2 ∂μ i j) l (𝓝 (v : ℝ)))
  (h4 : Tendsto (fun i => ∑ j, ∫ x, (x - 1) ^ 4 ∂μ i j) l (𝓝 0))

include hpos hμ hmean hvar h4

/-- The characteristic functions of the sums of the logarithms converge. -/
theorem tendsto_prod_integral_exp_mul_log (t : ℝ) :
    Tendsto (fun i => ∏ j, ∫ x, Complex.exp (t * Real.log x * Complex.I) ∂μ i j) l
      (𝓝 (Complex.exp (-((t ^ 2 + t * Complex.I) / 2 * v)))) := by
  obtain ⟨C, hC, h⟩ := exists_norm_integral_exp_mul_log_sub_le t
  set c : ℂ := (t ^ 2 + t * Complex.I) / 2
  let z : ∀ i, κ i → ℂ := fun i j => ∫ x, Complex.exp (t * Real.log x * Complex.I) ∂μ i j - 1
  have h0 : Tendsto (fun i => ‖∑ j, (z i j + c * (∫ x, (x - 1) ^ 2 ∂μ i j : ℝ))‖) l (𝓝 0) := by
    refine tendsto_zero_of_forall_le hC (fun i => norm_nonneg _) (fun i δ hδ => ?_) hvar h4
    refine (norm_sum_le_of_le _ fun j _ =>
      h (μ i j) (hpos i j) (hμ i j) (hmean i j) δ hδ).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  have hz : Tendsto (fun i => ∑ j, z i j) l (𝓝 (-(c * v))) := by
    have h1 := (tendsto_zero_iff_norm_tendsto_zero.2 h0).sub
      (((Complex.continuous_ofReal.tendsto _).comp hvar).const_mul c)
    rw [zero_sub] at h1
    refine h1.congr fun i => ?_
    simp [Finset.sum_add_distrib, Finset.mul_sum]
  have hz2 : Tendsto (fun i => ∑ j, ‖z i j‖ ^ 2) l (𝓝 0) := by
    have hb : Tendsto (fun i => 2 * (‖c‖ + C) ^ 2 * ((∑ j, ∫ x, (x - 1) ^ 4 ∂μ i j) +
        (∑ j, ∫ x, (x - 1) ^ 4 ∂μ i j) ^ 2)) l (𝓝 0) := by
      simpa using (h4.add (h4.pow 2)).const_mul (2 * (‖c‖ + C) ^ 2)
    refine squeeze_zero (fun i => by positivity) (fun i => ?_) hb
    have hm (j : κ i) : 0 ≤ ∫ x, (x - 1) ^ 4 ∂μ i j :=
      integral_nonneg fun x => Even.pow_nonneg (by decide) _
    have hle (j : κ i) : ‖z i j‖ ^ 2 ≤ 2 * (‖c‖ + C) ^ 2 * (∫ x, (x - 1) ^ 4 ∂μ i j +
        (∫ x, (x - 1) ^ 4 ∂μ i j) * ∑ j, ∫ x, (x - 1) ^ 4 ∂μ i j) := by
      have hv : 0 ≤ ∫ x, (x - 1) ^ 2 ∂μ i j := integral_nonneg fun x => sq_nonneg _
      have h1 := h (μ i j) (hpos i j) (hμ i j) (hmean i j) 1 one_pos
      have h2 := norm_sub_le (z i j + c * (∫ x, (x - 1) ^ 2 ∂μ i j : ℝ))
        (c * (∫ x, (x - 1) ^ 2 ∂μ i j : ℝ))
      rw [add_sub_cancel_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hv] at h2
      have h3 : ‖z i j‖ ≤ (‖c‖ + C) * (∫ x, (x - 1) ^ 2 ∂μ i j + ∫ x, (x - 1) ^ 4 ∂μ i j) := by
        have h5 := mul_nonneg (norm_nonneg c) (hm j)
        simp only [one_mul, inv_one] at h1
        linarith
      have h6 : (∫ x, (x - 1) ^ 4 ∂μ i j) ^ 2 ≤
          (∫ x, (x - 1) ^ 4 ∂μ i j) * ∑ j, ∫ x, (x - 1) ^ 4 ∂μ i j := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun j => ∫ x, (x - 1) ^ 4 ∂μ i j) (fun j _ => hm j)
            (Finset.mem_univ j)) (hm j)
      refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans ?_
      rw [mul_pow, mul_comm 2, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      refine (add_sq_le).trans ?_
      gcongr
      exact sq_integral_sq_le (hμ i j)
    refine (Finset.sum_le_sum fun j _ => hle j).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, sq (∑ j, _)]
  simpa [z] using Complex.tendsto_prod_one_add_exp hz hz2

/-- **The logarithm of a product of independent positive factors near one is asymptotically
Gaussian.** The factors have mean one, the sum of their variances tends to `v`, and the sum of their
fourth central moments tends to zero. The limit has mean `-v / 2` and variance `v`. -/
theorem tendstoInDistribution_sum_log_pi [l.IsCountablyGenerated] :
    TendstoInDistribution (fun _ x => ∑ j, Real.log (x j)) l (fun y : ℝ => y)
      (fun i => Measure.pi (μ i)) (gaussianReal (-(v / 2)) v) := by
  have hmeas (i : ι) : Measurable fun x : κ i → ℝ => ∑ j, Real.log (x j) :=
    Finset.measurable_sum _ fun j _ => Real.measurable_log.comp (measurable_pi_apply j)
  refine ⟨fun i => (hmeas i).aemeasurable, by fun_prop, tendsto_of_seq_tendsto fun u hu => ?_⟩
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
  have h := (tendsto_prod_integral_exp_mul_log μ hpos hμ hmean hvar h4 t).comp hu
  refine (h.congr fun k => ?_).trans (le_of_eq (congrArg 𝓝 ?_))
  · simp only [Function.comp_apply]
    rw [← integral_fintype_prod_eq_prod]
    refine Eq.trans ?_ (charFun_apply_real _).symm
    refine Eq.trans ?_ (integral_map (hmeas _).aemeasurable (by fun_prop)).symm
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [← Complex.exp_sum, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  · refine Eq.trans ?_ (congrArg (fun ν => charFun ν t) Measure.map_id.symm)
    rw [charFun_gaussianReal]
    congr 1
    push_cast
    ring

end ProbabilityTheory

end
