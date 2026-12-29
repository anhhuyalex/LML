/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.ForMathlib.Analysis.Calculus.QuadraticTaylor
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp
import LeanMachineLearning.ForMathlib.Probability.UniformOn
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.Algebra.Group.Units

/-!
# Sums of random signs with an exponential weight, compared with a Gaussian variable

Let `x k` be independent uniform signs and let `φ` have four bounded derivatives. Then
`𝔼 φ (y + ∑ k, x k a k) exp (∑ k, x k v k)` is equal to
`∏ k, cosh (v k) * 𝔼 φ (y + ∑ k, a k v k + √(∑ k, a k ^ 2) g)`, with a standard Gaussian `g`, up to
an error proportional to `∑ k, (a k ^ 4 + v k ^ 4)`. The first three moments of a sign and of a
standard Gaussian variable agree, hence there is no error of order three. For Gaussian variables in
the place of the signs the formula is the shift of a Gaussian vector and it has no error.

## Main results

* `ProbabilityTheory.abs_sub_taylor_three_le`: the Taylor expansion of order three.
* `ProbabilityTheory.abs_integral_pi_sign_mul_exp_sub_le`: the comparison.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Section 10.6, where the pattern
  entries at one site are replaced by Gaussian variables.
-/

public section

open MeasureTheory Set

namespace ProbabilityTheory

/-- **Taylor expansion of order three**, for a function whose fourth derivative is bounded by
`K`. -/
theorem abs_sub_taylor_three_le {φ : ℝ → ℝ} (hφ : ContDiff ℝ 4 φ) {K : ℝ}
    (hK : ∀ y, |iteratedDeriv 4 φ y| ≤ K) (y t : ℝ) :
    |φ (y + t) - (φ y + t * iteratedDeriv 1 φ y + t ^ 2 / 2 * iteratedDeriv 2 φ y +
      t ^ 3 / 6 * iteratedDeriv 3 φ y)| ≤ K / 24 * t ^ 4 := by
  have hd : ∀ i < 4, ∀ z, HasDerivAt (iteratedDeriv i φ) (iteratedDeriv (i + 1) φ z) z :=
    fun i hi z => by
      rw [iteratedDeriv_succ]
      exact ((hφ.differentiable_iteratedDeriv i (by exact_mod_cast hi)) z).hasDerivAt
  have h3 : ∀ s, |iteratedDeriv 3 φ s - iteratedDeriv 3 φ y| ≤ K * |s - y| := fun s => by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ)
      (fun z _ => (hd 3 (by norm_num) z).hasDerivWithinAt) (fun z _ => hK z) convex_univ
      (mem_univ y) (mem_univ s)
    simpa using this
  have h1 : ∀ s, |iteratedDeriv 1 φ s - iteratedDeriv 1 φ y - (s - y) * iteratedDeriv 2 φ y -
      (s - y) ^ 2 / 2 * iteratedDeriv 3 φ y| ≤ K / 6 * |s - y| ^ 3 := fun s => by
    simpa using norm_sub_sub_smul_sub_smul_le_of_norm_deriv_sub_le_mul_abs (x₀ := y) (x := s)
      (fun z _ => (hd 1 (by norm_num) z).hasDerivWithinAt)
      (fun z _ => (hd 2 (by norm_num) z).hasDerivWithinAt) (fun z _ => h3 z)
  have key := norm_sub_le_of_norm_deriv_le_mul_abs_pow (n := 3) (x₀ := y) (x := y + t) (C := K / 6)
    (f := fun s => φ s - (s - y) * iteratedDeriv 1 φ y - (s - y) ^ 2 / 2 * iteratedDeriv 2 φ y -
      (s - y) ^ 3 / 6 * iteratedDeriv 3 φ y)
    (f' := fun s => iteratedDeriv 1 φ s - iteratedDeriv 1 φ y - (s - y) * iteratedDeriv 2 φ y -
      (s - y) ^ 2 / 2 * iteratedDeriv 3 φ y) (fun s _ => ?_) fun s _ => h1 s
  · simp only [add_sub_cancel_left, sub_self, Real.norm_eq_abs] at key
    have h4 : |t| ^ (3 + 1) = t ^ 4 := (by decide : Even 4).pow_abs t
    rw [h4] at key
    convert key using 1
    · congr 1
      ring
    · push_cast
      ring
  · have hs := (hasDerivAt_id s).sub_const y
    have h0 := hd 0 (by norm_num) s
    rw [iteratedDeriv_zero] at h0
    refine (((h0.sub (hs.mul_const _)).sub (((hs.pow 2).div_const 2).mul_const _)).sub
      (((hs.pow 3).div_const 6).mul_const _)).hasDerivWithinAt.congr_deriv ?_
    simp only [id_eq, zero_add, one_mul, mul_one, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring

/-- `|v cosh v - sinh v| ≤ |v|³ cosh v`. -/
private theorem abs_mul_cosh_sub_sinh_le (v : ℝ) :
    |v * Real.cosh v - Real.sinh v| ≤ |v| ^ 3 * Real.cosh v := by
  have key := norm_sub_le_of_norm_deriv_le_mul_abs_pow (n := 2) (x₀ := 0) (x := v)
    (C := Real.cosh v) (f := fun s => s * Real.cosh s - Real.sinh s)
    (f' := fun s => s * Real.sinh s) (fun s _ => ?_) fun s hs => ?_
  · simp only [Real.norm_eq_abs, Real.sinh_zero, sub_zero, zero_mul] at key
    refine key.trans ?_
    have : 0 ≤ Real.cosh v * |v| ^ 3 := by positivity
    norm_num
    linarith
  · refine (((hasDerivAt_id s).mul (Real.hasDerivAt_cosh s)).sub
      (Real.hasDerivAt_sinh s)).hasDerivWithinAt.congr_deriv ?_
    simp
  · have hsv : |s| ≤ |v| := by simpa using abs_sub_left_of_mem_uIcc hs
    have h1 : |Real.sinh s| ≤ |s| * Real.cosh v := by
      have h2 := Real.abs_tanh_le_abs s
      rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos s),
        div_le_iff₀ (Real.cosh_pos s)] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.2 hsv) (abs_nonneg s))
    rw [Real.norm_eq_abs, abs_mul, sub_zero]
    calc |s| * |Real.sinh s| ≤ |s| * (|s| * Real.cosh v) := by gcongr
      _ = _ := by ring

/-- The mean of a polynomial of degree four in a standard Gaussian variable. -/
theorem integral_quartic_gaussianReal (c₀ c₁ c₂ c₃ c₄ : ℝ) :
    Integrable (fun g => c₀ + c₁ * g + c₂ * g ^ 2 + c₃ * g ^ 3 + c₄ * g ^ 4) (gaussianReal 0 1) ∧
      ∫ g, (c₀ + c₁ * g + c₂ * g ^ 2 + c₃ * g ^ 3 + c₄ * g ^ 4) ∂gaussianReal 0 1 =
        c₀ + c₂ + 3 * c₄ := by
  have hi : ∀ n : ℕ, Integrable (fun g : ℝ => g ^ n) (gaussianReal 0 1) := fun n => by
    refine ((memLp_id_gaussianReal' (μ := 0) (v := 1) n (by simp)).integrable_norm_pow'.mono'
      (by fun_prop) (.of_forall fun x => ?_))
    simp
  have h0 := integrable_const (μ := gaussianReal 0 1) c₀
  have h1 : Integrable (fun g : ℝ => c₁ * g) (gaussianReal 0 1) := by
    simpa using (hi 1).const_mul c₁
  have h2 := (hi 2).const_mul c₂
  have h3 := (hi 3).const_mul c₃
  have h4 := (hi 4).const_mul c₄
  have h01 : Integrable (fun g => c₀ + c₁ * g) (gaussianReal 0 1) := h0.add h1
  have h02 : Integrable (fun g => c₀ + c₁ * g + c₂ * g ^ 2) (gaussianReal 0 1) := h01.add h2
  have h03 : Integrable (fun g => c₀ + c₁ * g + c₂ * g ^ 2 + c₃ * g ^ 3) (gaussianReal 0 1) :=
    h02.add h3
  refine ⟨h03.add h4, ?_⟩
  have e3 : ∫ g : ℝ, g ^ 3 ∂gaussianReal 0 1 = 0 := by
    simpa using integral_pow_add_two_gaussianReal 1
  rw [integral_add h03 h4, integral_add h02 h3, integral_add h01 h2]
  rw [integral_add h0 h1, integral_const_mul, integral_const_mul]
  rw [integral_const_mul, integral_const_mul, integral_sq_gaussianReal_zero_one]
  rw [integral_pow_four_gaussianReal_zero_one, e3]
  simp
  ring

/-- The numerical estimate in `abs_sign_mul_exp_sub_le`: products of `|a|` and `|v|` of total degree
at least four are bounded by `a ^ 4 + v ^ 4`. -/
private theorem error_sum_le {a v R : ℝ} (hv : |v| ≤ R) :
    |a| * |v| ^ 3 + a ^ 2 * v ^ 2 / 2 + |a| ^ 3 * (|v| * (4 + v ^ 2)) / 6 +
        (a ^ 4 + a ^ 4 * (v ^ 4 + 6 * v ^ 2 + 3)) / 24 ≤
      (3 + R ^ 2 + R ^ 4) * (a ^ 4 + v ^ 4) := by
  have ha0 := abs_nonneg a
  have hv0 := abs_nonneg v
  rw [← sq_abs a, ← sq_abs v, ← (by decide : Even 4).pow_abs a, ← (by decide : Even 4).pow_abs v]
  generalize |a| = x at *
  generalize |v| = w at *
  have h2 : w ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hv0 hv 2
  have h4 : w ^ 4 ≤ R ^ 4 := pow_le_pow_left₀ hv0 hv 4
  have e1 : x * w ^ 3 ≤ x ^ 4 + w ^ 4 := by
    nlinarith [sq_nonneg (x ^ 2 - w ^ 2), sq_nonneg (x - w), mul_nonneg ha0 hv0,
      sq_nonneg (x * w - w ^ 2)]
  have e2 : x ^ 2 * w ^ 2 ≤ (x ^ 4 + w ^ 4) / 2 := by linarith [sq_nonneg (x ^ 2 - w ^ 2)]
  have e3 : x ^ 3 * w ≤ x ^ 4 + w ^ 4 := by
    nlinarith [sq_nonneg (x ^ 2 - w ^ 2), sq_nonneg (x * w - x ^ 2)]
  have hS : 0 ≤ x ^ 4 + w ^ 4 := by positivity
  have f1 : x ^ 3 * w * (4 + w ^ 2) ≤ (x ^ 4 + w ^ 4) * (4 + R ^ 2) :=
    mul_le_mul e3 (by linarith) (by positivity) hS
  have f2 : x ^ 4 * (w ^ 4 + 6 * w ^ 2 + 3) ≤ (x ^ 4 + w ^ 4) * (R ^ 4 + 6 * R ^ 2 + 3) :=
    mul_le_mul (by linarith [pow_nonneg hv0 4]) (by linarith) (by positivity) hS
  have f3 : 0 ≤ (x ^ 4 + w ^ 4) * R ^ 2 := by positivity
  have f4 : 0 ≤ (x ^ 4 + w ^ 4) * R ^ 4 := by positivity
  linarith [pow_nonneg hv0 4]

/-- The Gaussian mean in `abs_sign_mul_exp_sub_le`, expanded up to the order four. -/
private theorem abs_integral_gaussianReal_sub_taylor_le {φ : ℝ → ℝ} (hφ : ContDiff ℝ 4 φ) {K : ℝ}
    (hK : ∀ i ≤ 4, ∀ y, |iteratedDeriv i φ y| ≤ K) (a v y : ℝ) {p₀ p₁ p₂ p₃ : ℝ} (h₀ : φ y = p₀)
    (h₁ : iteratedDeriv 1 φ y = p₁) (h₂ : iteratedDeriv 2 φ y = p₂)
    (h₃ : iteratedDeriv 3 φ y = p₃) :
    |∫ g, φ (y + a * v + a * g) ∂gaussianReal 0 1 -
      (p₀ + a * v * p₁ + a ^ 2 * (1 + v ^ 2) / 2 * p₂ + a ^ 3 * (v ^ 3 + 3 * v) / 6 * p₃)| ≤
      K / 24 * (a ^ 4 * (v ^ 4 + 6 * v ^ 2 + 3)) := by
  have hT := abs_sub_taylor_three_le hφ (hK 4 le_rfl) y
  rw [h₀, h₁, h₂, h₃] at hT
  obtain ⟨i1, j1⟩ := integral_quartic_gaussianReal
    (p₀ + a * v * p₁ + (a * v) ^ 2 / 2 * p₂ + (a * v) ^ 3 / 6 * p₃)
    (a * p₁ + a ^ 2 * v * p₂ + a ^ 3 * v ^ 2 / 2 * p₃) (a ^ 2 / 2 * p₂ + a ^ 3 * v / 2 * p₃)
    (a ^ 3 / 6 * p₃) 0
  obtain ⟨i2, j2⟩ := integral_quartic_gaussianReal (K / 24 * (a * v) ^ 4)
    (K / 24 * (4 * a ^ 4 * v ^ 3)) (K / 24 * (6 * a ^ 4 * v ^ 2)) (K / 24 * (4 * a ^ 4 * v))
    (K / 24 * a ^ 4)
  have i3 : Integrable (fun g => φ (y + a * v + a * g)) (gaussianReal 0 1) :=
    .of_bound (hφ.continuous.comp (by fun_prop)).aestronglyMeasurable K
      (.of_forall fun g => by simpa using hK 0 (by norm_num) (y + a * v + a * g))
  have e1 : p₀ + a * v * p₁ + a ^ 2 * (1 + v ^ 2) / 2 * p₂ + a ^ 3 * (v ^ 3 + 3 * v) / 6 * p₃ =
      p₀ + a * v * p₁ + (a * v) ^ 2 / 2 * p₂ + (a * v) ^ 3 / 6 * p₃ +
        (a ^ 2 / 2 * p₂ + a ^ 3 * v / 2 * p₃) + 3 * 0 := by ring
  rw [e1, ← j1, ← integral_sub i3 i1]
  have j3 : K / 24 * (a * v) ^ 4 + K / 24 * (6 * a ^ 4 * v ^ 2) + 3 * (K / 24 * a ^ 4) =
      K / 24 * (a ^ 4 * (v ^ 4 + 6 * v ^ 2 + 3)) := by ring
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le i2 (.of_forall fun g => ?_)).trans_eq (j2.trans j3)
  have := hT (a * v + a * g)
  rw [← add_assoc] at this
  rw [Real.norm_eq_abs]
  refine (le_of_eq ?_).trans (this.trans_eq (by ring))
  congr 1
  ring

/-- The difference of the expansions of the two sides in `abs_sign_mul_exp_sub_le`. -/
private theorem abs_cosh_sinh_taylor_sub_le (a v : ℝ) {K p₀ p₁ p₂ p₃ : ℝ} (hp₁ : |p₁| ≤ K)
    (hp₂ : |p₂| ≤ K) (hp₃ : |p₃| ≤ K) :
    |(Real.cosh v * (p₀ + a ^ 2 / 2 * p₂) + Real.sinh v * (a * p₁ + a ^ 3 / 6 * p₃)) -
      Real.cosh v * (p₀ + a * v * p₁ + a ^ 2 * (1 + v ^ 2) / 2 * p₂ +
        a ^ 3 * (v ^ 3 + 3 * v) / 6 * p₃)| ≤ Real.cosh v * (K * (|a| * |v| ^ 3 +
          a ^ 2 * v ^ 2 / 2 + |a| ^ 3 * (|v| * (4 + v ^ 2)) / 6)) := by
  have hc : 0 < Real.cosh v := Real.cosh_pos v
  have hK0 : 0 ≤ K := (abs_nonneg _).trans hp₁
  have hsh : |Real.sinh v| ≤ |v| * Real.cosh v := by
    have h := Real.abs_tanh_le_abs v
    rwa [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos hc, div_le_iff₀ hc] at h
  have g1 : |a * p₁ * (v * Real.cosh v - Real.sinh v)| ≤
      |a| * K * (|v| ^ 3 * Real.cosh v) := by
    rw [abs_mul, abs_mul]
    gcongr
    exact abs_mul_cosh_sub_sinh_le v
  have g2 : |a ^ 2 * v ^ 2 / 2 * Real.cosh v * p₂| ≤ a ^ 2 * v ^ 2 / 2 * Real.cosh v * K := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    gcongr
  have g3 : |a ^ 3 / 6 * p₃ * (Real.sinh v - Real.cosh v * (v ^ 3 + 3 * v))| ≤
      |a| ^ 3 / 6 * K * (|v| * (4 + v ^ 2) * Real.cosh v) := by
    rw [abs_mul, abs_mul, abs_div]
    rw [abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    gcongr
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos hc, show v ^ 3 + 3 * v = v * (v ^ 2 + 3) by ring]
    rw [abs_mul, abs_of_pos (by positivity : 0 < v ^ 2 + 3)]
    linarith
  have h1 := abs_le.1 g1
  have h2 := abs_le.1 g2
  have h3 := abs_le.1 g3
  exact abs_le.2 ⟨by linarith [h1.2, h2.2, h3.1], by linarith [h1.1, h2.1, h3.2]⟩

/-- **One random sign with an exponential weight.** For `φ` with derivatives bounded by `K` up to
the order four and `|v| ≤ R`, the mean of `φ (y + x a) exp (x v)` over a uniform sign `x` is
`cosh v * 𝔼 φ (y + a v + a g)` for a standard Gaussian `g`, up to an error of order four. -/
private theorem abs_sign_mul_exp_sub_le {φ : ℝ → ℝ} (hφ : ContDiff ℝ 4 φ) {K : ℝ}
    (hK : ∀ i ≤ 4, ∀ y, |iteratedDeriv i φ y| ≤ K) {a v R : ℝ} (hv : |v| ≤ R) (y : ℝ) :
    |(Real.exp v * φ (y + a) + Real.exp (-v) * φ (y - a)) / 2 -
        Real.cosh v * ∫ g, φ (y + a * v + a * g) ∂gaussianReal 0 1| ≤
      Real.cosh v * (K * (3 + R ^ 2 + R ^ 4) * (a ^ 4 + v ^ 4)) := by
  set p₀ := φ y
  set p₁ := iteratedDeriv 1 φ y
  set p₂ := iteratedDeriv 2 φ y
  set p₃ := iteratedDeriv 3 φ y
  have hT := abs_sub_taylor_three_le hφ (hK 4 le_rfl) y
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 4 le_rfl 0)
  have hc : 0 < Real.cosh v := Real.cosh_pos v
  -- the sign
  have h1 : |(Real.exp v * φ (y + a) + Real.exp (-v) * φ (y - a)) / 2 -
      (Real.cosh v * (p₀ + a ^ 2 / 2 * p₂) + Real.sinh v * (a * p₁ + a ^ 3 / 6 * p₃))| ≤
      Real.cosh v * (K / 24 * a ^ 4) := by
    have e1 := hT a
    have e2 := hT (-a)
    rw [← sub_eq_add_neg, (by decide : Even 4).neg_pow] at e2
    rw [Real.cosh_eq, Real.sinh_eq]
    have h0 := (Real.exp_pos v).le
    have h0' := (Real.exp_pos (-v)).le
    have e3 := abs_le.1 e1
    have e4 := abs_le.1 e2
    have f1 := mul_le_mul_of_nonneg_left e3.1 h0
    have f2 := mul_le_mul_of_nonneg_left e3.2 h0
    have f3 := mul_le_mul_of_nonneg_left e4.1 h0'
    have f4 := mul_le_mul_of_nonneg_left e4.2 h0'
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h2 := abs_integral_gaussianReal_sub_taylor_le hφ hK a v y (p₀ := p₀) (p₁ := p₁) (p₂ := p₂)
    (p₃ := p₃) rfl rfl rfl rfl
  have h3 := abs_cosh_sinh_taylor_sub_le a v (p₀ := p₀) (hK 1 (by norm_num) y)
    (hK 2 (by norm_num) y) (hK 3 (by norm_num) y)
  have h4 := (abs_mul (Real.cosh v) _).trans_le
    (mul_le_mul (abs_of_pos hc).le h2 (abs_nonneg _) hc.le)
  rw [mul_sub, abs_sub_comm] at h4
  refine ((abs_sub_le _ _ _).trans
    (add_le_add h1 ((abs_sub_le _ _ _).trans (add_le_add h3 h4)))).trans ?_
  have h5 := mul_le_mul_of_nonneg_left (error_sum_le (a := a) hv) (mul_nonneg hc.le hK0)
  refine (le_of_eq ?_).trans (h5.trans_eq ?_) <;> ring

/-- The mean over `Option κ` in `abs_integral_pi_sign_mul_exp_sub_le`, with the new sign written
out. -/
private theorem integral_pi_option_sign_mul_exp_eq {κ : Type*} [Fintype κ] (φ : ℝ → ℝ)
    (a v : Option κ → ℝ) (y : ℝ) :
    ∫ x, φ (y + ∑ k, ((x k : ℤ) : ℝ) * a k) * Real.exp (∑ k, ((x k : ℤ) : ℝ) * v k)
      ∂(Measure.pi fun _ : Option κ => uniformOn (univ : Set ℤˣ)) =
      (Real.exp (v none) * (∫ x, φ (y + a none + ∑ k, ((x k : ℤ) : ℝ) * a (some k)) *
          Real.exp (∑ k, ((x k : ℤ) : ℝ) * v (some k))
          ∂(Measure.pi fun _ : κ => uniformOn (univ : Set ℤˣ))) +
        Real.exp (-v none) * ∫ x, φ (y - a none + ∑ k, ((x k : ℤ) : ℝ) * a (some k)) *
          Real.exp (∑ k, ((x k : ℤ) : ℝ) * v (some k))
          ∂(Measure.pi fun _ : κ => uniformOn (univ : Set ℤˣ))) / 2 := by
  simp only [Fintype.sum_option]
  rw [integral_pi_option (uniformOn (univ : Set ℤˣ)) fun (σ : κ → ℤˣ) (ε : ℤˣ) =>
    φ (y + (((ε : ℤ) : ℝ) * a none + ∑ k, ((σ k : ℤ) : ℝ) * a (some k))) *
      Real.exp (((ε : ℤ) : ℝ) * v none + ∑ k, ((σ k : ℤ) : ℝ) * v (some k))]
  simp only [integral_units_uniformOn_eq]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add .of_finite .of_finite, ← integral_div]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp [Real.exp_add, ← add_assoc, ← sub_eq_add_neg]
  ring

/-- Two approximations are combined with the weights `p / 2` and `q / 2` of total mass `c`. -/
private theorem abs_half_add_sub_mul_le {p q w c I₁ I₂ J₁ J₂ G ε₁ ε₂ : ℝ} (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hw : 0 ≤ w) (hc : c = (p + q) / 2) (h₁ : |I₁ - w * J₁| ≤ w * ε₁)
    (h₂ : |I₂ - w * J₂| ≤ w * ε₁) (h : |(p * J₁ + q * J₂) / 2 - c * G| ≤ c * ε₂) :
    |(p * I₁ + q * I₂) / 2 - c * w * G| ≤ c * w * (ε₂ + ε₁) := by
  subst hc
  rw [abs_le] at *
  constructor <;> linarith [mul_le_mul_of_nonneg_left h₁.1 hp, mul_le_mul_of_nonneg_left h₁.2 hp,
    mul_le_mul_of_nonneg_left h₂.1 hq, mul_le_mul_of_nonneg_left h₂.2 hq,
    mul_le_mul_of_nonneg_left h.1 hw, mul_le_mul_of_nonneg_left h.2 hw]

/-- The step of the induction in `abs_integral_pi_sign_mul_exp_sub_le`: one more sign. -/
private theorem abs_integral_pi_option_sign_mul_exp_sub_le {κ : Type*} [Fintype κ] {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 4 φ) {K : ℝ} (hK : ∀ i ≤ 4, ∀ y, |iteratedDeriv i φ y| ≤ K)
    {a v : Option κ → ℝ} {R : ℝ} (hv : ∀ k, |v k| ≤ R)
    (ih : ∀ y : ℝ, |∫ x, φ (y + ∑ k, ((x k : ℤ) : ℝ) * a (some k)) *
          Real.exp (∑ k, ((x k : ℤ) : ℝ) * v (some k))
          ∂(Measure.pi fun _ : κ => uniformOn (univ : Set ℤˣ)) -
        (∏ k, Real.cosh (v (some k))) * ∫ g, φ (y + ∑ k, a (some k) * v (some k) +
          √(∑ k, a (some k) ^ 2) * g) ∂gaussianReal 0 1| ≤
      (∏ k, Real.cosh (v (some k))) *
        (K * (3 + R ^ 2 + R ^ 4) * ∑ k, (a (some k) ^ 4 + v (some k) ^ 4))) (y : ℝ) :
    |∫ x, φ (y + ∑ k, ((x k : ℤ) : ℝ) * a k) * Real.exp (∑ k, ((x k : ℤ) : ℝ) * v k)
          ∂(Measure.pi fun _ : Option κ => uniformOn (univ : Set ℤˣ)) -
        (∏ k, Real.cosh (v k)) *
          ∫ g, φ (y + ∑ k, a k * v k + √(∑ k, a k ^ 2) * g) ∂gaussianReal 0 1| ≤
      (∏ k, Real.cosh (v k)) * (K * (3 + R ^ 2 + R ^ 4) * ∑ k, (a k ^ 4 + v k ^ 4)) := by
  set w := ∏ k, Real.cosh (v (some k))
  have hw : 0 < w := Finset.prod_pos fun k _ => Real.cosh_pos _
  have hc := Real.cosh_pos (v none)
  let I : ℝ → ℝ := fun y => ∫ x, φ (y + ∑ k, ((x k : ℤ) : ℝ) * a (some k)) *
    Real.exp (∑ k, ((x k : ℤ) : ℝ) * v (some k))
    ∂(Measure.pi fun _ : κ => uniformOn (univ : Set ℤˣ))
  let J : ℝ → ℝ := fun y => ∫ g, φ (y + ∑ k, a (some k) * v (some k) +
    √(∑ k, a (some k) ^ 2) * g) ∂gaussianReal 0 1
  have hφi : ∀ f : ℝ → ℝ, Continuous f → Integrable (fun g => φ (f g)) (gaussianReal 0 1) :=
    fun f hf => .of_bound (hφ.continuous.comp hf).aestronglyMeasurable K
      (.of_forall fun g => by simpa using hK 0 (by norm_num) (f g))
  have e1 : ∫ x, φ (y + ∑ k, ((x k : ℤ) : ℝ) * a k) * Real.exp (∑ k, ((x k : ℤ) : ℝ) * v k)
      ∂(Measure.pi fun _ : Option κ => uniformOn (univ : Set ℤˣ)) =
      (Real.exp (v none) * I (y + a none) + Real.exp (-v none) * I (y - a none)) / 2 :=
    integral_pi_option_sign_mul_exp_eq φ a v y
  -- the two independent Gaussian variables
  obtain ⟨i2, e2⟩ := integrable_and_integral_comp_add_mul_prod_gaussianReal
    hφ.continuous.measurable (x := y + ∑ k, a k * v k) (a := √(∑ k, a (some k) ^ 2))
    (b := a none) (c := √(∑ k, a k ^ 2)) (by
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Fintype.sum_option, add_comm])
    (hφi _ (by fun_prop))
  have h2 : |(Real.exp (v none) * J (y + a none) + Real.exp (-v none) * J (y - a none)) / 2 -
      Real.cosh (v none) * ∫ g, φ (y + ∑ k, a k * v k + √(∑ k, a k ^ 2) * g) ∂gaussianReal 0 1| ≤
      Real.cosh (v none) * (K * (3 + R ^ 2 + R ^ 4) * (a none ^ 4 + v none ^ 4)) := by
    have i3 := hφi (fun g => y + a none + ∑ k, a (some k) * v (some k) +
      √(∑ k, a (some k) ^ 2) * g) (by fun_prop)
    have i4 := hφi (fun g => y - a none + ∑ k, a (some k) * v (some k) +
      √(∑ k, a (some k) ^ 2) * g) (by fun_prop)
    simp only [J]
    have i5 := i2.integral_prod_left
    have e3 := integral_sub (((i3.const_mul (Real.exp (v none))).add
      (i4.const_mul (Real.exp (-v none)))).div_const 2) (i5.const_mul (Real.cosh (v none)))
    simp only [Pi.add_apply] at e3
    rw [integral_div, integral_add (i3.const_mul _) (i4.const_mul _), integral_const_mul] at e3
    rw [integral_const_mul, integral_const_mul] at e3
    rw [← e2, ← e3, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_ae_norm_le (.of_forall fun g => ?_))
    have h := abs_sign_mul_exp_sub_le hφ hK (a := a none) (hv none)
      (y + ∑ k, a (some k) * v (some k) + √(∑ k, a (some k) ^ 2) * g)
    rw [Real.norm_eq_abs, Fintype.sum_option]
    convert h using 6 <;> ring_nf
  set S := ∑ k, (a (some k) ^ 4 + v (some k) ^ 4)
  have hw' : ∏ k, Real.cosh (v k) = Real.cosh (v none) * w := Fintype.prod_option _
  have hS : ∑ k, (a k ^ 4 + v k ^ 4) = a none ^ 4 + v none ^ 4 + S := Fintype.sum_option _
  rw [e1, hw', hS]
  refine (abs_half_add_sub_mul_le (Real.exp_pos _).le (Real.exp_pos _).le hw.le (Real.cosh_eq _)
    (ih (y + a none)) (ih (y - a none)) h2).trans_eq ?_
  rw [← mul_add]

/-- **Sums of random signs with an exponential weight.** Let `φ` have derivatives bounded by `K` up
to the order four, and let `|v k| ≤ R`. For independent uniform signs `x k` and a standard Gaussian
variable `g`, the mean of `φ (y + ∑ k, x k a k) exp (∑ k, x k v k)` is equal to
`∏ k, cosh (v k) * 𝔼 φ (y + ∑ k, a k v k + √(∑ k, a k ^ 2) g)`, up to the relative error
`K (3 + R² + R⁴) ∑ k, (a k ^ 4 + v k ^ 4)`. -/
theorem abs_integral_pi_sign_mul_exp_sub_le {κ : Type*} [Fintype κ] {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 4 φ) {K : ℝ} (hK : ∀ i ≤ 4, ∀ y, |iteratedDeriv i φ y| ≤ K)
    {a v : κ → ℝ} {R : ℝ} (hv : ∀ k, |v k| ≤ R) (y : ℝ) :
    |∫ x, φ (y + ∑ k, ((x k : ℤ) : ℝ) * a k) * Real.exp (∑ k, ((x k : ℤ) : ℝ) * v k)
          ∂(Measure.pi fun _ : κ => uniformOn (univ : Set ℤˣ)) -
        (∏ k, Real.cosh (v k)) *
          ∫ g, φ (y + ∑ k, a k * v k + √(∑ k, a k ^ 2) * g) ∂gaussianReal 0 1| ≤
      (∏ k, Real.cosh (v k)) * (K * (3 + R ^ 2 + R ^ 4) * ∑ k, (a k ^ 4 + v k ^ 4)) := by
  revert a v y
  refine Fintype.induction_empty_option (P := fun κ _ => ∀ {a v : κ → ℝ}, (∀ k, |v k| ≤ R) →
    ∀ y, |∫ x, φ (y + ∑ k, ((x k : ℤ) : ℝ) * a k) * Real.exp (∑ k, ((x k : ℤ) : ℝ) * v k)
          ∂(Measure.pi fun _ : κ => uniformOn (univ : Set ℤˣ)) -
        (∏ k, Real.cosh (v k)) *
          ∫ g, φ (y + ∑ k, a k * v k + √(∑ k, a k ^ 2) * g) ∂gaussianReal 0 1| ≤
      (∏ k, Real.cosh (v k)) * (K * (3 + R ^ 2 + R ^ 4) * ∑ k, (a k ^ 4 + v k ^ 4)))
    ?_ ?_ ?_ κ
  · intro α β _ e ih a v hv y
    let _ := Fintype.ofEquiv β e.symm
    have h := ih (a := a ∘ e) (v := v ∘ e) (fun k => hv _) y
    simp only [Function.comp_apply, Equiv.sum_comp e fun k => a k * v k,
      Equiv.sum_comp e fun k => a k ^ 2, Equiv.sum_comp e fun k => a k ^ 4 + v k ^ 4,
      Equiv.prod_comp e fun k => Real.cosh (v k)] at h
    rw [← (measurePreserving_comp_equiv_symm (uniformOn (univ : Set ℤˣ)) e).integral_comp
      (MeasurableEquiv.arrowCongr' e (MeasurableEquiv.refl ℤˣ)).measurableEmbedding]
    refine (le_of_eq ?_).trans h
    congr 3
    ext x
    rw [← Equiv.sum_comp e, ← Equiv.sum_comp e]
    simp
  · intro a v _ y
    simp
  · intro α _ ih a v hv y
    exact abs_integral_pi_option_sign_mul_exp_sub_le hφ hK hv (ih fun k => hv _) y

end ProbabilityTheory
