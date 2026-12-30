/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhPolynomial
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.GaussianShiftVarianceTaylor
import LeanMachineLearning.ForMathlib.Probability.Moments.SignSum.SignFieldExponential
import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FiniteHyperbolic
import LeanMachineLearning.ForMathlib.Probability.Moments.SignSum.SignSumGaussianComparison

/-!
# The magnetization of one spin in a random sign field

Let `γ` be a probability measure, let `W` be a real function and `Z` a vector-valued function with
coordinates `k ∈ κ`, and let `x` be a vector of independent uniform signs which is independent of
`γ`. The ratio
`m(x) = ∫ sinh (W + ∑ k, x k Z k) dγ / ∫ cosh (W + ∑ k, x k Z k) dγ`
is the magnetization of a spin which is added to a system with Gibbs measure `γ` and which feels the
field `W + ∑ k, x k Z k` (the cavity method). We prove that for `j = 1, 2`
`𝔼 m(x) ^ j = 𝔼 tanh (∫ W + √(∑ k, (∫ Z k) ^ 2) g) ^ j + O(S)`, with a standard Gaussian `g`, where
`S` is the sum of the mean square fluctuations under `γ` of `W`, of `∑ k, Z k ^ 2` and of the
overlap `∑ k, Z k Z' k` of two replicas, and of the mean of `∑ k, Z k ^ 4`. The constant does not
depend on the number of coordinates.

The error is a sum of *squares*: the terms of first order have mean zero. This is why the
magnetization of a spin satisfies the replica-symmetric equations with an error of the order of the
variance of the overlaps, and not of their standard deviation.

## Main results

* `ProbabilityTheory.exists_const_abs_integral_pi_sign_pow_sub_integral_pow_tanh_le`: the
  magnetization.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Sections 10.5 and 10.6. The book
  uses a smart path between the system with `N` and `N - 1` spins; here the ratio is expanded at the
  mean of the field.
-/

public section

open MeasureTheory Set

namespace ProbabilityTheory

variable {κ : Type*} [Fintype κ]

variable {𝓧 : Type*} [MeasurableSpace 𝓧] {γ : Measure 𝓧} [IsProbabilityMeasure γ] {A : 𝓧 → ℝ}
  {V : 𝓧 → κ → ℝ} {R : ℝ}

/-- The estimates of `abs_ratio_sub_le` in terms of a number `δ` that bounds the distance of the
weights to `1`. -/
private theorem abs_ratio_sub_le_of_abs_add_abs_le {t p q m δ : ℝ} (ht : |t| ≤ 1)
    (hm : m * ((1 + t) * p + (1 - t) * q) = (1 + t) * p - (1 - t) * q) (hm1 : |m| ≤ 1)
    (hδ : |p - 1| + |q - 1| ≤ δ) (hsd : |(1 - t ^ 2) * (p - q)| ≤ δ) :
    |m - t - (1 - t ^ 2) * (p - q) / 2| ≤ 9 * δ ^ 2 ∧ (m - t) ^ 2 ≤ 16 * δ ^ 2 := by
  have ht' := abs_le.1 ht
  have hm' := abs_le.1 hm1
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hsd
  have hsd' := abs_le.1 hsd
  rcases le_or_gt δ (1 / 2) with hc | hc
  · set D := (1 + t) * p + (1 - t) * q with hD
    have hD2 : |D - 2| ≤ 2 * δ := by
      have h3 : D - 2 = (1 + t) * (p - 1) + (1 - t) * (q - 1) := by rw [hD]; ring
      rw [h3]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 + t),
        abs_of_nonneg (by linarith : 0 ≤ 1 - t)]
      calc _ ≤ 2 * |p - 1| + 2 * |q - 1| := by gcongr <;> linarith
        _ ≤ _ := by linarith
    have hD1 : 1 ≤ D := by linarith [(abs_le.1 hD2).1]
    have hD0 : 0 < D := by linarith
    have e1 : (m - t) * D = (1 - t ^ 2) * (p - q) := by rw [sub_mul, hm, hD]; ring
    have e2 : |m - t| ≤ δ := by
      have h4 : |m - t| * D ≤ δ := by
        rw [← abs_of_pos hD0, ← abs_mul, e1]
        exact hsd
      exact (le_mul_of_one_le_right (abs_nonneg _) hD1).trans h4
    constructor
    · have e3 : m - t - (1 - t ^ 2) * (p - q) / 2 = (m - t) * (2 - D) / 2 := by
        rw [← e1]; ring
      rw [e3, abs_div, abs_mul]
      rw [abs_two, abs_sub_comm 2 D]
      calc _ ≤ δ * (2 * δ) / 2 := by gcongr
        _ ≤ _ := by linarith [sq_nonneg δ]
    · have := sq_le_sq' (by linarith [(abs_le.1 e2).1]) (abs_le.1 e2).2
      linarith [sq_nonneg δ]
  · have h5 : δ ≤ 2 * δ ^ 2 := by linarith [mul_nonneg hδ0 (sub_nonneg.2 hc.le)]
    constructor
    · exact abs_le.2 ⟨by linarith, by linarith⟩
    · have := sq_le_sq' (by linarith : -2 ≤ m - t) (by linarith)
      linarith

/-- **A ratio of two weights close to `1`.** If `t ∈ [-1, 1]` and `p, q` are close to `1`, then
`m = ((1 + t) p - (1 - t) q) / ((1 + t) p + (1 - t) q)` is close to `t + (1 - t²) (p - q) / 2`, and
`m²` is close to `t² + t (1 - t²) (p - q)`, up to second-order errors. -/
private theorem abs_ratio_sub_le {t p q m : ℝ} (ht : |t| ≤ 1)
    (hm : m * ((1 + t) * p + (1 - t) * q) = (1 + t) * p - (1 - t) * q) (hm1 : |m| ≤ 1) :
    |m - t - (1 - t ^ 2) * (p - q) / 2| ≤ 18 * ((p - 1) ^ 2 + (q - 1) ^ 2) ∧
      |m ^ 2 - t ^ 2 - 2 * t * (1 - t ^ 2) * (p - q) / 2| ≤ 68 * ((p - 1) ^ 2 + (q - 1) ^ 2) := by
  set δ := |p - 1| + |q - 1| with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδ2 : δ ^ 2 ≤ 2 * ((p - 1) ^ 2 + (q - 1) ^ 2) := by
    rw [hδ, ← sq_abs (p - 1), ← sq_abs (q - 1)]
    linarith [sq_nonneg (|p - 1| - |q - 1|)]
  have hs0 : 0 ≤ 1 - t ^ 2 := sub_nonneg.2 ((sq_le_one_iff_abs_le_one t).2 ht)
  have hs1 : 1 - t ^ 2 ≤ 1 := by linarith [sq_nonneg t]
  have hd : |p - q| ≤ δ := by
    have h := abs_sub (p - 1) (q - 1)
    rwa [sub_sub_sub_cancel_right] at h
  have hsd : |(1 - t ^ 2) * (p - q)| ≤ δ := by
    rw [abs_mul, abs_of_nonneg hs0]
    calc _ ≤ 1 * δ := by gcongr
      _ = δ := one_mul δ
  have h := abs_ratio_sub_le_of_abs_add_abs_le ht hm hm1 hδ.ge hsd
  refine ⟨by linarith [h.1], ?_⟩
  have h1 : |2 * t * (m - t - (1 - t ^ 2) * (p - q) / 2)| ≤ 2 * (9 * δ ^ 2) := by
    rw [abs_mul, abs_mul, abs_two]
    calc _ ≤ 2 * 1 * (9 * δ ^ 2) := by gcongr; exact h.1
      _ = _ := by ring
  have h2 : m ^ 2 - t ^ 2 - 2 * t * (1 - t ^ 2) * (p - q) / 2 =
      2 * t * (m - t - (1 - t ^ 2) * (p - q) / 2) + (m - t) ^ 2 := by ring
  rw [h2]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (sq_nonneg (m - t))]
  linarith [h.2]

/-- The mean of the hyperbolic tangent of a field, written with the two exponential weights. -/
private theorem ratio_mul_weight_eq {H : 𝓧 → ℝ} {Y c : ℝ}
    (hp : Integrable (fun ω => Real.exp (H ω - c)) γ)
    (hq : Integrable (fun ω => Real.exp (-H ω - c)) γ) :
    (∫ ω, Real.sinh (Y + H ω) ∂γ) / (∫ ω, Real.cosh (Y + H ω) ∂γ) *
        ((1 + Real.tanh Y) * ∫ ω, Real.exp (H ω - c) ∂γ +
          (1 - Real.tanh Y) * ∫ ω, Real.exp (-H ω - c) ∂γ) =
      (1 + Real.tanh Y) * ∫ ω, Real.exp (H ω - c) ∂γ -
        (1 - Real.tanh Y) * ∫ ω, Real.exp (-H ω - c) ∂γ := by
  set p := ∫ ω, Real.exp (H ω - c) ∂γ with hpdef
  set q := ∫ ω, Real.exp (-H ω - c) ∂γ with hqdef
  have hch := Real.cosh_pos Y
  have h1 : 1 + Real.tanh Y = Real.exp Y / Real.cosh Y := by
    rw [Real.tanh_eq_sinh_div_cosh, ← Real.cosh_add_sinh]
    field_simp
  have h2 : 1 - Real.tanh Y = Real.exp (-Y) / Real.cosh Y := by
    rw [Real.tanh_eq_sinh_div_cosh, ← Real.cosh_sub_sinh]
    field_simp
  have h3 (ω : 𝓧) : Real.sinh (Y + H ω) = Real.exp Y * Real.exp c / 2 * Real.exp (H ω - c) -
      Real.exp (-Y) * Real.exp c / 2 * Real.exp (-H ω - c) := by
    rw [Real.sinh_eq, Real.exp_sub, Real.exp_sub]
    rw [Real.exp_add, neg_add, Real.exp_add]
    field_simp
  have h4 (ω : 𝓧) : Real.cosh (Y + H ω) = Real.exp Y * Real.exp c / 2 * Real.exp (H ω - c) +
      Real.exp (-Y) * Real.exp c / 2 * Real.exp (-H ω - c) := by
    rw [Real.cosh_eq, Real.exp_sub, Real.exp_sub]
    rw [Real.exp_add, neg_add, Real.exp_add]
    field_simp
  have h5 : 0 < p := integral_exp_pos hp
  have h6 : 0 < q := integral_exp_pos hq
  simp_rw [h3, h4]
  rw [integral_sub (hp.const_mul _) (hq.const_mul _), integral_add (hp.const_mul _)
    (hq.const_mul _), integral_const_mul, integral_const_mul]
  rw [h1, h2, ← hpdef, ← hqdef]
  have h7 : 0 < Real.exp Y * p + Real.exp (-Y) * q := by positivity
  field_simp

/-- The mean of a first-order expansion whose two linear terms have the same approximate mean. -/
private theorem abs_integral_sub_integral_le_of_forall_abs_sub_le {X : Type*} [MeasurableSpace X]
    [Finite X] [MeasurableSingletonClass X] {ν : Measure X} [IsFiniteMeasure ν]
    {u v w p q : X → ℝ} {C : ℝ} (h : ∀ x, |u x - v x - w x * (p x - q x) / 2| ≤
      C * ((p x - 1) ^ 2 + (q x - 1) ^ 2)) (Φ : ℝ) :
    |∫ x, u x ∂ν - ∫ x, v x ∂ν| ≤ C * (∫ x, (p x - 1) ^ 2 ∂ν + ∫ x, (q x - 1) ^ 2 ∂ν) +
      (|∫ x, w x * p x ∂ν - Φ| + |∫ x, w x * q x ∂ν - Φ|) / 2 := by
  have h1 := norm_integral_le_of_norm_le (μ := ν)
    (f := fun x => u x - v x - w x * (p x - q x) / 2) .of_finite (.of_forall h)
  have h2 (x : X) : u x - v x - w x * (p x - q x) / 2 =
      u x - v x - (w x * p x - w x * q x) / 2 := by ring
  simp_rw [h2] at h1
  rw [integral_sub .of_finite .of_finite, integral_sub .of_finite .of_finite, integral_div] at h1
  rw [integral_sub .of_finite .of_finite, integral_const_mul,
    integral_add .of_finite .of_finite, Real.norm_eq_abs] at h1
  have h3 := abs_le.1 h1
  have h4 := abs_le.1 (le_refl |∫ x, w x * p x ∂ν - Φ|)
  have h5 := abs_le.1 (le_refl |∫ x, w x * q x ∂ν - Φ|)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The errors of `abs_integral_pi_sign_mul_integral_exp_sub_le` and
`integral_pi_sign_sq_integral_exp_sub_one_le` are at most a common quantity. -/
private theorem integral_sq_add_quartic_le (hA : AEMeasurable A γ) (hV : AEMeasurable V γ)
    (hAR : ∀ ω, |A ω| ≤ R) (hVR : ∀ ω, ∑ k, V ω k ^ 2 ≤ R ^ 2) (b : κ → ℝ) (c : ℝ) {T : 𝓧 → ℝ}
    (hT : T = fun ω => A ω ^ 2 + (∑ k, V ω k ^ 2 - c) ^ 2 + (∑ k, b k * V ω k) ^ 2 +
      ∑ k, (b k ^ 4 + V ω k ^ 4)) {s : 𝓧 → ℝ} (hs : ∀ ω, s ω ^ 2 = A ω ^ 2) :
    ∫ ω, ((s ω + (∑ k, V ω k ^ 2 - c) / 2) ^ 2 + (∑ k, b k * V ω k) ^ 2 +
        ∑ k, (b k ^ 4 + V ω k ^ 4)) ∂γ ≤ 2 * ∫ ω, T ω ∂γ ∧
      ∫ ω, ((s ω + (∑ k, V ω k ^ 2 - c) / 2) ^ 2 + ∑ k, V ω k ^ 4) ∂γ ≤ 2 * ∫ ω, T ω ∂γ ∧
        ∑ k, b k ^ 4 ≤ ∫ ω, T ω ∂γ := by
  have hTi : Integrable T γ := by
    rw [hT]
    exact integrable_comp_of_forall_field_le hA hV hAR hVR (f := fun p => p.1 ^ 2 +
        (∑ k, p.2 k ^ 2 - c) ^ 2 +
      (∑ k, b k * p.2 k) ^ 2 + ∑ k, (b k ^ 4 + p.2 k ^ 4)) (by fun_prop)
  refine ⟨?_, ?_, ?_⟩
  · rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun ω => by positivity) (hTi.const_mul 2)
      (.of_forall fun ω => ?_)
    have h1 : 0 ≤ ∑ k, (b k ^ 4 + V ω k ^ 4) := by positivity
    simp only [hT, ← hs]
    linarith [sq_nonneg (s ω - (∑ k, V ω k ^ 2 - c) / 2), sq_nonneg (∑ k, V ω k ^ 2 - c),
      sq_nonneg (∑ k, b k * V ω k)]
  · rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun ω => by positivity) (hTi.const_mul 2)
      (.of_forall fun ω => ?_)
    have h1 : ∑ k, V ω k ^ 4 ≤ ∑ k, (b k ^ 4 + V ω k ^ 4) :=
      Finset.sum_le_sum fun k _ => le_add_of_nonneg_left (by positivity)
    have h2 : 0 ≤ ∑ k, V ω k ^ 4 := by positivity
    simp only [hT, ← hs]
    linarith [sq_nonneg (s ω - (∑ k, V ω k ^ 2 - c) / 2), sq_nonneg (∑ k, V ω k ^ 2 - c),
      sq_nonneg (∑ k, b k * V ω k)]
  · simpa using integral_mono (integrable_const (μ := γ) (∑ k, b k ^ 4)) hTi fun ω => by
      have h1 : ∑ k, b k ^ 4 ≤ ∑ k, (b k ^ 4 + V ω k ^ 4) :=
        Finset.sum_le_sum fun k _ => le_add_of_nonneg_right (by positivity)
      simp only [hT]
      linarith [sq_nonneg (A ω), sq_nonneg (∑ k, V ω k ^ 2 - c), sq_nonneg (∑ k, b k * V ω k)]

/-- The sum of the errors in `abs_integral_pi_sign_comp_ratio_sub_le`. -/
private theorem abs_sub_le_of_error_bounds {a a' g P Q p₁ q₁ e₁ e₂ e₄ e₅ β₄ C₁ C₂ K T B : ℝ}
    (h : |a - a'| ≤ 68 * (P + Q) + (p₁ + q₁) / 2) (h0 : |a' - g| ≤ K * 3 * β₄)
    (hP : P ≤ 18 * C₂ * (e₂ + B)) (hQ : Q ≤ 18 * C₂ * (e₅ + B)) (hp : p₁ ≤ K * C₁ * e₁)
    (hq : q₁ ≤ K * C₁ * e₄) (b₁ : e₁ ≤ 2 * T) (b₂ : e₂ ≤ 2 * T) (b₄ : e₄ ≤ 2 * T)
    (b₅ : e₅ ≤ 2 * T) (b₃ : β₄ ≤ T) (hC₁ : 0 ≤ C₁) (hC : C₁ ≤ C₂) (hC₂ : 1 ≤ C₂) (hK : 1 ≤ K)
    (hT : 0 ≤ T) (hB : 0 ≤ B) : |a - g| ≤ 5000 * K * C₂ * (T + B) := by
  have hC₂0 : 0 ≤ C₂ := hC₁.trans hC
  have hK0 : 0 ≤ K := by linarith
  have h1 : P ≤ 36 * (C₂ * (T + B)) := hP.trans (by
    calc 18 * C₂ * (e₂ + B) ≤ 18 * C₂ * (2 * T + 2 * B) := by gcongr; linarith
      _ = _ := by ring)
  have h2 : Q ≤ 36 * (C₂ * (T + B)) := hQ.trans (by
    calc 18 * C₂ * (e₅ + B) ≤ 18 * C₂ * (2 * T + 2 * B) := by gcongr; linarith
      _ = _ := by ring)
  have h3 : K * C₁ * (2 * T) ≤ 2 * (K * (C₂ * (T + B))) := by
    calc K * C₁ * (2 * T) ≤ K * C₂ * (2 * (T + B)) := by gcongr; linarith
      _ = _ := by ring
  have h4 : p₁ ≤ 2 * (K * (C₂ * (T + B))) := (hp.trans (by gcongr)).trans h3
  have h5 : q₁ ≤ 2 * (K * (C₂ * (T + B))) := (hq.trans (by gcongr)).trans h3
  have h6 : C₂ * (T + B) ≤ K * (C₂ * (T + B)) := le_mul_of_one_le_left (by positivity) hK
  have h7 : K * 3 * β₄ ≤ 3 * (K * (C₂ * (T + B))) := by
    calc K * 3 * β₄ ≤ K * 3 * (1 * (T + B)) := by gcongr; linarith
      _ ≤ K * 3 * (C₂ * (T + B)) := by gcongr
      _ = _ := by ring
  have h8 : 0 ≤ K * (C₂ * (T + B)) := by positivity
  linarith [abs_sub_le a a' g]

/-- The mean over the signs of a function `f` of the magnetization, if `f` has the first-order
expansion `F + φ (p - q) / 2` of `abs_ratio_sub_le`. -/
private theorem abs_integral_pi_sign_comp_ratio_sub_le {f F φ : ℝ → ℝ} {K : ℝ}
    (hf : ∀ Y p q m, |m| ≤ 1 → m * ((1 + Real.tanh Y) * p + (1 - Real.tanh Y) * q) =
      (1 + Real.tanh Y) * p - (1 - Real.tanh Y) * q →
        |f m - F Y - φ Y * (p - q) / 2| ≤ 68 * ((p - 1) ^ 2 + (q - 1) ^ 2))
    (hF : ContDiff ℝ 4 F) (hφ : ContDiff ℝ 4 φ) (hK1 : 1 ≤ K)
    (hFK : ∀ i ≤ 4, ∀ y, |iteratedDeriv i F y| ≤ K) (hφK : ∀ i ≤ 4, ∀ y, |iteratedDeriv i φ y| ≤ K)
    (hA : AEMeasurable A γ) (hV : AEMeasurable V γ) (hAR : ∀ ω, |A ω| ≤ R)
    (hVR : ∀ ω, ∑ k, V ω k ^ 2 ≤ R ^ 2) (hA0 : ∫ ω, A ω ∂γ = 0) (hV0 : ∀ k, ∫ ω, V ω k ∂γ = 0)
    (b : κ → ℝ) (y : ℝ) :
    |∫ x, f ((∫ ω, Real.sinh (y + ∑ k, ((x k : ℤ) : ℝ) * b k +
            (A ω + ∑ k, ((x k : ℤ) : ℝ) * V ω k)) ∂γ) /
          ∫ ω, Real.cosh (y + ∑ k, ((x k : ℤ) : ℝ) * b k +
            (A ω + ∑ k, ((x k : ℤ) : ℝ) * V ω k)) ∂γ)
          ∂(Measure.pi fun _ : κ => uniformOn (univ : Set ℤˣ)) -
        ∫ g, F (y + √(∑ k, b k ^ 2) * g) ∂gaussianReal 0 1| ≤
      5000 * K * (Real.exp (2 * R + (2 * R) ^ 2) * (4 + (2 * R) ^ 2 + (2 * R) ^ 4)) *
        (∫ ω, (A ω ^ 2 + (∑ k, V ω k ^ 2 - ∫ ω', ∑ k, V ω' k ^ 2 ∂γ) ^ 2 +
          (∑ k, b k * V ω k) ^ 2 + ∑ k, (b k ^ 4 + V ω k ^ 4)) ∂γ +
            ∫ p, (∑ k, V p.1 k * V p.2 k) ^ 2 ∂(γ.prod γ)) := by
  set c := ∫ ω', ∑ k, V ω' k ^ 2 ∂γ with hc
  have hI {f : ℝ × (κ → ℝ) → ℝ} (hf : Continuous f) := integrable_comp_of_forall_field_le hA hV hAR
      hVR hf
  have hAR' (ω : 𝓧) : |-A ω| ≤ R := by rw [abs_neg]; exact hAR ω
  have hVR' (ω : 𝓧) : ∑ k, (-V ω k) ^ 2 ≤ R ^ 2 := by simpa using hVR ω
  have hA0' : ∫ ω, -A ω ∂γ = 0 := by rw [integral_neg, hA0, neg_zero]
  have hV0' (k : κ) : ∫ ω, -V ω k ∂γ = 0 := by rw [integral_neg, hV0, neg_zero]
  have p1 := abs_integral_pi_sign_mul_integral_exp_sub_le hφ hφK hA hV hAR hVR hA0 hV0 b y
  have q1 := abs_integral_pi_sign_mul_integral_exp_sub_le hφ hφK (A := fun ω => -A ω)
    (V := fun ω k => -V ω k) hA.neg hV.neg hAR' hVR' hA0' hV0' b y
  have p2 := integral_pi_sign_sq_integral_exp_sub_one_le hA hV hAR hVR hA0 hV0
  have q2 := integral_pi_sign_sq_integral_exp_sub_one_le (A := fun ω => -A ω)
    (V := fun ω k => -V ω k) hA.neg hV.neg hAR' hVR' hA0' hV0'
  simp only [mul_neg, neg_sq, Finset.sum_neg_distrib, neg_mul,
    (by decide : Even 4).neg_pow, ← hc] at p1 p2 q1 q2
  -- the errors
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hAR (nonempty_of_isProbabilityMeasure γ).some)
  set T : 𝓧 → ℝ := fun ω => A ω ^ 2 + (∑ k, V ω k ^ 2 - c) ^ 2 + (∑ k, b k * V ω k) ^ 2 +
    ∑ k, (b k ^ 4 + V ω k ^ 4) with hT
  set B := ∫ p, (∑ k, V p.1 k * V p.2 k) ^ 2 ∂(γ.prod γ)
  obtain ⟨b1, b2, b3⟩ := integral_sq_add_quartic_le hA hV hAR hVR b c hT fun _ => rfl
  obtain ⟨b4, b5, -⟩ := integral_sq_add_quartic_le hA hV hAR hVR b c hT (s := fun ω => -A ω)
    fun ω => neg_sq _
  -- the function without the fluctuations
  have h0 := abs_integral_pi_sign_mul_exp_sub_le hF hFK (a := b) (v := fun _ => 0) (R := 0)
    (by simp) y
  simp only [mul_zero, Finset.sum_const_zero, Real.exp_zero, mul_one, Real.cosh_zero,
    Finset.prod_const_one, one_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at h0
  -- the expansion
  have hp (x : κ → ℤˣ) :
      Integrable (fun ω => Real.exp (A ω + ∑ k, ((x k : ℤ) : ℝ) * V ω k - c / 2)) γ :=
    hI (f := fun p => Real.exp (p.1 + ∑ k, ((x k : ℤ) : ℝ) * p.2 k - c / 2)) (by fun_prop)
  have hq (x : κ → ℤˣ) :
      Integrable (fun ω => Real.exp (-(A ω + ∑ k, ((x k : ℤ) : ℝ) * V ω k) - c / 2)) γ :=
    hI (f := fun p => Real.exp (-(p.1 + ∑ k, ((x k : ℤ) : ℝ) * p.2 k) - c / 2)) (by fun_prop)
  have hch (x : κ → ℤˣ) : Integrable (fun ω => Real.cosh (y + ∑ k, ((x k : ℤ) : ℝ) * b k +
      (A ω + ∑ k, ((x k : ℤ) : ℝ) * V ω k))) γ :=
    hI (f := fun p => Real.cosh (y + ∑ k, ((x k : ℤ) : ℝ) * b k +
      (p.1 + ∑ k, ((x k : ℤ) : ℝ) * p.2 k))) (by fun_prop)
  have key := abs_integral_sub_integral_le_of_forall_abs_sub_le
    (ν := Measure.pi fun _ : κ => uniformOn (univ : Set ℤˣ)) (fun x =>
      hf (y + ∑ k, ((x k : ℤ) : ℝ) * b k) _ _ _
        (abs_integral_sinh_div_integral_cosh_le_of_integrable γ (hch x))
        (ratio_mul_weight_eq (hp x) (hq x)))
    (∫ g, φ (y + √(∑ k, b k ^ 2) * g) ∂gaussianReal 0 1)
  simp only [neg_add] at key
  exact abs_sub_le_of_error_bounds key h0 p2 q2 p1 q1 b1 b2 b4 b5 b3 (by positivity)
    (one_le_exp_mul_quartic_and_le hR0).2 (one_le_exp_mul_quartic_and_le (by positivity)).1 hK1
    (integral_nonneg fun ω => by positivity) (integral_nonneg fun p => sq_nonneg _)

omit [IsProbabilityMeasure γ] in
/-- Continuous functions of two replicas of a bounded field are integrable. -/
private theorem integrable_comp_prod_field [IsFiniteMeasure γ] {Z : 𝓧 → κ → ℝ}
    (hZ : AEMeasurable Z γ) (hZR : ∀ ω, ∑ k, Z ω k ^ 2 ≤ R ^ 2)
    {f : (κ → ℝ) × (κ → ℝ) → ℝ} (hf : Continuous f) :
    Integrable (fun p : 𝓧 × 𝓧 => f (Z p.1, Z p.2)) (γ.prod γ) := by
  have hb (ω : 𝓧) : Z ω ∈ univ.pi fun _ : κ => Icc (-|R|) |R| := fun k _ =>
    abs_le.1 (sq_le_sq.1 ((Finset.single_le_sum (f := fun k => Z ω k ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ k)).trans (hZR ω)))
  have hc : IsCompact (univ.pi fun _ : κ => Icc (-|R|) |R|) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  exact integrable_comp_of_ae_mem_isCompact (X := fun p : 𝓧 × 𝓧 => (Z p.1, Z p.2))
    (hc.prod hc) (hZ.comp_fst.prodMk hZ.comp_snd).aestronglyMeasurable
    (.of_forall fun p => ⟨hb p.1, hb p.2⟩) hf

/-- The overlap of a replica with the mean, and the squared length of the mean, are as close to a
constant as the overlap of two replicas. -/
private theorem integral_overlap_mean_sub_sq_le {Z : 𝓧 → κ → ℝ} (hZ : AEMeasurable Z γ)
    (hZR : ∀ ω, ∑ k, Z ω k ^ 2 ≤ R ^ 2) {z : κ → ℝ} (hz : z = fun k => ∫ ω, Z ω k ∂γ) (r : ℝ) :
    ∫ ω, (∑ k, Z ω k * z k - r) ^ 2 ∂γ ≤
        ∫ p, (∑ k, Z p.1 k * Z p.2 k - r) ^ 2 ∂(γ.prod γ) ∧
      (∑ k, z k ^ 2 - r) ^ 2 ≤ ∫ ω, (∑ k, Z ω k * z k - r) ^ 2 ∂γ := by
  have hZR' (ω : 𝓧) : ∑ k, Z ω k ^ 2 ≤ |R| ^ 2 := by rw [sq_abs]; exact hZR ω
  have hI {f : ℝ × (κ → ℝ) → ℝ} (hf : Continuous f) := integrable_comp_of_forall_field_le (A :=
      fun _ => 0)
    (aemeasurable_const (μ := γ)) hZ (by simp) hZR' hf
  have hZi (k : κ) : Integrable (fun ω => Z ω k) γ := hI (f := fun p => p.2 k) (by fun_prop)
  have hm (u : κ → ℝ) : ∫ ω, (∑ k, u k * Z ω k - r) ∂γ = ∑ k, u k * z k - r := by
    rw [integral_sub (integrable_finsetSum _ fun k _ => (hZi k).const_mul _) (integrable_const r),
      integral_finsetSum _ fun k _ => (hZi k).const_mul _]
    simp [integral_const_mul, hz]
  have hP := integrable_comp_prod_field (γ := γ) hZ hZR
    (f := fun p => (∑ k, p.1 k * p.2 k - r) ^ 2) (by fun_prop)
  constructor
  · rw [integral_prod _ hP]
    refine integral_mono (hI (f := fun p => (∑ k, p.2 k * z k - r) ^ 2) (by fun_prop))
      hP.integral_prod_left fun ω => ?_
    simp only [← hm]
    exact pow_integral_le_integral_pow_of_even even_two
      (hI (f := fun p => (∑ k, Z ω k * p.2 k - r) ^ 2) (by fun_prop))
  · have h1 : ∑ k, z k ^ 2 - r = ∫ ω, (∑ k, Z ω k * z k - r) ∂γ := by
      simp only [mul_comm _ (z _), hm z, sq]
    rw [h1]
    exact pow_integral_le_integral_pow_of_even even_two
      (hI (f := fun p => (∑ k, p.2 k * z k - r) ^ 2) (by fun_prop))

/-- The mean of an affine combination of two functions. -/
private theorem integral_mul_add_mul_add_const {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] {f g : X → ℝ} (hf : Integrable f ν) (hg : Integrable g ν)
    (a b c : ℝ) : ∫ x, (a * f x + b * g x + c) ∂ν = a * ∫ x, f x ∂ν + b * ∫ x, g x ∂ν + c := by
  have h : Integrable (fun x => a * f x + b * g x) ν := (hf.const_mul a).add (hg.const_mul b)
  rw [integral_add h (integrable_const c), integral_add (hf.const_mul a) (hg.const_mul b),
    integral_const_mul, integral_const_mul]
  simp

/-- The fluctuation of the squared length of `Z - z`, where `z` is the mean of `Z`. -/
private theorem integral_sq_sum_sq_sub_le {Z : 𝓧 → κ → ℝ} (hZ : AEMeasurable Z γ)
    (hZR : ∀ ω, ∑ k, Z ω k ^ 2 ≤ R ^ 2) {z : κ → ℝ} (hz : z = fun k => ∫ ω, Z ω k ∂γ) (ρ r : ℝ) :
    ∫ ω, (∑ k, (Z ω k - z k) ^ 2 - ∫ ω', ∑ k, (Z ω' k - z k) ^ 2 ∂γ) ^ 2 ∂γ ≤
      3 * ∫ ω, (∑ k, Z ω k ^ 2 - ρ) ^ 2 ∂γ +
        15 * ∫ p, (∑ k, Z p.1 k * Z p.2 k - r) ^ 2 ∂(γ.prod γ) := by
  have hZR' (ω : 𝓧) : ∑ k, Z ω k ^ 2 ≤ |R| ^ 2 := by rw [sq_abs]; exact hZR ω
  have hI {f : ℝ × (κ → ℝ) → ℝ} (hf : Continuous f) := integrable_comp_of_forall_field_le (A :=
      fun _ => 0)
    (aemeasurable_const (μ := γ)) hZ (by simp) hZR' hf
  obtain ⟨h1, h2⟩ := integral_overlap_mean_sub_sq_le hZ hZR hz r
  have hV (u : κ → ℝ) : ∑ k, (u k - z k) ^ 2 - (ρ - r) =
      (∑ k, u k ^ 2 - ρ) - 2 * (∑ k, u k * z k - r) + (∑ k, z k ^ 2 - r) := by
    have : ∑ k, (u k - z k) ^ 2 = ∑ k, u k ^ 2 - 2 * ∑ k, u k * z k + ∑ k, z k ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [this]
    ring
  have i2 : Integrable (fun ω => (∑ k, Z ω k ^ 2 - ρ) ^ 2) γ :=
    hI (f := fun p => (∑ k, p.2 k ^ 2 - ρ) ^ 2) (by fun_prop)
  have i3 : Integrable (fun ω => (∑ k, Z ω k * z k - r) ^ 2) γ :=
    hI (f := fun p => (∑ k, p.2 k * z k - r) ^ 2) (by fun_prop)
  have h3 := integral_mul_add_mul_add_const i2 i3 3 12 (3 * (∑ k, z k ^ 2 - r) ^ 2)
  refine (integral_sub_integral_sq_le_integral_sub_const_sq
    (hI (f := fun p => ∑ k, (p.2 k - z k) ^ 2) (by fun_prop)).aestronglyMeasurable
      (ρ - r)).trans ((integral_mono (hI (f := fun p => (∑ k, (p.2 k - z k) ^ 2 - (ρ - r)) ^ 2)
    (by fun_prop)) (hI (f := fun p => 3 * (∑ k, p.2 k ^ 2 - ρ) ^ 2 +
      12 * (∑ k, p.2 k * z k - r) ^ 2 + 3 * (∑ k, z k ^ 2 - r) ^ 2) (by fun_prop))
        fun ω => ?_).trans (h3.le.trans (by linarith)))
  simp only [hV]
  set a := ∑ k, Z ω k ^ 2 - ρ
  set e := ∑ k, Z ω k * z k - r
  set d := ∑ k, z k ^ 2 - r
  linarith [sq_nonneg (a + 2 * e), sq_nonneg (a - d), sq_nonneg (2 * e + d)]

/-- The overlap of two replicas of `Z - z`, where `z` is the mean of `Z`. -/
private theorem integral_prod_sq_sum_sub_mul_sub_le {Z : 𝓧 → κ → ℝ} (hZ : AEMeasurable Z γ)
    (hZR : ∀ ω, ∑ k, Z ω k ^ 2 ≤ R ^ 2) {z : κ → ℝ} (hz : z = fun k => ∫ ω, Z ω k ∂γ) (r : ℝ) :
    ∫ p, (∑ k, (Z p.1 k - z k) * (Z p.2 k - z k)) ^ 2 ∂(γ.prod γ) ≤
      16 * ∫ p, (∑ k, Z p.1 k * Z p.2 k - r) ^ 2 ∂(γ.prod γ) := by
  have hP {f : (κ → ℝ) × (κ → ℝ) → ℝ} (hf : Continuous f) :=
    integrable_comp_prod_field (γ := γ) hZ hZR hf
  obtain ⟨h1, h2⟩ := integral_overlap_mean_sub_sq_le hZ hZR hz r
  have i1 : Integrable (fun p : 𝓧 × 𝓧 => (∑ k, Z p.1 k * Z p.2 k - r) ^ 2) (γ.prod γ) :=
    hP (f := fun p => (∑ k, p.1 k * p.2 k - r) ^ 2) (by fun_prop)
  have i2 : Integrable (fun p : 𝓧 × 𝓧 => (∑ k, Z p.1 k * z k - r) ^ 2) (γ.prod γ) :=
    hP (f := fun p => (∑ k, p.1 k * z k - r) ^ 2) (by fun_prop)
  have i3 : Integrable (fun p : 𝓧 × 𝓧 => (∑ k, Z p.2 k * z k - r) ^ 2) (γ.prod γ) :=
    hP (f := fun p => (∑ k, p.2 k * z k - r) ^ 2) (by fun_prop)
  have i4 : Integrable (fun p : 𝓧 × 𝓧 => (∑ k, Z p.1 k * z k - r) ^ 2 +
    (∑ k, Z p.2 k * z k - r) ^ 2) (γ.prod γ) := i2.add i3
  have h3 := integral_mul_add_mul_add_const i1 i4 4 4 (4 * (∑ k, z k ^ 2 - r) ^ 2)
  rw [integral_add i2 i3, integral_fun_fst (f := fun ω => (∑ k, Z ω k * z k - r) ^ 2),
    integral_fun_snd (f := fun ω => (∑ k, Z ω k * z k - r) ^ 2)] at h3
  simp only [probReal_univ, one_smul] at h3
  refine (integral_mono (hP (f := fun p => (∑ k, (p.1 k - z k) * (p.2 k - z k)) ^ 2)
    (by fun_prop)) (hP (f := fun p => 4 * (∑ k, p.1 k * p.2 k - r) ^ 2 +
      4 * ((∑ k, p.1 k * z k - r) ^ 2 + (∑ k, p.2 k * z k - r) ^ 2) +
        4 * (∑ k, z k ^ 2 - r) ^ 2) (by fun_prop)) fun p => ?_).trans (h3.le.trans (by linarith))
  have hV : ∑ k, (Z p.1 k - z k) * (Z p.2 k - z k) = (∑ k, Z p.1 k * Z p.2 k - r) -
      (∑ k, Z p.1 k * z k - r) - (∑ k, Z p.2 k * z k - r) + (∑ k, z k ^ 2 - r) := by
    have : ∑ k, (Z p.1 k - z k) * (Z p.2 k - z k) = ∑ k, Z p.1 k * Z p.2 k -
        ∑ k, Z p.1 k * z k - ∑ k, Z p.2 k * z k + ∑ k, z k ^ 2 := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [this]
    ring
  simp only [hV]
  set a := ∑ k, Z p.1 k * Z p.2 k - r
  set e := ∑ k, Z p.1 k * z k - r
  set e' := ∑ k, Z p.2 k * z k - r
  set d := ∑ k, z k ^ 2 - r
  linarith [sq_nonneg (a + e), sq_nonneg (a + e'), sq_nonneg (a - d), sq_nonneg (e - e'),
    sq_nonneg (e + d), sq_nonneg (e' + d)]

/-- Fourth powers of a vector and of its distance to another vector. -/
private theorem sum_pow_four_add_sub_pow_four_le (a b : κ → ℝ) :
    ∑ k, (b k ^ 4 + (a k - b k) ^ 4) ≤ 8 * ∑ k, a k ^ 4 + 9 * ∑ k, b k ^ 4 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h := (by decide : Even 4).add_pow_le (a := a k) (b := -b k)
  norm_num [← sub_eq_add_neg, (by decide : Even 4).neg_pow] at h
  linarith

/-- The fluctuations of `Z - ∫ Z` in terms of the distances of `∑ Z k ^ 2` and of the overlap
`∑ Z k Z' k` of two replicas to arbitrary constants. -/
private theorem integral_centred_error_le {W : 𝓧 → ℝ} {Z : 𝓧 → κ → ℝ} (hW : AEMeasurable W γ)
    (hZ : AEMeasurable Z γ) (hWR : ∀ ω, |W ω| ≤ R) (hZR : ∀ ω, ∑ k, Z ω k ^ 2 ≤ R ^ 2)
    {z : κ → ℝ} (hz : z = fun k => ∫ ω, Z ω k ∂γ) (μ ρ r : ℝ) :
    ∫ ω, ((W ω - ∫ ω', W ω' ∂γ) ^ 2 + (∑ k, (Z ω k - z k) ^ 2 -
        ∫ ω', ∑ k, (Z ω' k - z k) ^ 2 ∂γ) ^ 2 + (∑ k, z k * (Z ω k - z k)) ^ 2 +
          ∑ k, (z k ^ 4 + (Z ω k - z k) ^ 4)) ∂γ +
        ∫ p, (∑ k, (Z p.1 k - z k) * (Z p.2 k - z k)) ^ 2 ∂(γ.prod γ) ≤
      35 * (∫ ω, (W ω - μ) ^ 2 ∂γ + ∫ ω, (∑ k, Z ω k ^ 2 - ρ) ^ 2 ∂γ +
        ∫ p, (∑ k, Z p.1 k * Z p.2 k - r) ^ 2 ∂(γ.prod γ) + ∫ ω, ∑ k, Z ω k ^ 4 ∂γ) := by
  have hI {f : ℝ × (κ → ℝ) → ℝ} (hf : Continuous f) := integrable_comp_of_forall_field_le hW hZ hWR
      hZR hf
  obtain ⟨h1, h2⟩ := integral_overlap_mean_sub_sq_le hZ hZR hz r
  have e1 := integral_sub_integral_sq_le_integral_sub_const_sq
    (hI (f := fun p => p.1) (by fun_prop)).aestronglyMeasurable μ
  have e2 := integral_sq_sum_sq_sub_le hZ hZR hz ρ r
  have e3 := integral_prod_sq_sum_sub_mul_sub_le hZ hZR hz r
  have hE₂ : 0 ≤ ∫ ω, (∑ k, Z ω k ^ 2 - ρ) ^ 2 ∂γ := integral_nonneg fun ω => sq_nonneg _
  have hE₁ : 0 ≤ ∫ ω, (W ω - μ) ^ 2 ∂γ := integral_nonneg fun ω => sq_nonneg _
  have i3 : Integrable (fun ω => (∑ k, Z ω k * z k - r) ^ 2) γ :=
    hI (f := fun p => (∑ k, p.2 k * z k - r) ^ 2) (by fun_prop)
  have i4 : Integrable (fun ω => ∑ k, Z ω k ^ 4) γ :=
    hI (f := fun p => ∑ k, p.2 k ^ 4) (by fun_prop)
  have h4 : ∑ k, z k ^ 4 ≤ ∫ ω, ∑ k, Z ω k ^ 4 ∂γ := by
    rw [integral_finsetSum _ fun k _ => hI (f := fun p => p.2 k ^ 4) (by fun_prop), hz]
    exact Finset.sum_le_sum fun k _ => pow_integral_le_integral_pow_of_even (by decide)
      (hI (f := fun p => p.2 k ^ 4) (by fun_prop))
  have h5 := integral_mul_add_mul_add_const i3 i4 2 8
    (2 * (∑ k, z k ^ 2 - r) ^ 2 + 9 * ∑ k, z k ^ 4)
  have e4 : ∫ ω, ((∑ k, z k * (Z ω k - z k)) ^ 2 + ∑ k, (z k ^ 4 + (Z ω k - z k) ^ 4)) ∂γ ≤
      4 * ∫ p, (∑ k, Z p.1 k * Z p.2 k - r) ^ 2 ∂(γ.prod γ) + 17 * ∫ ω, ∑ k, Z ω k ^ 4 ∂γ := by
    refine (integral_mono (hI (f := fun p => (∑ k, z k * (p.2 k - z k)) ^ 2 +
      ∑ k, (z k ^ 4 + (p.2 k - z k) ^ 4)) (by fun_prop))
      (hI (f := fun p => 2 * (∑ k, p.2 k * z k - r) ^ 2 + 8 * ∑ k, p.2 k ^ 4 +
        (2 * (∑ k, z k ^ 2 - r) ^ 2 + 9 * ∑ k, z k ^ 4)) (by fun_prop)) fun ω => ?_).trans
          (h5.le.trans (by linarith))
    have h6 : ∑ k, z k * (Z ω k - z k) = (∑ k, Z ω k * z k - r) - (∑ k, z k ^ 2 - r) := by
      rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [h6]
    linarith [sum_pow_four_add_sub_pow_four_le (Z ω) z, sq_nonneg ((∑ k, Z ω k * z k - r) +
        (∑ k, z k ^ 2 - r))]
  have h8 := integral_mul_add_mul_add_const
    (hI (f := fun p => (p.1 - ∫ ω', W ω' ∂γ) ^ 2) (by fun_prop))
    (hI (f := fun p => (∑ k, (p.2 k - z k) ^ 2 - ∫ ω', ∑ k, (Z ω' k - z k) ^ 2 ∂γ) ^ 2)
      (by fun_prop)) 1 1 0
  have h9 := integral_add
    (hI (f := fun p => 1 * (p.1 - ∫ ω', W ω' ∂γ) ^ 2 +
      1 * (∑ k, (p.2 k - z k) ^ 2 - ∫ ω', ∑ k, (Z ω' k - z k) ^ 2 ∂γ) ^ 2 + 0) (by fun_prop))
    (hI (f := fun p => (∑ k, z k * (p.2 k - z k)) ^ 2 + ∑ k, (z k ^ 4 + (p.2 k - z k) ^ 4))
      (by fun_prop))
  rw [h8] at h9
  simp only [one_mul, add_zero, ← add_assoc] at h9
  rw [h9]
  simp only at e1
  have hE₄ : 0 ≤ ∫ ω, ∑ k, Z ω k ^ 4 ∂γ := integral_nonneg fun ω => by positivity
  linarith

/-- The first two powers of `tanh` satisfy the hypotheses of
`abs_integral_pi_sign_comp_ratio_sub_le`, with a common constant. -/
private theorem exists_const_forall_pow_tanh :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ j, j = 1 ∨ j = 2 → ∃ φ : ℝ → ℝ,
      (∀ Y p q m, |m| ≤ 1 → m * ((1 + Real.tanh Y) * p + (1 - Real.tanh Y) * q) =
        (1 + Real.tanh Y) * p - (1 - Real.tanh Y) * q →
          |m ^ j - Real.tanh Y ^ j - φ Y * (p - q) / 2| ≤ 68 * ((p - 1) ^ 2 + (q - 1) ^ 2)) ∧
      ContDiff ℝ 4 (fun Y => Real.tanh Y ^ j) ∧ ContDiff ℝ 4 φ ∧
      (∀ i ≤ 4, ∀ y, |iteratedDeriv i (fun Y => Real.tanh Y ^ j) y| ≤ K) ∧
      ∀ i ≤ 4, ∀ y, |iteratedDeriv i φ y| ≤ K := by
  obtain ⟨K₁, h₁, k₁⟩ := Real.exists_const_forall_iteratedDeriv_tanh_pow_le 4
  obtain ⟨K₃, h₃, k₃⟩ := Real.exists_abs_iteratedDeriv_eval_tanh_le (1 - Polynomial.X ^ 2) 4
  obtain ⟨K₄, h₄, k₄⟩ := Real.exists_abs_iteratedDeriv_eval_tanh_le
    (2 * Polynomial.X * (1 - Polynomial.X ^ 2)) 4
  have c₃ := Real.contDiff_eval_tanh (1 - Polynomial.X ^ 2) (n := 4)
  have c₄ := Real.contDiff_eval_tanh (2 * Polynomial.X * (1 - Polynomial.X ^ 2)) (n := 4)
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_ofNat] at k₃ k₄ c₃ c₄
  refine ⟨1 + K₁ + K₃ + K₄, by linarith, fun j hj => ?_⟩
  have hratio {Y p q m : ℝ} := abs_ratio_sub_le (p := p) (q := q) (m := m) (Real.abs_tanh_lt_one
      Y).le
  obtain ⟨φ, h1, h2, h3⟩ : ∃ φ : ℝ → ℝ, (∀ Y p q m, |m| ≤ 1 →
      m * ((1 + Real.tanh Y) * p + (1 - Real.tanh Y) * q) =
        (1 + Real.tanh Y) * p - (1 - Real.tanh Y) * q →
          |m ^ j - Real.tanh Y ^ j - φ Y * (p - q) / 2| ≤ 68 * ((p - 1) ^ 2 + (q - 1) ^ 2)) ∧
      ContDiff ℝ 4 φ ∧ ∀ i ≤ 4, ∀ y, |iteratedDeriv i φ y| ≤ K₃ + K₄ := by
    rcases hj with rfl | rfl
    · refine ⟨_, fun Y p q m hm h => ?_, c₃, fun i hi y => (k₃ i hi y).trans (by linarith)⟩
      simp only [pow_one]
      linarith [(hratio h hm).1, sq_nonneg (p - 1), sq_nonneg (q - 1)]
    · exact ⟨_, fun Y p q m hm h => (hratio h hm).2, c₄,
        fun i hi y => (k₄ i hi y).trans (by linarith)⟩
  exact ⟨φ, h1, (k₁ j hj).1, h2, fun i hi y => ((k₁ j hj).2 i hi y).trans (by linarith),
    fun i hi y => (h3 i hi y).trans (by linarith)⟩

/-- The case of bounds that hold everywhere. -/
private theorem exists_const_abs_integral_pi_sign_pow_sub_le_of_forall (R : ℝ) :
    ∃ K > 0, ∀ {κ : Type*} [Fintype κ] {𝓧 : Type*} [MeasurableSpace 𝓧] {γ : Measure 𝓧}
      [IsProbabilityMeasure γ] {W : 𝓧 → ℝ} {Z : 𝓧 → κ → ℝ}, AEMeasurable W γ → AEMeasurable Z γ →
      (∀ ω, |W ω - ∫ ω', W ω' ∂γ| ≤ R) → (∀ ω, ∑ k, Z ω k ^ 2 ≤ R ^ 2) →
      ∀ (μ ρ r : ℝ) (j : ℕ), j = 1 ∨ j = 2 →
      |∫ x, ((∫ ω, Real.sinh (W ω + ∑ k, ((x k : ℤ) : ℝ) * Z ω k) ∂γ) /
            ∫ ω, Real.cosh (W ω + ∑ k, ((x k : ℤ) : ℝ) * Z ω k) ∂γ) ^ j
            ∂(Measure.pi fun _ : κ => uniformOn (univ : Set ℤˣ)) -
          ∫ g, Real.tanh (∫ ω, W ω ∂γ + √(∑ k, (∫ ω, Z ω k ∂γ) ^ 2) * g) ^ j ∂gaussianReal 0 1| ≤
        K * (∫ ω, (W ω - μ) ^ 2 ∂γ + ∫ ω, (∑ k, Z ω k ^ 2 - ρ) ^ 2 ∂γ +
          ∫ p, (∑ k, Z p.1 k * Z p.2 k - r) ^ 2 ∂(γ.prod γ) + ∫ ω, ∑ k, Z ω k ^ 4 ∂γ) := by
  obtain ⟨K, hK1, hK⟩ := exists_const_forall_pow_tanh
  have hK0 : 0 < K := by linarith
  refine ⟨5000 * K * (Real.exp (2 * (2 * R) + (2 * (2 * R)) ^ 2) *
    (4 + (2 * (2 * R)) ^ 2 + (2 * (2 * R)) ^ 4)) * 35, by positivity, ?_⟩
  intro κ _ 𝓧 _ γ _ W Z hW hZ hWR hZR μ ρ r j hj
  obtain ⟨φ, hf, hF, hφ, hFK, hφK⟩ := hK j hj
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure γ
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hWR ω₀)
  set w := ∫ ω, W ω ∂γ
  set z : κ → ℝ := fun k => ∫ ω, Z ω k ∂γ with hz
  have hWb (ω : 𝓧) : |W ω| ≤ |w| + R := by
    have := abs_add_le (W ω - w) w
    rw [sub_add_cancel] at this
    linarith [hWR ω]
  have hZb (ω : 𝓧) : ∑ k, Z ω k ^ 2 ≤ (|w| + R) ^ 2 :=
    (hZR ω).trans (pow_le_pow_left₀ hR0 (by linarith [abs_nonneg w]) 2)
  have hI {f : ℝ × (κ → ℝ) → ℝ} (hf : Continuous f) := integrable_comp_of_forall_field_le hW hZ hWb
      hZb hf
  have hZi (k : κ) : Integrable (fun ω => Z ω k) γ := hI (f := fun p => p.2 k) (by fun_prop)
  have hz2 : ∑ k, z k ^ 2 ≤ R ^ 2 := by
    refine le_trans ?_ (integral_mono (hI (f := fun p => ∑ k, p.2 k ^ 2) (by fun_prop))
      (integrable_const (R ^ 2)) hZR |>.trans_eq (by simp))
    simp only
    rw [integral_finsetSum _ fun k _ => hI (f := fun p => p.2 k ^ 2) (by fun_prop)]
    exact Finset.sum_le_sum fun k _ => pow_integral_le_integral_pow_of_even even_two
      (hI (f := fun p => p.2 k ^ 2) (by fun_prop))
  have key := abs_integral_pi_sign_comp_ratio_sub_le (f := fun m => m ^ j) hf hF hφ hK1 hFK hφK
    (A := fun ω => W ω - w) (V := fun ω k => Z ω k - z k) (R := 2 * R) (hW.sub_const w)
    (hZ.sub_const z) (fun ω => (hWR ω).trans (by linarith)) (fun ω => ?_) (by
      rw [integral_sub (hI (f := fun p => p.1) (by fun_prop)) (integrable_const w)]
      simp [w]) (fun k => by
      rw [integral_sub (hZi k) (integrable_const _)]
      simp [hz]) z w
  · have e1 (x : κ → ℤˣ) (ω : 𝓧) : w + ∑ k, ((x k : ℤ) : ℝ) * z k + (W ω - w +
        ∑ k, ((x k : ℤ) : ℝ) * (Z ω k - z k)) = W ω + ∑ k, ((x k : ℤ) : ℝ) * Z ω k := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    simp only [e1] at key
    refine key.trans ?_
    rw [mul_assoc _ (35 : ℝ)]
    gcongr
    exact integral_centred_error_le hW hZ hWb hZb hz μ ρ r
  · calc ∑ k, (Z ω k - z k) ^ 2 ≤ ∑ k, (2 * Z ω k ^ 2 + 2 * z k ^ 2) :=
          Finset.sum_le_sum fun k _ => by linarith [sq_nonneg (Z ω k + z k)]
      _ ≤ (2 * R) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          linarith [hZR ω]

/-- **The magnetization of one spin in a random sign field.** Let `W` stay within `R` of its mean
and let `∑ k, Z k ^ 2 ≤ R ^ 2`. The first two moments, over independent uniform signs `x`, of
`∫ sinh (W + ∑ k, x k Z k) / ∫ cosh (W + ∑ k, x k Z k)` are those of
`tanh (∫ W + √(∑ k, (∫ Z k) ^ 2) g)`, up to a constant `K = K(R)` times the mean square distances of
`W`, `∑ k, Z k ^ 2` and `∑ k, Z k Z' k` to arbitrary constants, plus the mean of
`∑ k, Z k ^ 4`. -/
theorem exists_const_abs_integral_pi_sign_pow_sub_integral_pow_tanh_le (R : ℝ) :
    ∃ K > 0, ∀ {κ : Type*} [Fintype κ] {𝓧 : Type*} [MeasurableSpace 𝓧] {γ : Measure 𝓧}
      [IsProbabilityMeasure γ] {W : 𝓧 → ℝ} {Z : 𝓧 → κ → ℝ}, AEMeasurable W γ → AEMeasurable Z γ →
      (∀ᵐ ω ∂γ, |W ω - ∫ ω', W ω' ∂γ| ≤ R) → (∀ᵐ ω ∂γ, ∑ k, Z ω k ^ 2 ≤ R ^ 2) →
      ∀ (μ ρ r : ℝ) (j : ℕ), j = 1 ∨ j = 2 →
      |∫ x, ((∫ ω, Real.sinh (W ω + ∑ k, ((x k : ℤ) : ℝ) * Z ω k) ∂γ) /
            ∫ ω, Real.cosh (W ω + ∑ k, ((x k : ℤ) : ℝ) * Z ω k) ∂γ) ^ j
            ∂(Measure.pi fun _ : κ => uniformOn (univ : Set ℤˣ)) -
          ∫ g, Real.tanh (∫ ω, W ω ∂γ + √(∑ k, (∫ ω, Z ω k ∂γ) ^ 2) * g) ^ j ∂gaussianReal 0 1| ≤
        K * (∫ ω, (W ω - μ) ^ 2 ∂γ + ∫ ω, (∑ k, Z ω k ^ 2 - ρ) ^ 2 ∂γ +
          ∫ p, (∑ k, Z p.1 k * Z p.2 k - r) ^ 2 ∂(γ.prod γ) + ∫ ω, ∑ k, Z ω k ^ 4 ∂γ) := by
  obtain ⟨K, hK, H⟩ := exists_const_abs_integral_pi_sign_pow_sub_le_of_forall R
  refine ⟨K, hK, ?_⟩
  intro κ _ 𝓧 _ γ _ W Z hW hZ hWR hZR μ ρ r j hj
  -- change the functions on a null set
  set w := ∫ ω, W ω ∂γ
  set G : Set 𝓧 := {ω | |W ω - w| ≤ R ∧ ∑ k, Z ω k ^ 2 ≤ R ^ 2}
  have hG : ∀ᵐ ω ∂γ, ω ∈ G := hWR.and hZR
  have hR0 : 0 ≤ R := by
    obtain ⟨ω, hω⟩ := hWR.exists
    exact (abs_nonneg _).trans hω
  set W' : 𝓧 → ℝ := fun ω => if ω ∈ G then W ω else w
  set Z' : 𝓧 → κ → ℝ := fun ω => if ω ∈ G then Z ω else 0
  have eW : ∀ᵐ ω ∂γ, W' ω = W ω := hG.mono fun ω hω => ite_eq_left hω
  have eZ : ∀ᵐ ω ∂γ, Z' ω = Z ω := hG.mono fun ω hω => ite_eq_left hω
  have ew : ∫ ω, W' ω ∂γ = w := integral_congr_ae eW
  have key := H (hW.congr (eW.mono fun ω hω => hω.symm)) (hZ.congr (eZ.mono fun ω hω => hω.symm))
    (fun ω => ?_) (fun ω => ?_) μ ρ r j hj
  · have hc {f : ℝ → (κ → ℝ) → ℝ} : ∫ ω, f (W' ω) (Z' ω) ∂γ = ∫ ω, f (W ω) (Z ω) ∂γ :=
      integral_congr_ae ((eW.and eZ).mono fun ω hω => by simp only [hω.1, hω.2])
    have h2 : ∫ p, (∑ k, Z' p.1 k * Z' p.2 k - r) ^ 2 ∂(γ.prod γ) =
        ∫ p, (∑ k, Z p.1 k * Z p.2 k - r) ^ 2 ∂(γ.prod γ) := by
      refine integral_congr_ae ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae eZ,
        Measure.quasiMeasurePreserving_snd.ae eZ] with p h1 h2
      simp only [h1, h2]
    have h3 (x : κ → ℤˣ) := hc (f := fun a b => Real.sinh (a + ∑ k, ((x k : ℤ) : ℝ) * b k))
    have h4 (x : κ → ℤˣ) := hc (f := fun a b => Real.cosh (a + ∑ k, ((x k : ℤ) : ℝ) * b k))
    have h5 (k : κ) := hc (f := fun _ b => b k)
    simp only [ew, h2, h3, h4, h5, hc (f := fun a _ => (a - μ) ^ 2),
      hc (f := fun _ b => (∑ k, b k ^ 2 - ρ) ^ 2), hc (f := fun _ b => ∑ k, b k ^ 4)] at key
    exact key
  · rw [ew]
    by_cases hω : ω ∈ G
    · simp only [W', ite_eq_left hω]
      exact hω.1
    · simp only [W', ite_eq_right hω, sub_self, abs_zero, hR0]
  · by_cases hω : ω ∈ G
    · simp only [Z', ite_eq_left hω]
      exact hω.2
    · simp only [Z', ite_eq_right hω]
      simp [sq_nonneg]

end ProbabilityTheory
