/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetricEquation
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.CoshParameter
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LipschitzBounds
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.TanhSecondMomentExpansion
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianTrigonometric
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EntropyStrongConvexity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EvenActivationInstability
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetryNecessity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakActivation
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.RSFixedPoint

/-!
# The Almeida–Thouless condition at every solution does not imply replica symmetry

If a constant path minimizes the variational formula of the Ising perceptron, then its value `q` and
the corresponding field `r` solve the two replica-symmetric equations, and the Almeida–Thouless
number of the solution is at most `1`. `AlmeidaThoulessCounterexample.lean` shows that the condition
at the best constant path is not sufficient. This file gives a stronger counterexample: the
replica-symmetric equations have only one solution, the number of this solution is smaller than `1`,
and still no constant path is a minimizer. So no condition that uses only the solutions of the
replica-symmetric equations and their Almeida–Thouless numbers characterizes replica symmetry.

The activation is `log (1 + ε φ)` for a small `ε` and the density is `ε⁻²`. By `WeakActivation.lean`
the second moments in the equations and in the criterion for replica symmetry are then close to
`S(t) = 𝔼 Φ'(√t Z)²`, where `Φ` is a smoothing of `φ`. For a trigonometric polynomial `φ` this is
`t + k t²` up to small errors, with `k` between `6 / 5` and `5 / 4`. The proof has two parts.

* For `r ≤ q + 5 q² / 4` and `q > 0` we have `𝔼 tanh² (z √r) < q`. So `(0, 0)` is the only solution.
* The entropy of the paths with the values `0` and `v` corresponds to the coefficient `1` of `t²`.
  So for `k > 1` the criterion for replica symmetry fails at `c = 0`. The proof uses `v = 1 / 20`.

## Main results

* `SpinGlasses.sub_sq_le_fieldSecondMoment_zero`: the lower bound `t - t²` in the entropy.
* `SpinGlasses.eq_zero_and_eq_zero_of_forall_mul_oneJumpSecondMoment_le`: the unique solution.
* `SpinGlasses.perceptronParisiValue_lt_const_of_forall_le`: no constant path is a minimizer.
* `SpinGlasses.exists_almeidaThouless_lt_one_and_unique_and_lt_const`: the counterexample.

## References

* No source is known for the counterexample. The Almeida–Thouless condition is from
  J. de Almeida and D. Thouless, *Stability of the Sherrington–Kirkpatrick solution of a spin glass
  model*, 1978.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ContDiff

namespace SpinGlasses

variable {s t : ℝ}

/-! ### The entropy -/

/-- **A lower bound of the second moment of the field without an external field:**
`t - t² ≤ γ(t)` for `γ = fieldSecondMoment 0` and `t ≥ 0`. -/
theorem sub_sq_le_fieldSecondMoment_zero {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 2 ≤ fieldSecondMoment 0 t := by
  rcases le_or_gt 1 t with h1 | h1
  · have := (fieldSecondMoment_sub_mem_Icc le_rfl le_rfl ht).1
    have h0 : 0 ≤ fieldSecondMoment 0 0 := by simp [fieldSecondMoment_self]
    nlinarith
  rw [fieldSecondMoment_of_le ht]
  simp only [Real.sqrt_zero, zero_mul, zero_add, sub_zero, integral_const, probReal_univ, one_smul]
  have hc : ∫ y, Real.cosh (√t * y) ∂gaussianReal 0 1 = Real.exp (t / 2) := by
    have h := integral_cosh_mul_add_gaussianReal (√t) 0
    simpa [Real.sq_sqrt ht] using h
  rw [integral_tilted_eq_div]
  simp only [Real.exp_log (Real.cosh_pos _), hc]
  have hci : Integrable (fun y => Real.cosh (√t * y)) (gaussianReal 0 1) :=
    .of_integral_ne_zero (by rw [hc]; positivity)
  have hii : Integrable (fun y => (Real.cosh (√t * y))⁻¹) (gaussianReal 0 1) :=
    .of_bound (by fun_prop) 1 (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (inv_nonneg.2 (Real.cosh_pos _).le)]
      exact inv_le_one_of_one_le₀ (Real.one_le_cosh _))
  have e (y : ℝ) : Real.tanh (√t * y) ^ 2 * Real.cosh (√t * y) =
      Real.cosh (√t * y) - (Real.cosh (√t * y))⁻¹ := by
    have := (Real.cosh_pos (√t * y)).ne'
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    linear_combination -Real.cosh_sq (√t * y)
  have hi (k : ℕ) (c : ℝ) := (TauCeti.integrable_pow_gaussianReal 0 1 k).const_mul c
  -- the bound on `1 / cosh`, integrated
  have hs : ∫ y, (Real.cosh (√t * y))⁻¹ ∂gaussianReal 0 1 ≤ 1 - t / 2 + 5 / 8 * t ^ 2 := by
    have h (y : ℝ) : (Real.cosh (√t * y))⁻¹ ≤ 1 + -(t / 2) * y ^ 2 + 5 / 24 * t ^ 2 * y ^ 4 := by
      refine (Real.inv_cosh_le_one_sub_add (√t * y)).trans_eq ?_
      have h2 : √t ^ 2 = t := Real.sq_sqrt ht
      linear_combination (-(1 / 2) * y ^ 2 + 5 / 24 * y ^ 4 * (√t ^ 2 + t)) * h2
    refine (integral_mono hii (((integrable_const _).add (hi 2 _)).add (hi 4 _)) h).trans_eq ?_
    rw [integral_add' ((integrable_const _).add (hi 2 _)) (hi 4 _),
      integral_add' (integrable_const _) (hi 2 _)]
    simp only [integral_const, integral_const_mul, probReal_univ, one_smul,
      integral_sq_gaussianReal_zero_one, integral_pow_four_gaussianReal_zero_one]
    ring
  simp only [e]
  rw [integral_sub hci hii, hc, le_div_iff₀ (Real.exp_pos _)]
  -- it remains to compare with the exponential
  have h4 := Real.exp_bound' (x := t / 2) (by positivity) (by linarith) (n := 3) (by norm_num)
  have h5 := Real.quadratic_le_exp_of_nonneg (x := t / 2) (by positivity)
  have h6 : 0 ≤ 1 - t + t ^ 2 := by nlinarith [sq_nonneg (t - 1 / 2)]
  nlinarith [mul_le_mul_of_nonneg_left h5 h6, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4]

/-! ### The function of the example -/

/-- A trigonometric polynomial with the frequencies `ν` and `2 ν`. The exponential factors
compensate for the smoothing by a standard Gaussian variable. -/
local notation "φ[" A ", " B ", " ν "]" => fun x : ℝ =>
  A * Real.exp (ν ^ 2 / 2) * Real.cos (ν * x) + B * (Real.exp (ν ^ 2 / 2) * Real.sin (ν * x) -
    Real.exp (2 * ν ^ 2) / 2 * Real.sin (2 * ν * x))

/-- The smoothing of the trigonometric polynomial. -/
private theorem integral_trigonometric_add_mul (A B ν : ℝ) (hs : s ≤ 1) :
    (fun x => ∫ y, φ[A, B, ν] (x + √(1 - s) * y) ∂gaussianReal 0 1) = fun x =>
      A * Real.exp (ν ^ 2 * s / 2) * Real.cos (ν * x) + B * (Real.exp (ν ^ 2 * s / 2) *
        Real.sin (ν * x) - Real.exp (2 * ν ^ 2 * s) / 2 * Real.sin (2 * ν * x)) := by
  funext x
  have hc (a b : ℝ) : Integrable (fun y => Real.cos (a + b * y)) (gaussianReal 0 1) :=
    .of_bound (by fun_prop) 1 (ae_of_all _ fun y => Real.abs_cos_le_one _)
  have hi (a b : ℝ) : Integrable (fun y => Real.sin (a + b * y)) (gaussianReal 0 1) :=
    .of_bound (by fun_prop) 1 (ae_of_all _ fun y => Real.abs_sin_le_one _)
  have h2 : √(1 - s) ^ 2 = 1 - s := Real.sq_sqrt (sub_nonneg.2 hs)
  have hj (a b c a' b' c' : ℝ) : Integrable (fun y => c * Real.sin (a + b * y) -
      c' * Real.sin (a' + b' * y)) (gaussianReal 0 1) :=
    ((hi a b).const_mul c).sub ((hi a' b').const_mul c')
  have hC a b := (integral_cos_and_integral_sin_add_mul_gaussianReal a b).1
  have hS a b := (integral_cos_and_integral_sin_add_mul_gaussianReal a b).2
  simp only [mul_add, ← mul_assoc]
  rw [integral_add ((hc _ _).const_mul _) ((hj _ _ _ _ _ _).const_mul _)]
  simp only [integral_const_mul]
  rw [integral_sub ((hi _ _).const_mul _) ((hi _ _).const_mul _)]
  simp only [integral_const_mul, hC, hS]
  have e1 : Real.exp (ν ^ 2 / 2) * Real.exp (-(ν * √(1 - s)) ^ 2 / 2) =
      Real.exp (ν ^ 2 * s / 2) := by
    rw [← Real.exp_add, mul_pow, h2]; ring_nf
  have e2 : Real.exp (2 * ν ^ 2) * Real.exp (-(2 * ν * √(1 - s)) ^ 2 / 2) =
      Real.exp (2 * ν ^ 2 * s) := by
    rw [← Real.exp_add, mul_pow, h2]; ring_nf
  rw [← e1, ← e2]
  ring

/-- The derivative of the smoothed trigonometric polynomial. -/
private theorem hasDerivAt_trigonometric (A B ν a b x : ℝ) :
    HasDerivAt (fun x => A * a * Real.cos (ν * x) + B * (a * Real.sin (ν * x) -
      b / 2 * Real.sin (2 * ν * x)))
      (ν * (-(A * a) * Real.sin (ν * x) + B * (a * Real.cos (ν * x) - b * Real.cos (2 * ν * x))))
      x := by
  have h (c : ℝ) : HasDerivAt (fun x => c * x) c x := by
    simpa using (hasDerivAt_id' x).const_mul c
  convert ((h ν).cos.const_mul (A * a)).add ((((h ν).sin.const_mul a).sub
    ((h (2 * ν)).sin.const_mul (b / 2))).const_mul B) using 1
  ring

/-- The second moment of the derivative of the smoothed trigonometric polynomial. -/
private theorem integral_sq_deriv_trigonometric (A B ν : ℝ) (hs : 0 ≤ s) :
    ∫ z, (ν * (-(A * Real.exp (ν ^ 2 * s / 2)) * Real.sin (ν * (√s * z)) +
      B * (Real.exp (ν ^ 2 * s / 2) * Real.cos (ν * (√s * z)) -
        Real.exp (2 * ν ^ 2 * s) * Real.cos (2 * ν * (√s * z))))) ^ 2 ∂gaussianReal 0 1 =
      ν ^ 2 * (A ^ 2 * Real.sinh (ν ^ 2 * s) + B ^ 2 * (Real.cosh (ν ^ 2 * s) -
        2 * Real.cosh (2 * (ν ^ 2 * s)) + Real.cosh (4 * (ν ^ 2 * s)))) := by
  have h2 : √s ^ 2 = s := Real.sq_sqrt hs
  set a := Real.exp (ν ^ 2 * s / 2) with ha
  set b := Real.exp (2 * ν ^ 2 * s) with hb
  have h := integral_sq_sin_add_cos_add_cos_gaussianReal (-(ν * A * a)) (ν * B * a) (-(ν * B * b))
    (ν * √s) (2 * ν * √s)
  have e1 : a ^ 2 * Real.exp (-(ν * √s) ^ 2) = 1 := by
    rw [ha, ← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_eq_one_iff]
    push_cast; linear_combination -ν ^ 2 * h2
  have e2 : a * b * Real.exp (-((ν * √s) ^ 2 + (2 * ν * √s) ^ 2) / 2) = 1 := by
    simp only [ha, hb, ← Real.exp_add, Real.exp_eq_one_iff]
    linear_combination -(5 / 2) * ν ^ 2 * h2
  have e3 : b ^ 2 * Real.exp (-(2 * ν * √s) ^ 2) = 1 := by
    rw [hb, ← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_eq_one_iff]
    push_cast; linear_combination -4 * ν ^ 2 * h2
  rw [show ν * √s * (2 * ν * √s) = 2 * (ν ^ 2 * s) by linear_combination 2 * ν ^ 2 * h2,
    show Real.sinh ((ν * √s) ^ 2) = Real.sinh (ν ^ 2 * s) by rw [mul_pow, h2],
    show Real.cosh ((ν * √s) ^ 2) = Real.cosh (ν ^ 2 * s) by rw [mul_pow, h2],
    show Real.cosh ((2 * ν * √s) ^ 2) = Real.cosh (4 * (ν ^ 2 * s)) by
      rw [mul_pow, h2]; ring_nf] at h
  refine (integral_congr_ae (ae_of_all _ fun z => ?_)).trans (h.trans ?_)
  · simp only [← mul_assoc]; ring
  linear_combination (ν ^ 2 * A ^ 2 * Real.sinh (ν ^ 2 * s) +
    ν ^ 2 * B ^ 2 * Real.cosh (ν ^ 2 * s)) * e1 -
    2 * ν ^ 2 * B ^ 2 * Real.cosh (2 * (ν ^ 2 * s)) * e2 +
    ν ^ 2 * B ^ 2 * Real.cosh (4 * (ν ^ 2 * s)) * e3

/-- The combination of `cosh` in the second moment as a polynomial in `cosh u - 1`. -/
private theorem cosh_sub_two_mul_cosh_add_cosh {u k : ℝ} (hk : Real.cosh u = 1 + k) :
    Real.cosh u - 2 * Real.cosh (2 * u) + Real.cosh (4 * u) =
      8 * k ^ 4 + 32 * k ^ 3 + 36 * k ^ 2 + 9 * k := by
  have h (v : ℝ) : Real.cosh (2 * v) = 2 * Real.cosh v ^ 2 - 1 := by
    rw [Real.cosh_two_mul, Real.sinh_sq]; ring
  rw [show 4 * u = 2 * (2 * u) by ring, h (2 * u), h u, hk]
  ring

/-- The combination of `cosh` in the second moment is at least `9 u² / 2`. -/
private theorem nine_halves_mul_sq_le_cosh_sub_add (u : ℝ) :
    9 / 2 * u ^ 2 ≤ Real.cosh u - 2 * Real.cosh (2 * u) + Real.cosh (4 * u) := by
  have h : 1 + u ^ 2 / 2 ≤ Real.cosh u := by
    linarith [Real.one_add_sq_div_two_add_le_cosh u, show 0 ≤ u ^ 4 / 24 by positivity]
  obtain ⟨k, hk⟩ : ∃ k, Real.cosh u = 1 + k := ⟨Real.cosh u - 1, by ring⟩
  rw [cosh_sub_two_mul_cosh_add_cosh hk]
  rw [hk] at h
  have hk0 : 0 ≤ k := by linarith [sq_nonneg u]
  nlinarith [pow_nonneg hk0 2, pow_nonneg hk0 3, pow_nonneg hk0 4]

/-- For small `u` the combination of `cosh` is at most a constant close to `9 / 2` times `u²`. -/
private theorem cosh_sub_add_le_and_cosh_le {u : ℝ} (hu : |u| ≤ 1 / 100) :
    Real.cosh u - 2 * Real.cosh (2 * u) + Real.cosh (4 * u) ≤ 181 / 40 * u ^ 2 ∧
      Real.cosh u ≤ 1 + 1 / 10000 := by
  have hy : u ^ 2 ≤ 1 / 10000 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg u) hu 2).trans (by norm_num)
  have h : Real.cosh u ≤ 1 + u ^ 2 / 2 * (1 + 1 / 10000) := by
    refine (Real.cosh_le_exp_half_sq u).trans ?_
    have h1 := Real.exp_bound_div_one_sub_of_interval (x := u ^ 2 / 2) (by positivity) (by linarith)
    refine h1.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg u]
  have h1 := Real.one_le_cosh u
  obtain ⟨k, hk⟩ : ∃ k, Real.cosh u = 1 + k := ⟨Real.cosh u - 1, by ring⟩
  rw [cosh_sub_two_mul_cosh_add_cosh hk]
  rw [hk] at h h1 ⊢
  have hk0 : 0 ≤ k := by linarith
  have hk1 : k ≤ 1 / 10000 := by linarith
  refine ⟨?_, by linarith⟩
  have h2 : k ^ 2 ≤ k / 10000 := by nlinarith
  have h3 : k ^ 3 ≤ k / 10000 := by nlinarith [mul_le_mul_of_nonneg_left h2 hk0]
  have h4 : k ^ 4 ≤ k / 10000 := by nlinarith [mul_le_mul_of_nonneg_left h3 hk0]
  nlinarith

/-- The second moment `𝔼 Φ'(√s Z)²` of the example: `A = 9998 / 100`, `B = 518`, `ν = 1 / 10`. -/
local notation "S[" s "]" => (1 / 10 : ℝ) ^ 2 * ((9998 / 100 : ℝ) ^ 2 *
  Real.sinh ((1 / 10) ^ 2 * s) +
  (518 : ℝ) ^ 2 * (Real.cosh ((1 / 10) ^ 2 * s) - 2 * Real.cosh (2 * ((1 / 10) ^ 2 * s)) +
    Real.cosh (4 * ((1 / 10) ^ 2 * s))))

/-- The second moment of the example is between `s + 6 s² / 5` and `s + 5 s² / 4`, up to a small
error in the lower bound. -/
private theorem secondMoment_bounds (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    S[s] / (1 - 1 / 10 ^ 5) ^ 2 ≤ s + 5 / 4 * s ^ 2 ∧
      9995 / 10000 * s + 6 / 5 * s ^ 2 ≤ S[s] / (1 + 1 / 10 ^ 5) ^ 2 := by
  set u := (1 / 10 : ℝ) ^ 2 * s with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : |u| ≤ 1 / 100 := by rw [abs_of_nonneg hu0]; linarith
  obtain ⟨h1, h2⟩ := cosh_sub_add_le_and_cosh_le hu1
  have h3 := nine_halves_mul_sq_le_cosh_sub_add u
  have h4 := Real.self_le_sinh_iff.2 hu0
  have h5 : Real.sinh u ≤ u * (1 + 1 / 10000) := by
    have h := Real.abs_sinh_le_abs_mul_cosh u
    rw [abs_of_nonneg hu0, abs_of_nonneg (Real.sinh_nonneg_iff.2 hu0)] at h
    exact h.trans (mul_le_mul_of_nonneg_left h2 hu0)
  have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
  rw [hu] at h1 h3 h4 h5
  rw [← hu] at h1 h3 h4 h5
  have hu2 : u ^ 2 = s ^ 2 / 10000 := by rw [hu]; ring
  rw [hu2] at h1 h3
  have hu3 : u = s / 100 := by rw [hu]; ring
  rw [div_le_iff₀ (by norm_num), le_div_iff₀ (by norm_num)]
  constructor <;> nlinarith

/-! ### The criterion fails at `c = 0` -/

/-- The strict inequality that contradicts the criterion for replica symmetry at `c = 0` and
`v = 1 / 20`. -/
theorem lt_integral_fieldSecondMoment_zero (ht : 0 ≤ t) :
    t * (1 / 20) - (9995 / 10000 * (1 / 20) ^ 2 / 2 + 6 / 5 * (1 / 20) ^ 3 / 3) <
      ∫ s in (0 : ℝ)..t, fieldSecondMoment 0 s := by
  have hint {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
      IntervalIntegrable (fieldSecondMoment 0) volume a b :=
    ((continuousOn_fieldSecondMoment le_rfl).mono fun x (hx : x ∈ uIcc a b) =>
      (le_min ha hb).trans hx.1).intervalIntegrable
  have h1 {t : ℝ} (ht : 0 ≤ t) :
      t ^ 2 / 2 - t ^ 3 / 3 ≤ ∫ s in (0 : ℝ)..t, fieldSecondMoment 0 s := by
    have h := intervalIntegral.integral_mono_on ht
      ((by fun_prop : Continuous fun s : ℝ => s - s ^ 2).intervalIntegrable _ _)
      (hint le_rfl ht) fun s hs => sub_sq_le_fieldSecondMoment_zero hs.1
    rw [intervalIntegral.integral_sub (by simp) (by simp), integral_id, integral_pow] at h
    norm_num at h
    linarith
  rcases le_or_gt t (1 / 2) with h | h
  · refine lt_of_lt_of_le ?_ (h1 ht)
    have h2 := mul_nonneg (sq_nonneg (t - 528 / 10000))
      (show 0 ≤ 1 / 2 - 528 / 10000 * 2 / 3 - t / 3 by linarith)
    nlinarith
  · have h2 : 1 / 4 * (t - 1 / 2) ≤ ∫ s in (1 / 2 : ℝ)..t, fieldSecondMoment 0 s := by
      have h3 := intervalIntegral.integral_mono_on h.le (f := fun _ => (1 / 4 : ℝ)) (by simp)
        (hint (by norm_num) ht) fun s hs => by
          have h4 := (fieldSecondMoment_sub_mem_Icc le_rfl (by norm_num) hs.1).1
          have h5 := sub_sq_le_fieldSecondMoment_zero (t := 1 / 2) (by norm_num)
          linarith
      simpa [mul_comm] using h3
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2)) (hint (by norm_num) ht)]
    have h3 := h1 (t := 1 / 2) (by norm_num)
    linarith

variable {f : ℝ → ℝ} {α C D : ℝ}

/-! ### The two consequences for the perceptron -/

/-- **Only the trivial solution.** Suppose that the second moment `g` satisfies
`α g(c) ≤ c + 5 c² / 4` for `c ∈ [0, 1]`. Then `(0, 0)` is the only possible solution of the two
replica-symmetric equations `q = 𝔼 tanh² (z √r)` and `r = α g(q)` with `r ≥ 0`. -/
theorem eq_zero_and_eq_zero_of_forall_mul_oneJumpSecondMoment_le
    (h : ∀ c ∈ Icc (0 : ℝ) 1, α * oneJumpSecondMoment f 1 c c ≤ c + 5 / 4 * c ^ 2) {q r : ℝ}
    (hr : 0 ≤ r) (hq : q = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1)
    (hr' : r = α * oneJumpSecondMoment f 1 q q) : q = 0 ∧ r = 0 := by
  have hq0 : q ∈ Icc (0 : ℝ) 1 := hq ▸ integral_tanh_sq_sqrt_mem_Icc r
  have h1 := h q hq0
  rw [← hr'] at h1
  rcases hq0.1.eq_or_lt with h0 | h0
  · subst h0
    exact ⟨rfl, le_antisymm (by simpa using h1) hr⟩
  · exact absurd hq.symm (integral_tanh_sq_sqrt_lt_of_le h0 hr h1).ne

/-- **No constant minimizer.** Let `f` be measurable with bounded oscillation and let `α ≥ 0`.
Suppose that `α g(c) ≤ c + 5 c² / 4` for the second moment `g` at the constant paths, and that
the second moment after the jump at `0` satisfies `α g₀(t) ≥ 0.9995 t + 6 t² / 5` on `[0, 1]`. Then
the value of the variational formula is smaller than the value at each constant path. The first
bound excludes the constant paths `c > 0`, the second one the path `0`. -/
theorem perceptronParisiValue_lt_const_of_forall_le (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (hα : 0 ≤ α)
    (h : ∀ c ∈ Icc (0 : ℝ) 1, α * oneJumpSecondMoment f 1 c c ≤ c + 5 / 4 * c ^ 2)
    (h' : ∀ t ∈ Icc (0 : ℝ) 1, 9995 / 10000 * t + 6 / 5 * t ^ 2 ≤ α * oneJumpSecondMoment f 1 0 t)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : (perceptronParisiValue f α : EReal) <
      ((α * stepPathRecursion f 1 1 (fun p => p) κ[c] : ℝ) : EReal) +
        isingEntropy (stepPath 1 (fun p => p) κ[c]) := by
  have hO := isBigO_of_oscillation hC
  have hle {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :=
    perceptronParisiValue_le_stepPathRecursion_add_isingEntropy hf hO hα
      (isStepPath_const hv.1) (by simpa using hv.2)
  refine lt_of_le_of_ne (hle hc) fun heq => ?_
  rcases hc.2.eq_or_lt with rfl | hc1
  · rw [isingEntropy_const_one, EReal.coe_add_top] at heq
    exact EReal.coe_ne_top _ heq
  obtain ⟨r, hcr, hr⟩ := exists_integral_tanh_sq_sqrt_eq ⟨hc.1, hc1⟩
  have hr0 := hc.1.trans hcr
  have e := eq_mul_oneJumpSecondMoment_of_forall_const_le hf hC hr0 (.inr hα) hr.symm
    fun v hv => heq ▸ hle ⟨hv.1, hv.2.le⟩
  obtain ⟨rfl, rfl⟩ := eq_zero_and_eq_zero_of_forall_mul_oneJumpSecondMoment_le h hr0 hr.symm e
  obtain ⟨t, ht, h1⟩ := forall_exists_le_of_perceptronParisiValue_eq_const hf hC hα le_rfl hr.symm
    heq (1 / 20) ⟨by norm_num, by norm_num⟩
  have h2 : 9995 / 10000 * (1 / 20) ^ 2 / 2 + 6 / 5 * (1 / 20) ^ 3 / 3 ≤
      α * ∫ s in (0 : ℝ)..1 / 20, oneJumpSecondMoment f 1 0 s := by
    rw [← intervalIntegral.integral_const_mul]
    have h3 := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := 1 / 20) (by norm_num)
      ((by fun_prop : Continuous fun t : ℝ =>
        9995 / 10000 * t + 6 / 5 * t ^ 2).intervalIntegrable _ _)
      (((continuousOn_oneJumpSecondMoment_of_oscillation hf hC (c := 0) (T := 1 / 20)
        ⟨le_rfl, by norm_num⟩ (by norm_num)).mono (by
          rw [uIcc_of_le (by norm_num)])).intervalIntegrable.const_mul α)
      fun s hs => h' s ⟨hs.1, hs.2.trans (by norm_num)⟩
    refine le_trans (le_of_eq ?_) h3
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun t : ℝ => 9995 / 10000 * t).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t : ℝ => 6 / 5 * t ^ 2).intervalIntegrable _ _)]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
      integral_pow]
    norm_num
  linarith [lt_integral_fieldSecondMoment_zero ht]

/-! ### The example -/

/-- The function `φ` of the example. -/
local notation "φ₀" => φ[(9998 / 100 : ℝ), (518 : ℝ), (1 / 10 : ℝ)]

/-- The activation `log (1 + ε φ)` of the example, for `ε = 10⁻⁸`. -/
local notation "f₀" => fun x : ℝ => Real.log (1 + 1 / 10 ^ 8 * φ₀ x)

/-- The perturbation `ε φ` is small. -/
private theorem abs_example_le (x : ℝ) : |1 / 10 ^ 8 * φ₀ x| ≤ 1 / 10 ^ 5 := by
  have h1 : Real.exp ((1 / 10) ^ 2 / 2) ≤ 101 / 100 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have h2 : Real.exp (2 * (1 / 10) ^ 2) ≤ 103 / 100 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have h (a c M : ℝ) (ha : 0 ≤ a) (haM : a ≤ M) (hc : |c| ≤ 1) : |a * c| ≤ M := by
    rw [abs_mul, abs_of_nonneg ha]
    exact (mul_le_of_le_one_right ha hc).trans haM
  have h3 := abs_le.1 (h _ _ _ (Real.exp_pos _).le h1 (Real.abs_cos_le_one (1 / 10 * x)))
  have h4 := abs_le.1 (h _ _ _ (Real.exp_pos _).le h1 (Real.abs_sin_le_one (1 / 10 * x)))
  have h5 := abs_le.1 (h _ _ _ (Real.exp_pos _).le h2 (Real.abs_sin_le_one (2 * (1 / 10) * x)))
  rw [abs_le]
  constructor <;> linarith

/-- The smoothing of `φ` is differentiable with a bounded derivative of known second moment. -/
private theorem example_smoothing (hs : s ≤ 1) :
    (Differentiable ℝ fun x => ∫ y, φ₀ (x + √(1 - s) * y) ∂gaussianReal 0 1) ∧
      (∃ D, ∀ x, |deriv (fun x => ∫ y, φ₀ (x + √(1 - s) * y) ∂gaussianReal 0 1) x| ≤ D) ∧
      (0 ≤ s → ∫ z, deriv (fun x => ∫ y, φ₀ (x + √(1 - s) * y) ∂gaussianReal 0 1) (√s * z) ^ 2
        ∂gaussianReal 0 1 = S[s]) := by
  rw [integral_trigonometric_add_mul _ _ _ hs]
  have h x := hasDerivAt_trigonometric (9998 / 100) 518 (1 / 10) (Real.exp ((1 / 10) ^ 2 * s / 2))
    (Real.exp (2 * (1 / 10) ^ 2 * s)) x
  refine ⟨fun x => (h x).differentiableAt, ⟨|(1 / 10 : ℝ)| *
    (|(9998 / 100 : ℝ) * Real.exp ((1 / 10) ^ 2 * s / 2)| + |(518 : ℝ)| *
      (|Real.exp ((1 / 10) ^ 2 * s / 2)| + |Real.exp (2 * (1 / 10) ^ 2 * s)|)), fun x => ?_⟩,
    fun hs0 => ?_⟩
  · have hm (a : ℝ) {c : ℝ} (hc : |c| ≤ 1) : |a * c| ≤ |a| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hc
    rw [(h x).deriv, abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
    · rw [neg_mul, abs_neg]; exact hm _ (Real.abs_sin_le_one _)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
        (add_le_add (hm _ (Real.abs_cos_le_one _)) (hm _ (Real.abs_cos_le_one _)))) (abs_nonneg _)
  · simp only [(h _).deriv]
    exact integral_sq_deriv_trigonometric _ _ _ hs0

/-- The second moments of the example, at the density `10¹⁶`. -/
private theorem example_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    10 ^ 16 * oneJumpSecondMoment f₀ 1 t t ≤ t + 5 / 4 * t ^ 2 ∧
      9995 / 10000 * t + 6 / 5 * t ^ 2 ≤ 10 ^ 16 * oneJumpSecondMoment f₀ 1 0 t := by
  obtain ⟨h1, ⟨D, hD⟩, h2⟩ := example_smoothing ht.2
  have h {c : ℝ} (hc : 0 ≤ c) (hct : c ≤ t) := oneJumpSecondMoment_log_one_add_mul_mem_Icc
    (by fun_prop : Measurable φ₀) (by norm_num) abs_example_le hc hct h1 hD
  rw [h2 ht.1] at h
  obtain ⟨h5, h6⟩ := secondMoment_bounds ht.1 ht.2
  refine ⟨(mul_le_mul_of_nonneg_left (h ht.1 le_rfl).2 (by positivity)).trans
    (le_of_eq_of_le ?_ h5), h6.trans (le_of_eq_of_le ?_
      (mul_le_mul_of_nonneg_left (h le_rfl ht.1).1 (by positivity)))⟩ <;> ring

/-- The activation is smooth and bounded with a bounded derivative. -/
private theorem example_regular :
    ContDiff ℝ ∞ f₀ ∧ (∀ x, |f₀ x| ≤ 1) ∧ ∃ D, ∀ x, |deriv f₀ x| ≤ D := by
  have hφ : ContDiff ℝ ∞ φ₀ := by fun_prop
  have hp (x : ℝ) : 1 / 2 ≤ 1 + 1 / 10 ^ 8 * φ₀ x := by
    linarith [(abs_le.1 (abs_example_le x)).1]
  have hpos (x : ℝ) : 0 < 1 + 1 / 10 ^ 8 * φ₀ x := one_half_pos.trans_le (hp x)
  refine ⟨(contDiff_const.add (contDiff_const.mul hφ)).log fun x => (hpos x).ne',
    fun x => ?_, ?_⟩
  · have h := abs_le.1 (abs_example_le x)
    have h1 := Real.log_le_sub_one_of_pos (hpos x)
    have h2 := Real.one_sub_inv_le_log_of_pos (hpos x)
    have h3 := inv_anti₀ (by norm_num) (hp x)
    rw [abs_le]
    constructor <;> linarith
  · obtain ⟨h1, ⟨D, hD⟩, -⟩ := example_smoothing (s := 1) le_rfl
    simp only [sub_self, Real.sqrt_zero, zero_mul, add_zero, integral_const, probReal_univ,
      one_smul] at h1 hD
    refine ⟨2 * (1 / 10 ^ 8 * D), fun x => ?_⟩
    rw [((((h1 x).hasDerivAt.const_mul (1 / 10 ^ 8)).const_add 1).log (hpos x).ne').deriv,
      abs_div, abs_of_pos (hpos x), div_le_iff₀ (hpos x)]
    rw [abs_mul, abs_of_pos (by positivity)]
    have hD0 := (abs_nonneg _).trans (hD x)
    nlinarith [hD x, mul_le_mul_of_nonneg_left (hp x) hD0]

/-- The curvature of the smoothed activation at `0`. -/
private theorem example_deriv_deriv :
    deriv (deriv fun x => Real.log (∫ y, Real.exp (f₀ (x + √(1 - 0) * y)) ∂gaussianReal 0 1)) 0 =
      -(1 / 10 ^ 8 * (9998 / 10000)) / (1 + 1 / 10 ^ 8 * (9998 / 100)) := by
  have hm : Measurable φ₀ := by fun_prop
  obtain ⟨h1, -, -⟩ := example_smoothing zero_le_one
  have h x := hasDerivAt_trigonometric (9998 / 100) 518 (1 / 10) (Real.exp ((1 / 10) ^ 2 * 0 / 2))
    (Real.exp (2 * (1 / 10) ^ 2 * 0)) x
  have h2 := h 0
  simp only [mul_zero, zero_div, Real.exp_zero, mul_one, one_mul] at h2
  have hl (c : ℝ) : HasDerivAt (fun x => c * x) c 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul c
  have h3 := ((((hl (1 / 10)).sin.const_mul (-(9998 / 100))).add (((hl (1 / 10)).cos.sub
    (hl (2 * (1 / 10))).cos).const_mul 518)).const_mul (1 / 10)).const_mul (1 / 10 ^ 8)
  have h4 := h3.div ((h2.const_mul (1 / 10 ^ 8)).const_add 1) (by norm_num)
  refine (congrArg (deriv · 0) (funext fun x => ?_)).trans (h4.congr_deriv ?_).deriv
  · rw [deriv_log_integral_exp_log_one_add_mul hm (by norm_num) abs_example_le h1,
      integral_trigonometric_add_mul _ _ _ zero_le_one, (h x).deriv,
      congrFun (integral_trigonometric_add_mul (9998 / 100) 518 (1 / 10) zero_le_one) x]
    simp
  · norm_num

/-- **The Almeida–Thouless condition at every solution does not imply replica symmetry.** There are
a smooth bounded activation `f` with a bounded derivative and a density `α > 0` with the following
properties. The two replica-symmetric equations `q = 𝔼 tanh² (z √r)` and `r = α ρ(q)`, for
`ρ = perceptronRhat f` and `r ≥ 0`, have the unique solution `(0, 0)`. Its Almeida–Thouless number
`α 𝔼 F''(√q z)² 𝔼 (1 - tanh² (z √r))²` is smaller than `1`. But the value of the variational formula
of the Ising perceptron is strictly smaller than the value at every constant path `c ∈ [0, 1]`. -/
theorem exists_almeidaThouless_lt_one_and_unique_and_lt_const :
    ∃ (f : ℝ → ℝ) (α D : ℝ), 0 < α ∧ ContDiff ℝ ∞ f ∧ (∀ x, |f x| ≤ 1) ∧ (∀ x, |deriv f x| ≤ D) ∧
      (∀ q r, (0 ≤ r ∧ q = (∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) ∧
        r = α * perceptronRhat f q) ↔ q = 0 ∧ r = 0) ∧
      α * (∫ z, deriv (deriv fun x => Real.log (∫ y, Real.exp (f (x + √(1 - 0) * y))
        ∂gaussianReal 0 1)) (√0 * z) ^ 2 ∂gaussianReal 0 1) *
          (∫ z, (1 - Real.tanh (z * √0) ^ 2) ^ 2 ∂gaussianReal 0 1) < 1 ∧
      ∀ c ∈ Icc (0 : ℝ) 1, (perceptronParisiValue f α : EReal) <
        ((α * stepPathRecursion f 1 1 (fun p => p) κ[c] : ℝ) : EReal) +
          isingEntropy (stepPath 1 (fun p => p) κ[c]) := by
  obtain ⟨h1, h2, D, hD⟩ := example_regular
  have hosc (x y : ℝ) : |f₀ x - f₀ y| ≤ 2 * (1 + |x - y|) := by
    linarith [abs_sub (f₀ x) (f₀ y), h2 x, h2 y, abs_nonneg (x - y)]
  have hR (q : ℝ) := oneJumpSecondMoment_self_eq_perceptronRhat (h1.differentiable (by simp)) hD q
  refine ⟨f₀, 10 ^ 16, D, by positivity, h1, h2, hD, fun q r => ⟨fun h => ?_, ?_⟩, ?_, fun c hc =>
    perceptronParisiValue_lt_const_of_forall_le h1.continuous.measurable hosc (by positivity)
      (fun c hc => (example_bounds hc).1) (fun c hc => (example_bounds hc).2) hc⟩
  · exact eq_zero_and_eq_zero_of_forall_mul_oneJumpSecondMoment_le
      (fun c hc => (example_bounds hc).1) h.1 h.2.1 (by rw [hR]; exact h.2.2)
  · rintro ⟨rfl, rfl⟩
    refine ⟨le_rfl, by simp, ?_⟩
    have h3 := (example_bounds (t := 0) ⟨le_rfl, zero_le_one⟩).1
    have h4 := oneJumpSecondMoment_nonneg f₀ 1 0 0
    rw [← hR]
    linarith
  · simp only [Real.sqrt_zero, zero_mul, mul_zero, Real.tanh_zero, integral_const, probReal_univ,
      one_smul, example_deriv_deriv]
    norm_num

end SpinGlasses
