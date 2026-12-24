/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianMomentBound
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# The Gaussian mean and the tilted mean of a squared derivative

Let `V` be a function with `|V'| ≤ D` and `|V''| ≤ L`, and let `y` be a standard Gaussian variable.
This file compares the mean of `V'(z + s y) ^ 2` for the Gaussian law and for the Gaussian law with
the additional density proportional to `exp V(z + s y)`. The difference is at most
`4 L s² 𝔼 V'(z + s y) ^ 2`, up to an error of order `s³`. The main term contains the second moment
of `V'` and not its supremum `D`; only the error term depends on `D`.

The proof is a first-order expansion at `z`: the two factors `V'(z + s y) ^ 2 - V'(z) ^ 2` and
`exp (V(z + s y) - V(z)) - 1` are at most `2 L |V'(z)| s |y|` and `|V'(z)| s |y|`, up to terms of
order `s²`.

## Main results

* `ProbabilityTheory.exists_integral_sq_deriv_sub_integral_tilted_le`: the comparison, with an error
  constant that depends on `D` and `L` only.
-/

@[expose] public section

open MeasureTheory Set

namespace ProbabilityTheory

/-- The first-order bound of the exponential function, with an error of second order. -/
theorem _root_.Real.abs_exp_sub_one_le_abs_add_sq_mul_exp (u : ℝ) :
    |Real.exp u - 1| ≤ |u| + u ^ 2 * Real.exp |u| := by
  have h1 := Real.add_one_le_exp u
  rcases le_total 0 u with hu | hu
  · have h2 : Real.exp u - 1 ≤ u * Real.exp u := by
      have h3 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h3
      linarith
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hu]
    linarith [mul_le_mul_of_nonneg_left h2 hu]
  · rw [abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 hu]), abs_of_nonpos hu]
    linarith [mul_nonneg (sq_nonneg u) (Real.exp_pos (-u)).le]

/-- **The covariance of two small random variables.** If `|X| ≤ s a θ + s² R` and
`|Y| ≤ s b θ + s² R`, and the first two moments of `θ ≥ 0` are at most `1`, then the covariance of
`X` and `Y` is at most `2 s² a b`, up to an error of order `s³`. -/
private theorem integral_mul_integral_sub_integral_mul_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X Y θ R : Ω → ℝ} {a b s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hR : ∀ ω, 0 ≤ R ω)
    (hX : ∀ ω, |X ω| ≤ s * a * θ ω + s ^ 2 * R ω) (hY : ∀ ω, |Y ω| ≤ s * b * θ ω + s ^ 2 * R ω)
    (hθi : Integrable θ μ) (hθi2 : Integrable (fun ω => θ ω ^ 2) μ) (hRi : Integrable R μ)
    (hRi2 : Integrable (fun ω => R ω ^ 2) μ) (hθR : Integrable (fun ω => θ ω * R ω) μ)
    (hθ1 : ∫ ω, θ ω ∂μ ≤ 1) (hθ2 : ∫ ω, θ ω ^ 2 ∂μ ≤ 1) :
    (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ) - ∫ ω, X ω * Y ω ∂μ ≤ 2 * s ^ 2 * (a * b) +
      s ^ 3 * ((a + b) * (∫ ω, R ω ∂μ) + (∫ ω, R ω ∂μ) ^ 2 +
        ((a + b) * (∫ ω, θ ω * R ω ∂μ) + ∫ ω, R ω ^ 2 ∂μ)) := by
  have hJ : 0 ≤ ∫ ω, R ω ∂μ := integral_nonneg hR
  have hJ2 : 0 ≤ ∫ ω, R ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  have hs4 : s ^ 4 ≤ s ^ 3 := pow_le_pow_of_le_one hs.1 hs.2 (by norm_num)
  have hs0 := hs.1
  have h1 {Z : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c) (hZ : ∀ ω, |Z ω| ≤ s * c * θ ω + s ^ 2 * R ω) :
      |∫ ω, Z ω ∂μ| ≤ s * c + s ^ 2 * ∫ ω, R ω ∂μ := by
    have h := norm_integral_le_of_norm_le (f := Z)
      (g := fun ω => s * c * θ ω + s ^ 2 * R ω)
      ((hθi.const_mul (s * c)).add (hRi.const_mul (s ^ 2))) (ae_of_all _ hZ)
    rw [Real.norm_eq_abs, integral_add (hθi.const_mul _) (hRi.const_mul _), integral_const_mul,
      integral_const_mul] at h
    linarith [mul_le_mul_of_nonneg_left hθ1 (mul_nonneg hs0 hc)]
  have h2 : -∫ ω, X ω * Y ω ∂μ ≤ s ^ 2 * (a * b) + s ^ 3 * ((a + b) * (∫ ω, θ ω * R ω ∂μ)) +
      s ^ 4 * ∫ ω, R ω ^ 2 ∂μ := by
    have i1 := hθi2.const_mul (s ^ 2 * (a * b))
    have i2 := hθR.const_mul (s ^ 3 * (a + b))
    have i3 := hRi2.const_mul (s ^ 4)
    have i12 : Integrable (fun ω => s ^ 2 * (a * b) * θ ω ^ 2 + s ^ 3 * (a + b) * (θ ω * R ω)) μ :=
      i1.add i2
    have h := norm_integral_le_of_norm_le (f := fun ω => X ω * Y ω) (g := fun ω =>
      s ^ 2 * (a * b) * θ ω ^ 2 + s ^ 3 * (a + b) * (θ ω * R ω) + s ^ 4 * R ω ^ 2) (i12.add i3)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_mul]
        refine (mul_le_mul (hX ω) (hY ω) (abs_nonneg _)
          ((abs_nonneg _).trans (hX ω))).trans_eq ?_
        ring)
    rw [Real.norm_eq_abs, integral_add i12 i3, integral_add i1 i2, integral_const_mul,
      integral_const_mul, integral_const_mul] at h
    linarith [neg_abs_le (∫ ω, X ω * Y ω ∂μ),
      mul_le_mul_of_nonneg_left hθ2 (mul_nonneg (sq_nonneg s) (mul_nonneg ha hb))]
  have h3 := (le_abs_self _).trans_eq (abs_mul (∫ ω, X ω ∂μ) (∫ ω, Y ω ∂μ))
  have h4 := mul_le_mul (h1 ha hX) (h1 hb hY) (abs_nonneg _) ((abs_nonneg _).trans (h1 ha hX))
  linarith [mul_le_mul_of_nonneg_right hs4 (sq_nonneg (∫ ω, R ω ∂μ)),
    mul_le_mul_of_nonneg_right hs4 hJ2]

/-- The increments of a function and of its derivative, for a bounded second derivative. -/
private theorem abs_deriv_sub_le_and_abs_sub_le {V : ℝ → ℝ} {L : ℝ} (hV : Differentiable ℝ V)
    (hV' : Differentiable ℝ (deriv V)) (hL : ∀ x, |deriv (deriv V) x| ≤ L) (z x : ℝ) :
    |deriv V x - deriv V z| ≤ L * |x - z| ∧
      |V x - V z| ≤ (|deriv V z| + L * |x - z|) * |x - z| := by
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have hd (x : ℝ) : |deriv V x - deriv V z| ≤ L * |x - z| := by
    have h := (Differentiable.lipschitzWith_of_abs_deriv_le hV' hL).dist_le_mul x z
    rwa [Real.coe_toNNReal L hL0] at h
  refine ⟨hd x, (convex_uIcc z x).norm_image_sub_le_of_norm_deriv_le (f := V)
    (C := |deriv V z| + L * |x - z|) (fun y _ => hV y) (fun y hy => ?_) left_mem_uIcc
    right_mem_uIcc⟩
  have h3 : |y - z| ≤ |x - z| := by
    simpa [abs_sub_comm] using abs_sub_left_of_mem_uIcc hy
  rw [Real.norm_eq_abs]
  linarith [abs_sub_abs_le_abs_sub (deriv V y) (deriv V z), hd y,
    mul_le_mul_of_nonneg_left h3 hL0]

/-- The two first-order expansions at the point `z`. -/
private theorem abs_sq_deriv_sub_le_and_abs_exp_sub_one_le {V : ℝ → ℝ} {D L : ℝ}
    (hV : Differentiable ℝ V) (hD : ∀ x, |deriv V x| ≤ D) (hV' : Differentiable ℝ (deriv V))
    (hL : ∀ x, |deriv (deriv V) x| ≤ L) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (z y : ℝ) :
    |deriv V (z + s * y) ^ 2 - deriv V z ^ 2| ≤ s * (2 * L * |deriv V z|) * |y| +
        s ^ 2 * (2 * (L ^ 2 + L + D ^ 2) * Real.exp ((D + 1) * |y|)) ∧
      |Real.exp (V (z + s * y) - V z) - 1| ≤ s * |deriv V z| * |y| +
        s ^ 2 * (2 * (L ^ 2 + L + D ^ 2) * Real.exp ((D + 1) * |y|)) := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have hsy : |s * y| = s * |y| := by rw [abs_mul, abs_of_nonneg hs.1]
  have hsy0 : 0 ≤ s * |y| := mul_nonneg hs.1 (abs_nonneg y)
  have hy : y ^ 2 * Real.exp (D * |y|) ≤ 2 * Real.exp ((D + 1) * |y|) := by
    have h := Real.quadratic_le_exp_of_nonneg (abs_nonneg y)
    rw [sq_abs] at h
    rw [show (D + 1) * |y| = |y| + D * |y| by ring, Real.exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg y]) (Real.exp_pos _).le
  have hy' : y ^ 2 ≤ 2 * Real.exp ((D + 1) * |y|) :=
    (le_mul_of_one_le_right (sq_nonneg y) (Real.one_le_exp (by positivity))).trans hy
  -- the increments of `V'` and of `V`
  obtain ⟨h1, h2⟩ := abs_deriv_sub_le_and_abs_sub_le hV hV' hL z (z + s * y)
  rw [add_sub_cancel_left, hsy] at h1 h2
  have h3 : |V (z + s * y) - V z| ≤ D * (s * |y|) := by
    have h := (Differentiable.lipschitzWith_of_abs_deriv_le hV hD).dist_le_mul (z + s * y) z
    rwa [Real.coe_toNNReal D hD0, Real.dist_eq, Real.dist_eq, add_sub_cancel_left, hsy] at h
  have hsq : (s * |y|) ^ 2 = s ^ 2 * y ^ 2 := by rw [mul_pow, sq_abs]
  have hs2 := sq_nonneg s
  constructor
  · calc |deriv V (z + s * y) ^ 2 - deriv V z ^ 2|
        = |deriv V (z + s * y) - deriv V z| *
            |2 * deriv V z + (deriv V (z + s * y) - deriv V z)| := by
          rw [← abs_mul]; ring_nf
      _ ≤ L * (s * |y|) * (2 * |deriv V z| + L * (s * |y|)) := by
          refine mul_le_mul h1 ((abs_add_le _ _).trans (add_le_add ?_ h1)) (abs_nonneg _)
            (by positivity)
          rw [abs_mul, abs_two]
      _ = s * (2 * L * |deriv V z|) * |y| + s ^ 2 * (L ^ 2 * y ^ 2) := by
          linear_combination L ^ 2 * hsq
      _ ≤ _ := by
          have h4 := mul_le_mul_of_nonneg_left hy' (sq_nonneg L)
          have h5 : 0 ≤ 2 * (L + D ^ 2) * Real.exp ((D + 1) * |y|) := by positivity
          linarith [mul_le_mul_of_nonneg_left h4 hs2, mul_nonneg hs2 h5]
  · have h6 : D * (s * |y|) ≤ D * |y| := mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (abs_nonneg y) hs.2) hD0
    have h7 : (V (z + s * y) - V z) ^ 2 ≤ D ^ 2 * (s ^ 2 * y ^ 2) := by
      rw [← hsq, ← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    refine (Real.abs_exp_sub_one_le_abs_add_sq_mul_exp _).trans ?_
    have h8 := mul_le_mul h7 (Real.exp_le_exp.2 (h3.trans h6)) (Real.exp_pos _).le (by positivity)
    have h9 := mul_le_mul_of_nonneg_left hy (mul_nonneg hs2 (sq_nonneg D))
    have h10 := mul_le_mul_of_nonneg_left hy' (mul_nonneg hs2 hL0)
    have h11 : 0 ≤ 2 * L ^ 2 * Real.exp ((D + 1) * |y|) := by positivity
    have h12 : L * (s * |y|) * (s * |y|) = s ^ 2 * L * y ^ 2 := by linear_combination L * hsq
    linarith [mul_nonneg hs2 h11]

/-- The mean for the tilted law in terms of the increments `X` and `Y` of the function and of the
density, and a lower bound for the normalization. -/
private theorem integral_sub_integral_tilted_mul_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {h g : Ω → ℝ} {v c : ℝ} (hh : Integrable h μ)
    (he : Integrable (fun ω => Real.exp (g ω - c)) μ)
    (hhe : Integrable (fun ω => h ω * Real.exp (g ω - c)) μ) :
    (∫ ω, h ω ∂μ - ∫ ω, h ω ∂μ.tilted g) * ∫ ω, Real.exp (g ω - c) ∂μ =
      (∫ ω, (h ω - v) ∂μ) * (∫ ω, (Real.exp (g ω - c) - 1) ∂μ) -
        ∫ ω, (h ω - v) * (Real.exp (g ω - c) - 1) ∂μ := by
  have hZ := (integral_exp_pos he).ne'
  have h1 : ∫ ω, h ω ∂μ.tilted g =
      (∫ ω, h ω * Real.exp (g ω - c) ∂μ) / ∫ ω, Real.exp (g ω - c) ∂μ := by
    have e (ω : Ω) : Real.exp (g ω) = Real.exp c * Real.exp (g ω - c) := by
      rw [← Real.exp_add, add_sub_cancel]
    simp only [integral_tilted, e, integral_const_mul, smul_eq_mul,
      mul_div_mul_left _ _ (Real.exp_pos c).ne']
    rw [← integral_div]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  have i : Integrable (fun ω => h ω * Real.exp (g ω - c) - v * Real.exp (g ω - c)) μ :=
    hhe.sub (he.const_mul v)
  have i' : Integrable (fun ω => h ω * Real.exp (g ω - c) - v * Real.exp (g ω - c) - h ω) μ :=
    i.sub hh
  have h2 : ∫ ω, (h ω - v) * (Real.exp (g ω - c) - 1) ∂μ = ∫ ω, h ω * Real.exp (g ω - c) ∂μ -
      v * ∫ ω, Real.exp (g ω - c) ∂μ - ∫ ω, h ω ∂μ + v := by
    rw [integral_congr_ae (g := fun ω => h ω * Real.exp (g ω - c) - v * Real.exp (g ω - c)
        - h ω + v)
      (ae_of_all _ fun ω => by ring), integral_add i' (integrable_const _), integral_sub i hh,
      integral_sub hhe (he.const_mul v), integral_const_mul, integral_const,
          probReal_univ, one_smul]
  rw [h2, h1, integral_sub hh (integrable_const _), integral_sub he (integrable_const _)]
  simp only [integral_const, probReal_univ, one_smul]
  field_simp
  ring

/-- The arithmetic of the comparison. -/
private theorem le_of_mul_le_of_exp_neg_le {s D L b I T F J₁ J₂ J₃ K₁ : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hD : 0 ≤ D) (hL : 0 ≤ L) (hb0 : 0 ≤ b) (hb : b ≤ D) (hJ₁ : 0 ≤ J₁) (hJ₂ : 0 ≤ J₂)
    (hK₁ : K₁ = D * (2 * L + 1) * J₁ + J₁ ^ 2 + (D * (2 * L + 1) * J₂ + J₃))
    (hm : (I - T) * F ≤ 2 * s ^ 2 * (2 * L * b * b) + s ^ 3 * ((2 * L * b + b) * J₁ + J₁ ^ 2 +
      ((2 * L * b + b) * J₂ + J₃))) (hF : Real.exp (-(D * s)) ≤ F)
    (hI : b ^ 2 ≤ I + s * (2 * L * D + J₁)) (hK₁0 : 0 ≤ K₁) :
    I - T ≤ 4 * L * s ^ 2 * I + (4 * L * D ^ 3 * Real.exp D + K₁ * Real.exp D +
      4 * L * (2 * L * D + J₁)) * s ^ 3 := by
  have hs0 := hs.1
  have h1 : (I - T) * F ≤ 4 * L * b ^ 2 * s ^ 2 + K₁ * s ^ 3 := by
    have h2 : (2 * L * b + b) * J₁ + J₁ ^ 2 + ((2 * L * b + b) * J₂ + J₃) ≤ K₁ := by
      have h3 : b * (2 * L + 1) * (J₁ + J₂) ≤ D * (2 * L + 1) * (J₁ + J₂) := by gcongr
      linarith
    linarith [mul_le_mul_of_nonneg_left h2 (pow_nonneg hs0 3)]
  have h2 : I - T ≤ (4 * L * b ^ 2 * s ^ 2 + K₁ * s ^ 3) * Real.exp (D * s) := by
    rcases le_total (I - T) 0 with h | h
    · exact h.trans (by positivity)
    · have h3 := (mul_le_mul_of_nonneg_left hF h).trans h1
      rwa [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h3
  have h3 : Real.exp (D * s) ≤ Real.exp D := Real.exp_le_exp.2 (mul_le_of_le_one_right hD hs.2)
  have h4 : Real.exp (D * s) ≤ 1 + D * s * Real.exp D := by
    have h5 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(D * s))) (Real.exp_pos (D * s)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h5
    linarith [mul_le_mul_of_nonneg_left h3 (mul_nonneg hD hs0)]
  have h5 : b ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hb0 hb 2
  calc I - T ≤ 4 * L * b ^ 2 * s ^ 2 * Real.exp (D * s) + K₁ * s ^ 3 * Real.exp (D * s) := by
        linarith
    _ ≤ 4 * L * b ^ 2 * s ^ 2 * (1 + D * s * Real.exp D) + K₁ * s ^ 3 * Real.exp D := by gcongr
    _ = 4 * L * s ^ 2 * b ^ 2 + 4 * L * s ^ 3 * D * Real.exp D * b ^ 2 +
        K₁ * s ^ 3 * Real.exp D := by
        ring
    _ ≤ 4 * L * s ^ 2 * (I + s * (2 * L * D + J₁)) + 4 * L * s ^ 3 * D * Real.exp D * D ^ 2 +
        K₁ * s ^ 3 * Real.exp D := by gcongr
    _ = _ := by ring

/-- The integrability of the remainder terms. -/
private theorem integrable_mul_exp_mul_abs_gaussianReal (a b : ℝ) :
    Integrable (fun y => a * Real.exp (b * |y|)) (gaussianReal 0 1) ∧
      Integrable (fun y => (a * Real.exp (b * |y|)) ^ 2) (gaussianReal 0 1) ∧
      Integrable (fun y => |y| * (a * Real.exp (b * |y|))) (gaussianReal 0 1) := by
  refine ⟨(integrable_exp_mul_abs_gaussianReal _).const_mul _,
    ((integrable_exp_mul_abs_gaussianReal (2 * b)).const_mul (a ^ 2)).congr
      (ae_of_all _ fun y => ?_), ?_⟩
  · have e : Real.exp (2 * b * |y|) = Real.exp (b * |y|) ^ 2 := by
      rw [← Real.exp_nsmul, nsmul_eq_mul, Nat.cast_ofNat, mul_assoc]
    simp only [e, mul_pow]
  · refine ((integrable_exp_mul_abs_gaussianReal (b + 1)).const_mul |a|).mono' (by fun_prop)
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_abs, Real.abs_exp,
      show (b + 1) * |y| = |y| + b * |y| by ring, Real.exp_add, mul_left_comm]
    gcongr
    linarith [Real.add_one_le_exp |y|]

/-- A lower bound for the normalization of the tilted law. -/
private theorem exp_neg_le_integral_exp_sub {V : ℝ → ℝ} {D s : ℝ} (hV : Differentiable ℝ V)
    (hD : ∀ x, |deriv V x| ≤ D) (hs0 : 0 ≤ s) (z : ℝ)
    (he : Integrable (fun y => Real.exp (V (z + s * y) - V z)) (gaussianReal 0 1)) :
    Real.exp (-(D * s)) ≤ ∫ y, Real.exp (V (z + s * y) - V z) ∂gaussianReal 0 1 := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have i1 := (integrable_abs_id_gaussianReal (m := 0) (v := 1)).const_mul (-(D * s))
  have i2 : Integrable (fun y => Real.exp (-(D * s) * |y|)) (gaussianReal 0 1) :=
    integrable_exp_mul_abs_gaussianReal _
  have h1 := ConvexOn.map_integral_le convexOn_exp Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ => Set.mem_univ _) i1 i2
  rw [integral_const_mul] at h1
  refine (Real.exp_le_exp.2 ?_).trans (h1.trans (integral_mono i2 he fun y =>
    Real.exp_le_exp.2 ?_))
  · linarith [mul_le_mul_of_nonneg_left integral_abs_gaussianReal_le_one (mul_nonneg hD0 hs0)]
  · have h := (Differentiable.lipschitzWith_of_abs_deriv_le hV hD).dist_le_mul (z + s * y) z
    rw [Real.coe_toNNReal D hD0, Real.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_mul,
      abs_of_nonneg hs0] at h
    linarith [neg_abs_le (V (z + s * y) - V z)]

/-- The value at the starting point against the mean. -/
private theorem sq_deriv_le_integral_add {V R : ℝ → ℝ} {D L s z : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hL0 : 0 ≤ L) (hb : |deriv V z| ≤ D)
    (hh : Integrable (fun y => deriv V (z + s * y) ^ 2) (gaussianReal 0 1))
    (iR : Integrable (fun y => s ^ 2 * R y) (gaussianReal 0 1))
    (hJ₁ : 0 ≤ ∫ y, R y ∂gaussianReal 0 1)
    (hexp : ∀ y, |deriv V (z + s * y) ^ 2 - deriv V z ^ 2| ≤
      s * (2 * L * |deriv V z|) * |y| + s ^ 2 * R y) :
    deriv V z ^ 2 ≤ ∫ y, deriv V (z + s * y) ^ 2 ∂gaussianReal 0 1 +
      s * (2 * L * D + ∫ y, R y ∂gaussianReal 0 1) := by
  have hs0 := hs.1
  have iθ := integrable_abs_id_gaussianReal (m := 0) (v := 1)
  have h := norm_integral_le_of_norm_le (f := fun y => deriv V (z + s * y) ^ 2 - deriv V z ^ 2)
    (g := fun y => s * (2 * L * |deriv V z|) * |y| + s ^ 2 * R y)
    ((iθ.const_mul _).add iR) (ae_of_all _ fun y => hexp y)
  rw [integral_add (iθ.const_mul _) iR, integral_const_mul, integral_const_mul,
    integral_sub hh (integrable_const _), Real.norm_eq_abs] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  have h1 := mul_le_mul_of_nonneg_left integral_abs_gaussianReal_le_one
    (show 0 ≤ s * (2 * L * |deriv V z|) by positivity)
  have h2 := mul_le_mul_of_nonneg_left hb (show 0 ≤ s * (2 * L) by positivity)
  have h3 := mul_le_mul_of_nonneg_right (pow_le_of_le_one hs0 hs.2 two_ne_zero) hJ₁
  linarith [neg_abs_le (∫ y, deriv V (z + s * y) ^ 2 ∂gaussianReal 0 1 - deriv V z ^ 2)]

/-- **The Gaussian mean and the tilted mean of a squared derivative.** Let `|V'| ≤ D` and
`|V''| ≤ L`. For `s ∈ [0, 1]` the mean of `V'(z + s y) ^ 2` for a standard Gaussian variable `y`
exceeds the mean for the tilted law, with the density proportional to `exp V(z + s y)`, by at most
`4 L s² 𝔼 V'(z + s y) ^ 2 + K s³`. The constant `K` depends on `D` and `L` only. -/
theorem exists_integral_sq_deriv_sub_integral_tilted_le (D L : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {V : ℝ → ℝ}, Differentiable ℝ V → (∀ x, |deriv V x| ≤ D) →
      Differentiable ℝ (deriv V) → (∀ x, |deriv (deriv V) x| ≤ L) →
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, ∫ y, deriv V (z + s * y) ^ 2 ∂gaussianReal 0 1 -
          ∫ y, deriv V (z + s * y) ^ 2 ∂(gaussianReal 0 1).tilted (fun y => V (z + s * y)) ≤
            4 * L * s ^ 2 * ∫ y, deriv V (z + s * y) ^ 2 ∂gaussianReal 0 1 + K * s ^ 3 := by
  by_cases hDL : 0 ≤ D ∧ 0 ≤ L
  swap
  · exact ⟨0, le_rfl, fun _ hD _ hL => absurd ⟨(abs_nonneg _).trans (hD 0),
      (abs_nonneg _).trans (hL 0)⟩ hDL⟩
  obtain ⟨hD0, hL0⟩ := hDL
  set R : ℝ → ℝ := fun y => 2 * (L ^ 2 + L + D ^ 2) * Real.exp ((D + 1) * |y|) with hR
  have hR0 (y : ℝ) : 0 ≤ R y := by positivity
  obtain ⟨iR, iR2, iθR⟩ := integrable_mul_exp_mul_abs_gaussianReal (2 * (L ^ 2 + L + D ^ 2)) (D + 1)
  have iθ := integrable_abs_id_gaussianReal (m := 0) (v := 1)
  set J₁ := ∫ y, R y ∂gaussianReal 0 1
  set J₂ := ∫ y, |y| * R y ∂gaussianReal 0 1
  set J₃ := ∫ y, R y ^ 2 ∂gaussianReal 0 1
  have hJ₁ : 0 ≤ J₁ := integral_nonneg hR0
  have hJ₂ : 0 ≤ J₂ := integral_nonneg fun y => mul_nonneg (abs_nonneg y) (hR0 y)
  have hJ₃ : 0 ≤ J₃ := integral_nonneg fun y => sq_nonneg _
  set K₁ := D * (2 * L + 1) * J₁ + J₁ ^ 2 + (D * (2 * L + 1) * J₂ + J₃) with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  refine ⟨4 * L * D ^ 3 * Real.exp D + K₁ * Real.exp D + 4 * L * (2 * L * D + J₁), by positivity,
    fun {V} hV hD hV' hL s hs z => ?_⟩
  have hs0 := hs.1
  have hb : |deriv V z| ≤ D := hD z
  have hexp y := abs_sq_deriv_sub_le_and_abs_exp_sub_one_le hV hD hV' hL hs z y
  have hVc := hV.continuous
  have hV'c := hV'.continuous
  have hh : Integrable (fun y => deriv V (z + s * y) ^ 2) (gaussianReal 0 1) :=
    .of_bound (by fun_prop) (D ^ 2) (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hD _) 2)
  have he : Integrable (fun y => Real.exp (V (z + s * y) - V z)) (gaussianReal 0 1) := by
    have h := (Differentiable.lipschitzWith_of_abs_deriv_le hV hD).integrable_exp_mul_gaussianReal
      (m := 0) (v := 1) 1 z s
    simpa only [one_mul, sub_eq_add_neg, Real.exp_add] using h.mul_const (Real.exp (-V z))
  have hhe : Integrable (fun y => deriv V (z + s * y) ^ 2 * Real.exp (V (z + s * y) - V z))
      (gaussianReal 0 1) := he.bdd_mul (c := D ^ 2) (by fun_prop) (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hD _) 2)
  have hm := integral_mul_integral_sub_integral_mul_le (μ := gaussianReal 0 1) (θ := fun y => |y|)
    (R := R) hs (by positivity : 0 ≤ 2 * L * |deriv V z|) (abs_nonneg _) hR0 (fun y => (hexp y).1)
    (fun y => (hexp y).2) iθ
        (by simpa only [sq_abs] using TauCeti.integrable_pow_gaussianReal 0 1 2)
    iR iR2 iθR integral_abs_gaussianReal_le_one
    (by simp only [sq_abs, integral_sq_gaussianReal_zero_one, le_refl])
  rw [← integral_sub_integral_tilted_mul_eq hh he hhe] at hm
  set I := ∫ y, deriv V (z + s * y) ^ 2 ∂gaussianReal 0 1
  have hF := exp_neg_le_integral_exp_sub hV hD hs0 z he
  have hI := sq_deriv_le_integral_add hs hL0 hb hh (iR.const_mul _) hJ₁ fun y => (hexp y).1
  exact le_of_mul_le_of_exp_neg_le hs hD0 hL0 (abs_nonneg _) hb hJ₁ hJ₂ hK₁ hm hF
    (by rwa [sq_abs]) hK₁0

end ProbabilityTheory
