/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.SymmetricTilt
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.TiltedAssociation
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.GaussianTiltedVariance
import LeanMachineLearning.ForMathlib.Probability.Moments.Tilted.TiltedVariance
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# The variance of an even Gaussian tilt decreases with the field

Let `u` be an even function on `ℝ`, and consider the law with the density proportional to `exp (u z
+ x z)` with respect to the standard Gaussian measure. If `u'` is concave on `[0, ∞)`, then the
variance of this law is a decreasing function of the field `x ≥ 0`. This is the inequality of
Griffiths, Hurst and Sherman for one variable: the third cumulant is nonpositive.

The proof uses two independent copies `z, z'` and no third moment. The sum `p` and the difference
`q`, divided by `√2`, are independent Gaussian variables without the tilt. With the tilt, the second
moment of `q` for given `p` decreases with `|p|`, by the association inequality for tilted measures.
The field acts only on `p`, and it moves `|p|` to larger values. So the mean of `q²`, which is the
variance, decreases.

## Main results

* `ProbabilityTheory.antitoneOn_variance_tilted_add_mul_gaussianReal`: the inequality. The
  hypothesis on `u` is an inequality for eight values of `u`, which needs no derivatives;
  `Function.Even.add_add_le_of_antitoneOn_deriv_deriv` proves it if `u''` decreases on `[0, ∞)`.

## References

* R. S. Ellis, J. L. Monroe and C. M. Newman, *The GHS and other correlation inequalities for a
  class of even ferromagnets*, Communications in Mathematical Physics 46 (1976).
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace ProbabilityTheory

variable {u : ℝ → ℝ} {K : ℝ≥0}

local notation "γ" => gaussianReal 0 1

/-- The sum of the exponents of two independent copies, in the rotated coordinates. -/
local notation "pairExp[" u ", " p ", " q "]" => u ((√2)⁻¹ * (p - q)) + u ((√2)⁻¹ * (p + q))

/-- Powers up to the order `2` have exponential growth. -/
private theorem abs_pow_le_two_mul_exp {n : ℕ} (hn : n ≤ 2) (z : ℝ) :
    |z ^ n| ≤ 2 * Real.exp (1 * |z|) := by
  have h := Real.quadratic_le_exp_of_nonneg (abs_nonneg z)
  have h0 := abs_nonneg z
  rw [abs_pow, one_mul]
  interval_cases n
  · linarith [sq_nonneg |z|, pow_zero |z|]
  · linarith [sq_nonneg |z|, pow_one |z|]
  · linarith

private theorem integrable_pow_mul_exp (hu : LipschitzWith K u) {n : ℕ} (hn : n ≤ 2) :
    Integrable (fun z => z ^ n * Real.exp (u z)) γ := by
  have h := integrable_tilted_gaussianReal_of_abs_le_exp hu (W := fun z => z ^ n) (by fun_prop)
    (abs_pow_le_two_mul_exp hn) 1 0 1
  simp only [one_mul, zero_add] at h
  have he := hu.integrable_exp_mul_gaussianReal (m := 0) (v := 1) 1 0 1
  simp only [one_mul, zero_add] at he
  simpa only [smul_eq_mul, mul_comm] using (integrable_tilted_iff he _).1 h

private theorem lipschitzWith_add_mul (hu : LipschitzWith K u) (x : ℝ) :
    LipschitzWith (K + ‖x‖₊) fun z => u z + x * z :=
  hu.add ((lipschitzWith_iff_norm_sub_le).2 fun a b => by rw [← mul_sub, norm_mul]; rfl)

private theorem lipschitzWith_pairExp (hu : LipschitzWith K u) (p : ℝ) :
    LipschitzWith (K * ‖(√2)⁻¹‖₊ + K * ‖(√2)⁻¹‖₊) fun q => pairExp[u, p, q] := by
  refine (hu.comp ((lipschitzWith_iff_norm_sub_le).2 fun a b => ?_)).add
    (hu.comp ((lipschitzWith_iff_norm_sub_le).2 fun a b => ?_))
  · rw [← mul_sub, norm_mul, sub_sub_sub_cancel_left, norm_sub_rev]; rfl
  · rw [← mul_sub, norm_mul, add_sub_add_left_eq_sub]; rfl

private theorem integrable_pow_mul_exp_pairExp (hu : LipschitzWith K u) {n : ℕ} (hn : n ≤ 2)
    (p : ℝ) : Integrable (fun q => q ^ n * Real.exp pairExp[u, p, q]) γ :=
  integrable_pow_mul_exp (lipschitzWith_pairExp hu p) hn

private theorem integrable_exp_pairExp (hu : LipschitzWith K u) (p : ℝ) :
    Integrable (fun q => Real.exp pairExp[u, p, q]) γ := by
  simpa only [pow_zero, one_mul] using integrable_pow_mul_exp_pairExp hu (Nat.zero_le 2) p

/-- The rotation of two independent copies: the integral of an observable `Φ` of the difference
`(z' - z) / √2`. -/
private theorem integral_rotated (hu : LipschitzWith K u) (x : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ)
    (hi : Integrable (fun z : ℝ × ℝ => Φ ((√2)⁻¹ * (z.2 - z.1)) *
      (Real.exp (u z.1 + x * z.1) * Real.exp (u z.2 + x * z.2))) (Measure.prod γ γ)) :
    Integrable (fun p => (∫ q, Φ q * Real.exp pairExp[u, p, q] ∂γ) * Real.exp (√2 * x * p)) γ ∧
      ∫ p, (∫ q, Φ q * Real.exp pairExp[u, p, q] ∂γ) * Real.exp (√2 * x * p) ∂γ =
        ∫ z : ℝ × ℝ, Φ ((√2)⁻¹ * (z.2 - z.1)) *
          (Real.exp (u z.1 + x * z.1) * Real.exp (u z.2 + x * z.2)) ∂Measure.prod γ γ := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have h0 : √2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  have hc : (√2)⁻¹ * (√2)⁻¹ = 1 / 2 := by rw [← mul_inv, h2, one_div]
  have hR := IsGaussian.measurePreserving_rotation (μ := γ) (by simp) (ρ := (√2)⁻¹) (σ := -(√2)⁻¹)
    (by rw [neg_sq, sq, hc]; norm_num)
  have e (w : ℝ × ℝ) : Φ ((√2)⁻¹ * ((-(-(√2)⁻¹) • w.1 + (√2)⁻¹ • w.2) -
      ((√2)⁻¹ • w.1 + -(√2)⁻¹ • w.2))) *
        (Real.exp (u ((√2)⁻¹ • w.1 + -(√2)⁻¹ • w.2) + x * ((√2)⁻¹ • w.1 + -(√2)⁻¹ • w.2)) *
          Real.exp (u (-(-(√2)⁻¹) • w.1 + (√2)⁻¹ • w.2) +
            x * (-(-(√2)⁻¹) • w.1 + (√2)⁻¹ • w.2))) =
      Φ w.2 * Real.exp pairExp[u, w.1, w.2] * Real.exp (√2 * x * w.1) := by
    simp only [smul_eq_mul, neg_neg]
    rw [show (√2)⁻¹ * ((√2)⁻¹ * w.1 + (√2)⁻¹ * w.2 - ((√2)⁻¹ * w.1 + -(√2)⁻¹ * w.2)) = w.2 by
        linear_combination 2 * w.2 * hc,
      show (√2)⁻¹ * w.1 + -(√2)⁻¹ * w.2 = (√2)⁻¹ * (w.1 - w.2) by ring,
      show (√2)⁻¹ * w.1 + (√2)⁻¹ * w.2 = (√2)⁻¹ * (w.1 + w.2) by ring]
    rw [← Real.exp_add, mul_assoc, ← Real.exp_add]
    have h3 : √2 = 2 * (√2)⁻¹ := by field_simp; linarith
    congr 2
    linear_combination -(x * w.1) * h3
  have hi' : Integrable (fun w : ℝ × ℝ => Φ w.2 * Real.exp pairExp[u, w.1, w.2] *
      Real.exp (√2 * x * w.1)) (Measure.prod γ γ) :=
    Integrable.congr (hR.integrable_comp_of_integrable hi) (ae_of_all _ e)
  have e2 (p : ℝ) : ∫ q, Φ q * Real.exp pairExp[u, p, q] * Real.exp (√2 * x * p) ∂γ =
      (∫ q, Φ q * Real.exp pairExp[u, p, q] ∂γ) * Real.exp (√2 * x * p) := integral_mul_const _ _
  refine ⟨by simpa only [e2] using hi'.integral_prod_left, ?_⟩
  have hum := hu.continuous.measurable
  calc _ = ∫ w : ℝ × ℝ, Φ w.2 * Real.exp pairExp[u, w.1, w.2] * Real.exp (√2 * x * w.1)
        ∂Measure.prod γ γ := by
        rw [integral_prod _ hi']
        simp only [e2]
    _ = _ := by
        conv_rhs => rw [← hR.map_eq]
        rw [integral_map hR.aemeasurable
          (Measurable.aestronglyMeasurable (by fun_prop))]
        exact integral_congr_ae (ae_of_all _ fun w => (e w).symm)

private theorem integral_rotated_one (hu : LipschitzWith K u) (x : ℝ) :
    Integrable (fun p => (∫ q, 1 * Real.exp pairExp[u, p, q] ∂γ) * Real.exp (√2 * x * p)) γ ∧
      ∫ p, (∫ q, 1 * Real.exp pairExp[u, p, q] ∂γ) * Real.exp (√2 * x * p) ∂γ =
        (∫ z, Real.exp (u z + x * z) ∂γ) ^ 2 := by
  have h0 := integrable_pow_mul_exp (lipschitzWith_add_mul hu x) (Nat.zero_le 2)
  simp only [pow_zero, one_mul] at h0
  have h := integral_rotated hu x (Φ := fun _ => 1) measurable_const
    (by simpa only [one_mul] using h0.mul_prod h0)
  refine ⟨h.1, h.2.trans ?_⟩
  simp only [one_mul]
  rw [integral_prod_mul (fun z => Real.exp (u z + x * z)) fun z => Real.exp (u z + x * z), sq]

private theorem integral_rotated_sq (hu : LipschitzWith K u) (x : ℝ) :
    Integrable (fun p => (∫ q, q ^ 2 * Real.exp pairExp[u, p, q] ∂γ) * Real.exp (√2 * x * p)) γ ∧
      ∫ p, (∫ q, q ^ 2 * Real.exp pairExp[u, p, q] ∂γ) * Real.exp (√2 * x * p) ∂γ =
        (∫ z, z ^ 2 * Real.exp (u z + x * z) ∂γ) * ∫ z, Real.exp (u z + x * z) ∂γ -
          (∫ z, z * Real.exp (u z + x * z) ∂γ) ^ 2 := by
  have hi {n : ℕ} (hn : n ≤ 2) := integrable_pow_mul_exp (lipschitzWith_add_mul hu x) hn
  have h0 : Integrable (fun z => Real.exp (u z + x * z)) γ := by
    simpa only [pow_zero, one_mul] using hi (Nat.zero_le 2)
  have h1 : Integrable (fun z => z * Real.exp (u z + x * z)) γ := by
    simpa only [pow_one] using hi one_le_two
  have h2 := hi le_rfl
  have hc : ((√2)⁻¹) ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt zero_le_two, one_div]
  have i1 := (h0.mul_prod h2).const_mul (1 / 2)
  have i2 := (h2.mul_prod h0).const_mul (1 / 2)
  have i3 := h1.mul_prod h1
  have e (z : ℝ × ℝ) : ((√2)⁻¹ * (z.2 - z.1)) ^ 2 *
      (Real.exp (u z.1 + x * z.1) * Real.exp (u z.2 + x * z.2)) =
      1 / 2 * (Real.exp (u z.1 + x * z.1) * (z.2 ^ 2 * Real.exp (u z.2 + x * z.2))) +
        1 / 2 * (z.1 ^ 2 * Real.exp (u z.1 + x * z.1) * Real.exp (u z.2 + x * z.2)) -
        z.1 * Real.exp (u z.1 + x * z.1) * (z.2 * Real.exp (u z.2 + x * z.2)) := by
    rw [mul_pow, hc]
    ring
  have h := integral_rotated hu x (Φ := fun q => q ^ 2) (by fun_prop)
    (((i1.fun_add i2).sub i3).congr (ae_of_all _ fun z => (e z).symm))
  refine ⟨h.1, h.2.trans ?_⟩
  rw [integral_congr_ae (ae_of_all _ e), integral_sub (i1.fun_add i2) i3, integral_add i1 i2]
  simp only [integral_const_mul]
  rw [integral_prod_mul (fun z => Real.exp (u z + x * z)) fun z => z ^ 2 * Real.exp (u z + x * z),
    integral_prod_mul (fun z => z ^ 2 * Real.exp (u z + x * z)) fun z => Real.exp (u z + x * z),
    integral_prod_mul (fun z => z * Real.exp (u z + x * z)) fun z => z * Real.exp (u z + x * z)]
  ring

/-- The variance in the field `x` as a mean over the sum of two independent copies: the variance of
the difference is averaged over the law of the sum. -/
private theorem variance_tilted_add_mul_eq (hu : LipschitzWith K u) (x : ℝ) :
    Var[id; Measure.tilted γ fun z => u z + x * z] =
      (∫ p, (∫ q, q ^ 2 * Real.exp pairExp[u, p, q] ∂γ) * Real.exp (√2 * x * p) ∂γ) /
        ∫ p, (∫ q, 1 * Real.exp pairExp[u, p, q] ∂γ) * Real.exp (√2 * x * p) ∂γ := by
  have h0 := integrable_pow_mul_exp (lipschitzWith_add_mul hu x) (Nat.zero_le 2)
  simp only [pow_zero, one_mul] at h0
  have hZ := (integral_exp_pos h0).ne'
  rw [(integral_rotated_sq hu x).2, (integral_rotated_one hu x).2,
    variance_tilted_eq (X := id) measurable_id.aestronglyMeasurable h0
      (integrable_pow_mul_exp (lipschitzWith_add_mul hu x) le_rfl)]
  simp only [id_eq]
  rw [sub_div, div_pow, sq (∫ z, Real.exp (u z + x * z) ∂γ), mul_div_mul_right _ _ hZ]

/-- The law of the difference of two independent copies, for a given sum `p`, has a second moment
that decreases with `p ≥ 0`. -/
private theorem antitoneOn_integral_sq_tilted_pairExp (hu : LipschitzWith K u)
    (h4 : ∀ p₁ p₂ q₁ q₂, |p₁| ≤ |p₂| → |q₁| ≤ |q₂| →
      u (p₂ - q₂) + u (p₂ + q₂) + (u (p₁ - q₁) + u (p₁ + q₁)) ≤
        u (p₂ - q₁) + u (p₂ + q₁) + (u (p₁ - q₂) + u (p₁ + q₂))) :
    AntitoneOn (fun p => ∫ q, q ^ 2 ∂Measure.tilted γ fun q => pairExp[u, p, q]) (Ici 0) := by
  have hi1 (p : ℝ) := integrable_exp_pairExp hu p
  have hi2 (p : ℝ) : Integrable (fun q => q ^ 2) (Measure.tilted γ fun q => pairExp[u, p, q]) :=
    (integrable_tilted_iff (hi1 p) _).2 (by
      simpa only [smul_eq_mul, mul_comm] using integrable_pow_mul_exp_pairExp hu le_rfl p)
  intro p₁ h1 p₂ h2 h12
  dsimp only
  rw [← neg_le_neg_iff, ← integral_neg, ← integral_neg]
  refine integral_tilted_le_integral_tilted (hi1 p₁) (hi1 p₂) (hi2 p₁).neg (hi2 p₂).neg
    fun a b => ?_
  have h12' : |(√2)⁻¹ * p₁| ≤ |(√2)⁻¹ * p₂| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (mem_Ici.1 h1), abs_of_nonneg (mem_Ici.1 h2)]
    exact mul_le_mul_of_nonneg_left h12 (abs_nonneg _)
  have key {a b : ℝ} (hab : |a| ≤ |b|) := h4 _ _ ((√2)⁻¹ * a) ((√2)⁻¹ * b) h12' (by
    rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left hab (abs_nonneg _))
  simp only [← mul_sub, ← mul_add] at key
  rcases le_total |a| |b| with hab | hab
  · have h5 := key hab
    have h6 := sq_le_sq.2 hab
    exact mul_nonneg (by linarith) (by linarith)
  · have h5 := key hab
    have h6 := sq_le_sq.2 hab
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

/-- **The variance of an even Gaussian tilt decreases with the field** (the inequality of Griffiths,
Hurst and Sherman for one variable). Let `u` be an even Lipschitz function such that
`u (p₂ + q) + u (p₂ - q) - u (p₁ + q) - u (p₁ - q)` decreases with `|q|` for `|p₁| ≤ |p₂|`. Then the
variance of the law with the density proportional to `exp (u z + x z)` with respect to the standard
Gaussian measure is a decreasing function of the field `x ≥ 0`. -/
theorem antitoneOn_variance_tilted_add_mul_gaussianReal (hu : LipschitzWith K u)
    (heven : ∀ z, u (-z) = u z)
    (h4 : ∀ p₁ p₂ q₁ q₂, |p₁| ≤ |p₂| → |q₁| ≤ |q₂| →
      u (p₂ - q₂) + u (p₂ + q₂) + (u (p₁ - q₁) + u (p₁ + q₁)) ≤
        u (p₂ - q₁) + u (p₂ + q₁) + (u (p₁ - q₂) + u (p₁ + q₂))) :
    AntitoneOn (fun x => Var[id; (gaussianReal 0 1).tilted fun z => u z + x * z]) (Ici 0) := by
  set A : ℝ → ℝ := fun p => ∫ q, q ^ 2 * Real.exp pairExp[u, p, q] ∂γ with hA
  set B : ℝ → ℝ := fun p => ∫ q, 1 * Real.exp pairExp[u, p, q] ∂γ with hB
  have hi1 (p : ℝ) := integrable_exp_pairExp hu p
  have hB0 (p : ℝ) : 0 < B p := by
    simp only [hB, one_mul]
    exact integral_exp_pos (hi1 p)
  have hk (p q : ℝ) : pairExp[u, -p, q] = pairExp[u, p, q] := by
    rw [show (√2)⁻¹ * (-p - q) = -((√2)⁻¹ * (p + q)) by ring,
      show (√2)⁻¹ * (-p + q) = -((√2)⁻¹ * (p - q)) by ring]
    rw [heven, heven, add_comm]
  have hAn (p : ℝ) : A (-p) = A p := by simp only [hA, hk]
  have hBn (p : ℝ) : B (-p) = B p := by simp only [hB, hk]
  have hV (p : ℝ) : A p / B p = ∫ q, q ^ 2 ∂Measure.tilted γ fun q => pairExp[u, p, q] := by
    simp only [hA, hB, one_mul, integral_tilted_eq_div]
  have hanti : AntitoneOn (fun p => A p / B p) (Ici 0) := by
    simpa only [hV] using antitoneOn_integral_sq_tilted_pairExp hu h4
  have hiA (x : ℝ) : Integrable (fun p => A p * Real.exp (x * p)) γ ∧
      Integrable (fun p => B p * Real.exp (x * p)) γ := by
    have hx : √2 * (x / √2) = x := mul_div_cancel₀ x (Real.sqrt_pos.2 two_pos).ne'
    have h := (integral_rotated_sq hu (x / √2)).1
    have h' := (integral_rotated_one hu (x / √2)).1
    rw [hx] at h h'
    exact ⟨h, h'⟩
  have eB (x p : ℝ) : Real.exp (Real.log (B p) + x * p) = B p * Real.exp (x * p) := by
    rw [Real.exp_add, Real.exp_log (hB0 p)]
  have eA (x p : ℝ) : A p / B p * Real.exp (Real.log (B p) + x * p) = A p * Real.exp (x * p) := by
    rw [eB, ← mul_assoc, div_mul_cancel₀ _ (hB0 p).ne']
  have h := antitoneOn_integral_tilted_add_mul (ν := gaussianReal 0 1)
    (g := fun p => Real.log (B p))
    (fun p => by rw [hAn, hBn]) (fun p => by rw [hBn]) hanti
    (fun x => by simpa only [eB] using (hiA x).2) fun x => by simpa only [eA] using (hiA x).1
  have e (x : ℝ) : Var[id; (gaussianReal 0 1).tilted fun z => u z + x * z] =
      ∫ p, A p / B p ∂(gaussianReal 0 1).tilted fun p => Real.log (B p) + √2 * x * p := by
    rw [variance_tilted_add_mul_eq hu x, integral_tilted_eq_div]
    simp_rw [eA]
    simp only [eB]
    rfl
  intro x hx y hy hxy
  have h2 := Real.sqrt_nonneg 2
  simp only [e]
  exact h (mul_nonneg h2 hx) (mul_nonneg h2 hy) (mul_le_mul_of_nonneg_left hxy h2)

end ProbabilityTheory
