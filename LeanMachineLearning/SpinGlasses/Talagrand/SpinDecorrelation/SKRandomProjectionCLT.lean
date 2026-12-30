/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtSub
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Interpolation.Covariance
import LeanMachineLearning.SpinGlasses.Talagrand.SpinDecorrelation.SKCorrelationDecay
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.ParametrizedL2
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.PiFinMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqSub
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Weights
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FinPairs
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.SiteSymmetry

/-!
# A kind of central limit theorem (Talagrand, Section 1.5)

Let `μ` be a probability measure on `ℝ^N` whose overlaps concentrate, `𝔼 (x¹ ⬝ x² / N - q)² ≃ 0`
and `‖x‖² / N ≃ ρ`.  For a standard Gaussian vector `g` the image of `μ` under `x ↦ g ⬝ x / √N` is
nearly the Gaussian of mean `g ⬝ b / √N` (`b` the barycenter of `μ`) and variance `ρ - q`: for a
`C²` function `f` with bounded derivatives,
`U = ∫ f (g ⬝ x / √N) dμ(x)` and `V = 𝔼_ξ f (g ⬝ b / √N + ξ √(ρ - q))` satisfy `𝔼_g (U - V)² ≃ 0`.

This file proves a quantitative form for a finite Gibbs state: with weights `w` on a finite set of
configurations `x_a ∈ ℝ^N` (`SpinGlasses.integral_sq_sub_le`),
`𝔼_g (U - V)² ≤ 2 (2 M₁² + M₀ M₂) (ν |R₁,₂ - q| + ⟨|‖x‖² / N - ρ|⟩)`,
where `M₀, M₁, M₂` bound `|f|, |f'|, |f''|`.  The proof expands the square and compares each of the
three terms with the same reference Gaussian integral through the covariance comparison
`ProbabilityTheory.abs_integral_comp_mul_comp_sub_le`.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Section 1.5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Weights
open scoped Matrix

namespace SpinGlasses

section Block

variable {N : ℕ}

/-- **One expectation of the product `f (u ⬝ ξ) f (v ⬝ ξ)` against the reference.**  For `0 ≤ q ≤ ρ`
let `T` be the Gaussian integral `𝔼 f (u₀ ⬝ ζ) f (v₀ ⬝ ζ)` for the vectors
`u₀ = (√q, √(ρ - q), 0)`, `v₀ = (√q, 0, √(ρ - q))` of Gram matrix `[[ρ, q], [q, ρ]]`.  Then for a
Gaussian block `g` of dimension `N` and an independent Gaussian block `ξ` of dimension two,
`|𝔼 f (u₁ ⬝ g + u₂ ⬝ ξ) f (v₁ ⬝ g + v₂ ⬝ ξ) - T| ≤
  M₁² |u ⬝ v - q| + ½ M₀ M₂ (|u ⬝ u - ρ| + |v ⬝ v - ρ|)`
with the combined vectors `u = (u₁, u₂)`, `v = (v₁, v₂)`. -/
theorem abs_integral_block_sub_le {q ρ : ℝ} (hq : 0 ≤ q) (hqρ : q ≤ ρ) (u₁ v₁ : Fin N → ℝ)
    (u₂ v₂ : Fin 2 → ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M0 M1 M2 : ℝ}
    (h0 : ∀ x, |f x| ≤ M0) (h1 : ∀ x, |deriv f x| ≤ M1) (h2 : ∀ x, |deriv (deriv f) x| ≤ M2) :
    |∫ g, ∫ ξ, f (u₁ ⬝ᵥ g + u₂ ⬝ᵥ ξ) * f (v₁ ⬝ᵥ g + v₂ ⬝ᵥ ξ)
          ∂(Measure.pi fun _ : Fin 2 => gaussianReal 0 1) ∂(Measure.pi fun _ : Fin N =>
            gaussianReal 0 1) -
        ∫ ζ, f (![Real.sqrt q, Real.sqrt (ρ - q), 0] ⬝ᵥ ζ) *
          f (![Real.sqrt q, 0, Real.sqrt (ρ - q)] ⬝ᵥ ζ)
          ∂(Measure.pi fun _ : Fin 3 => gaussianReal 0 1)| ≤
      M1 ^ 2 * |u₁ ⬝ᵥ v₁ + u₂ ⬝ᵥ v₂ - q| +
        M0 * M2 / 2 * (|u₁ ⬝ᵥ u₁ + u₂ ⬝ᵥ u₂ - ρ| + |v₁ ⬝ᵥ v₁ + v₂ ⬝ᵥ v₂ - ρ|) := by
  have hFm : Measurable fun y : Fin 2 → ℝ => f (y 0) * f (y 1) :=
    (contDiff_pair_mul hf hf).continuous.measurable
  have hM0 : 0 ≤ M0 := (abs_nonneg _).trans (h0 0)
  have hbridge := integral_integral_dotProduct_add (κ := Fin 2) ![u₁, v₁] ![u₂, v₂]
    (F := fun y : Fin 2 → ℝ => f (y 0) * f (y 1)) hFm (B := M0 * M0) (fun y =>
      abs_mul_le_mul_of_abs_le (h0 _) (h0 _))
  have hcomp := abs_integral_comp_mul_comp_sub_le (u := Sum.elim u₁ u₂) (v := Sum.elim v₁ v₂)
    (u' := ![Real.sqrt q, Real.sqrt (ρ - q), 0]) (v' := ![Real.sqrt q, 0, Real.sqrt (ρ - q)])
    hf h0 h1 h2
  have e1 : ![Real.sqrt q, Real.sqrt (ρ - q), 0] ⬝ᵥ ![Real.sqrt q, 0, Real.sqrt (ρ - q)] = q := by
    simp [dotProduct, Fin.sum_univ_three, Real.mul_self_sqrt hq]
  have e2 : ![Real.sqrt q, Real.sqrt (ρ - q), 0] ⬝ᵥ ![Real.sqrt q, Real.sqrt (ρ - q), 0] = ρ := by
    simp [dotProduct, Fin.sum_univ_three, Real.mul_self_sqrt hq,
      Real.mul_self_sqrt (sub_nonneg.2 hqρ)]
  have e3 : ![Real.sqrt q, 0, Real.sqrt (ρ - q)] ⬝ᵥ ![Real.sqrt q, 0, Real.sqrt (ρ - q)] = ρ := by
    simp [dotProduct, Fin.sum_univ_three, Real.mul_self_sqrt hq,
      Real.mul_self_sqrt (sub_nonneg.2 hqρ)]
  have e4 : ∀ x y : Fin N → ℝ, ∀ x' y' : Fin 2 → ℝ,
      Sum.elim x x' ⬝ᵥ Sum.elim y y' = x ⬝ᵥ y + x' ⬝ᵥ y' := fun x y x' y' => by
    simp [dotProduct, Fintype.sum_sum_type]
  simp only [e1, e2, e3, e4] at hcomp
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hbridge
  rw [hbridge, abs_sub_comm]
  refine hcomp.trans (le_of_eq ?_)
  simp only [abs_sub_comm q, abs_sub_comm ρ]

/-- The smoothing `c ↦ ∫ f (c + s ξ) dμ(ξ)` of a bounded continuous function against a finite
measure (for instance the standard Gaussian) is continuous. -/
theorem continuous_integral_comp_add_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Continuous f) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) (μ : Measure ℝ)
    [IsFiniteMeasure μ] (s : ℝ) : Continuous fun c : ℝ => ∫ ξ, f (c + s * ξ) ∂μ :=
  continuous_of_dominated (bound := fun _ => M)
    (fun c => (hf.comp (by fun_prop : Continuous fun ξ : ℝ => c + s * ξ)).aestronglyMeasurable)
    (fun c => ae_of_all _ fun ξ => hM _) (integrable_const _)
    (ae_of_all _ fun ξ => hf.comp (by fun_prop))

end Block

section Gibbs

variable {N : ℕ}

/-- **The general form of the comparison.**  Let `u_p ∈ ℝ^N` and `s_p ∈ ℝ` be finitely many vectors
and scalars and let `v_p` be weights with sum zero.  For independent standard Gaussian `g` and `ξ`,
`𝔼_g (∑_p v_p 𝔼_ξ f (u_p ⬝ g + s_p ξ))²` is small if all products `u_p ⬝ u_p'` are close to `q` and
all variances `‖u_p‖² + s_p²` are close to `ρ`.  Indeed the square expands into the double sum of
`v_p v_p' 𝔼 f (u_p ⬝ g + s_p ξ) f (u_p' ⬝ g + s_p' ξ')`, and by `abs_integral_block_sub_le` these
expectations are close to a number that does not depend on `p` and `p'`. -/
theorem integral_sq_sum_smoothing_le {P : Type*} [Fintype P] {v : P → ℝ} (hv : ∑ p, v p = 0)
    (u : P → Fin N → ℝ) (s : P → ℝ) {q ρ : ℝ} (hq : 0 ≤ q) (hqρ : q ≤ ρ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) {M0 M1 M2 : ℝ} (h0 : ∀ x, |f x| ≤ M0) (h1 : ∀ x, |deriv f x| ≤ M1)
    (h2 : ∀ x, |deriv (deriv f) x| ≤ M2) :
    ∫ g, (∑ p, v p * ∫ ξ, f (u p ⬝ᵥ g + s p * ξ) ∂(gaussianReal 0 1)) ^ 2
        ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) ≤
      M1 ^ 2 * ∑ p, ∑ p', |v p| * |v p'| * |u p ⬝ᵥ u p' - q| +
        M0 * M2 * ((∑ p, |v p|) * ∑ p, |v p| * |u p ⬝ᵥ u p + s p * s p - ρ|) := by
  let W : P → (Fin N → ℝ) → ℝ := fun p g => ∫ ξ, f (u p ⬝ᵥ g + s p * ξ) ∂(gaussianReal 0 1)
  have hWc (p : P) : Continuous (W p) :=
    (continuous_integral_comp_add_mul hf.continuous h0 (gaussianReal 0 1) (s p)).comp
      (f := fun g => u p ⬝ᵥ g) (by simp only [dotProduct]; fun_prop)
  have hWb (p : P) (g : Fin N → ℝ) : |W p g| ≤ M0 := by
    exact norm_integral_le_of_ae_norm_le (μ := gaussianReal 0 1)
      (f := fun ξ => f (u p ⬝ᵥ g + s p * ξ)) (ae_of_all _ fun ξ => h0 _)
  have hint (p p' : P) : Integrable (fun g => v p * v p' * (W p g * W p' g))
      (Measure.pi fun _ : Fin N => gaussianReal 0 1) :=
    (Integrable.of_bound ((hWc p).mul (hWc p')).aestronglyMeasurable (M0 * M0)
      (ae_of_all _ fun g => abs_mul_le_mul_of_abs_le (hWb p g) (hWb p' g))).const_mul _
  obtain ⟨T, hT⟩ : ∃ T : ℝ, ∀ p p', |∫ g, W p g * W p' g
      ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) - T| ≤ M1 ^ 2 * |u p ⬝ᵥ u p' - q| +
      M0 * M2 / 2 * (|u p ⬝ᵥ u p + s p * s p - ρ| + |u p' ⬝ᵥ u p' + s p' * s p' - ρ|) := by
    refine ⟨∫ ζ, f (![√q, √(ρ - q), 0] ⬝ᵥ ζ) * f (![√q, 0, √(ρ - q)] ⬝ᵥ ζ)
      ∂(Measure.pi fun _ : Fin 3 => gaussianReal 0 1), fun p p' => le_of_eq_of_le ?_
        ((abs_integral_block_sub_le hq hqρ (u p) (u p') ![s p, 0] ![0, s p']
          hf h0 h1 h2).trans_eq ?_)⟩
    · refine congrArg (fun x => |x - _|) (integral_congr_ae (ae_of_all _ fun g => ?_))
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul,
        add_zero, zero_add]
      exact (integral_pi_fin_two_mul_fun (gaussianReal 0 1) (fun x => f (u p ⬝ᵥ g + s p * x))
        fun x => f (u p' ⬝ᵥ g + s p' * x)).symm
    · simp [dotProduct, Fin.sum_univ_two]
  have hvT : ∑ p, ∑ p', v p * v p' * T = 0 := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum, hv, mul_zero, zero_mul,
      Finset.sum_const_zero]
  calc _ = ∑ p, ∑ p', v p * v p' * (∫ g, W p g * W p' g
          ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) - T) := by
        simp only [mul_sub, Finset.sum_sub_distrib, hvT, sub_zero]
        simp_rw [sq_sum_mul_eq]
        rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun p' _ => hint p p']
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [integral_finsetSum _ fun p' _ => hint p p']
        simp only [integral_const_mul, W]
    _ ≤ ∑ p, ∑ p', |v p| * |v p'| * (M1 ^ 2 * |u p ⬝ᵥ u p' - q| + M0 * M2 / 2 *
          (|u p ⬝ᵥ u p + s p * s p - ρ| + |u p' ⬝ᵥ u p' + s p' * s p' - ρ|)) := by
        refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun p' _ => ?_
        rw [← abs_mul]
        exact (le_abs_self _).trans ((abs_mul _ _).trans_le
          (mul_le_mul_of_nonneg_left (hT p p') (abs_nonneg _)))
    _ = _ := by
        have e (p p' : P) (A B D : ℝ) : |v p| * |v p'| * (M1 ^ 2 * A + M0 * M2 / 2 * (B + D)) =
            M1 ^ 2 * (|v p| * |v p'| * A) + M0 * M2 / 2 * (|v p| * B * |v p'|) +
              M0 * M2 / 2 * (|v p| * (|v p'| * D)) := by ring
        simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        ring

/-- **The central limit theorem of Section 1.5 for one finite Gibbs state.**  With weights `w` on
configurations `x_a ∈ ℝ^N`, barycenter `b = ∑ w_a x_a` and `R(a, a') = x_a ⬝ x_a' / N`,
`𝔼_g (∑ w_a f (g ⬝ x_a / √N) - 𝔼_ξ f (g ⬝ b / √N + ξ √(ρ - q)))²` is at most
`2 (2 M₁² + M₀ M₂)` times `⟨|R₁,₂ - q|⟩ + ⟨|R₁,₁ - ρ|⟩`.  This is
`integral_sq_sum_smoothing_le` for the vectors `x_a / √N`, without smoothing, together with
`b / √N`, which has the weight `-1` and the smoothing `√(ρ - q)`. -/
theorem integral_sq_sub_le {α : Type*} [Fintype α] (x : α → Fin N → ℝ) {w : α → ℝ}
    (hw : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1) {q ρ : ℝ} (hq : 0 ≤ q) (hqρ : q ≤ ρ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) {M0 M1 M2 : ℝ} (h0 : ∀ x, |f x| ≤ M0) (h1 : ∀ x, |deriv f x| ≤ M1)
    (h2 : ∀ x, |deriv (deriv f) x| ≤ M2) :
    ∫ g, (∑ a, w a * f ((Real.sqrt N)⁻¹ * (x a ⬝ᵥ g)) -
        ∫ ξ, f ((Real.sqrt N)⁻¹ * ((∑ a, w a • x a) ⬝ᵥ g) + Real.sqrt (ρ - q) * ξ)
          ∂(gaussianReal 0 1)) ^ 2 ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) ≤
      2 * (2 * M1 ^ 2 + M0 * M2) * (∑ a, ∑ a', w a * w a' *
          |(N : ℝ)⁻¹ * (x a ⬝ᵥ x a') - q| + ∑ a, w a * |(N : ℝ)⁻¹ * (x a ⬝ᵥ x a) - ρ|) := by
  have hM : 0 ≤ M0 * M2 := mul_nonneg ((abs_nonneg _).trans (h0 0)) ((abs_nonneg _).trans (h2 0))
  have hR (y z : Fin N → ℝ) :
      (√(N : ℝ))⁻¹ • y ⬝ᵥ (√(N : ℝ))⁻¹ • z = (N : ℝ)⁻¹ * (y ⬝ᵥ z) := by
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc,
      Real.inv_sqrt_mul_self (Nat.cast_nonneg N)]
  obtain ⟨b, hb⟩ : ∃ b, b = ∑ a, w a • x a := ⟨_, rfl⟩
  have h := integral_sq_sum_smoothing_le (N := N) (P := Option α) (v := fun p => p.elim (-1) w)
    (by simp [Fintype.sum_option, hw1]) (fun p => (√(N : ℝ))⁻¹ • p.elim b x)
    (fun p => p.elim √(ρ - q) fun _ => 0) hq hqρ hf h0 h1 h2
  simp only [Fintype.sum_option, Option.elim, hR, smul_dotProduct, smul_eq_mul, abs_neg, abs_one,
    one_mul, mul_one, abs_of_nonneg (hw _), hw1, zero_mul, add_zero, integral_const, probReal_univ,
    neg_one_mul, neg_add_eq_sub, Real.mul_self_sqrt (sub_nonneg.2 hqρ), one_add_one_eq_two,
    dotProduct_comm b (x _)] at h
  rw [← hb]
  refine h.trans ?_
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁, ε₁ = ∑ a, ∑ a', w a * w a' * |(N : ℝ)⁻¹ * (x a ⬝ᵥ x a') - q| :=
    ⟨_, rfl⟩
  have hxb (a : α) : |(N : ℝ)⁻¹ * (x a ⬝ᵥ b) - q| ≤
      ∑ a', w a' * |(N : ℝ)⁻¹ * (x a ⬝ᵥ x a') - q| := by
    refine le_of_eq_of_le (congrArg abs ?_) (abs_sum_mul_le_sum_mul_abs hw)
    simp only [mul_sub, Finset.sum_sub_distrib, TauCeti.sum_mul_const_of_sum_eq_one hw1, hb,
      dotProduct_sum, dotProduct_smul, smul_eq_mul, Finset.mul_sum, mul_left_comm]
  have h₁ : ∑ a, w a * |(N : ℝ)⁻¹ * (x a ⬝ᵥ b) - q| ≤ ε₁ := by
    simp only [hε₁, mul_assoc, ← Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hxb a) (hw a)
  have h₂ : |(N : ℝ)⁻¹ * (b ⬝ᵥ b) - q| ≤ ε₁ := by
    refine le_trans (le_of_eq_of_le (congrArg abs ?_) (abs_sum_mul_le_sum_mul_abs hw)) h₁
    simp only [mul_sub, Finset.sum_sub_distrib, TauCeti.sum_mul_const_of_sum_eq_one hw1]
    nth_rewrite 1 [hb]
    simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul, Finset.mul_sum, mul_left_comm]
  have h₃ : 0 ≤ ∑ a, w a * |(N : ℝ)⁻¹ * (x a ⬝ᵥ x a) - ρ| :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (abs_nonneg _)
  rw [show (N : ℝ)⁻¹ * (b ⬝ᵥ b) + (ρ - q) - ρ = (N : ℝ)⁻¹ * (b ⬝ᵥ b) - q by ring, ← hε₁]
  rw [Finset.sum_add_distrib, ← hε₁]
  have h₄ := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₂ h₁) h₁) (sq_nonneg M1)
  have h₅ := mul_le_mul_of_nonneg_left h₂ hM
  linarith [mul_nonneg (sq_nonneg M1) h₃]

end Gibbs

section SK

/-- **A kind of central limit theorem for the SK Gibbs measure (Talagrand, Section 1.5).**  For
`β² < 1/4` at the fixed point `q`, a standard Gaussian vector `z` of projection directions and a
`C²` function `f` with `|f| ≤ M₀`, `|f'| ≤ M₁`, `|f''| ≤ M₂`, the Gibbs average
`U = ⟨f (σ ⬝ z / √N)⟩` is close in mean square, over `z` and the disorder, to the Gaussian
average `V = 𝔼_ξ f (⟨σ⟩ ⬝ z / √N + ξ √(1 - q))`, where `⟨σ⟩` is the vector of magnetizations:
`𝔼 (U - V)² ≤ 2 (2 M₁² + M₀ M₂) √(K / N)` with the overlap constant `K` of
`sk_expected_sq_overlap_le`. -/
theorem sk_random_projection_le {N : ℕ} (hN : 0 < N) (β h q : ℝ)
    (hfix : ∫ x : ℝ, Real.tanh (β * Real.sqrt q * x + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (hβ : β ^ 2 < 1 / 4) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M0 M1 M2 : ℝ}
    (h0 : ∀ x, |f x| ≤ M0) (h1 : ∀ x, |deriv f x| ≤ M1) (h2 : ∀ x, |deriv (deriv f) x| ≤ M2) :
    ∫ g : FinPairs N → ℝ, ∫ z : Fin N → ℝ,
        (∫ σ : Fin N → ℤˣ, f ((Real.sqrt N)⁻¹ * ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ z))
            ∂(Measure.count.tilted fun a => (Real.sqrt N)⁻¹ * β *
              (∑ p : FinPairs N, g p * ((a p.val.1 : ℤ) : ℝ) * ((a p.val.2 : ℤ) : ℝ)) +
              h * ∑ i, ((a i : ℤ) : ℝ)) -
          ∫ ξ, f ((Real.sqrt N)⁻¹ * ((fun i => ∫ σ : Fin N → ℤˣ, ((σ i : ℤ) : ℝ)
              ∂(Measure.count.tilted fun a => (Real.sqrt N)⁻¹ * β *
                (∑ p : FinPairs N, g p * ((a p.val.1 : ℤ) : ℝ) * ((a p.val.2 : ℤ) : ℝ)) +
                h * ∑ i, ((a i : ℤ) : ℝ))) ⬝ᵥ z) + Real.sqrt (1 - q) * ξ)
            ∂(gaussianReal 0 1)) ^ 2 ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1)
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ≤
      2 * (2 * M1 ^ 2 + M0 * M2) *
        Real.sqrt (((Real.sqrt (1 / 2 - 2 * β ^ 2))⁻¹ - 1) / ((1 / 4 - β ^ 2) * N)) := by
  have hq01 := fixedPoint_mem_Icc hfix
  obtain ⟨E, hE⟩ : ∃ E : (FinPairs N → ℝ) → (Fin N → ℤˣ) → ℝ, ∀ g a, E g a =
      (Real.sqrt N)⁻¹ * β *
        (∑ p : FinPairs N, g p * ((a p.val.1 : ℤ) : ℝ) * ((a p.val.2 : ℤ) : ℝ)) +
        h * ∑ i, ((a i : ℤ) : ℝ) := ⟨_, fun _ _ => rfl⟩
  simp only [← hE]
  obtain ⟨hw0, hw1, hwm, -⟩ := sk_gibbsWeight_siteSymmetric β h E hE
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hpt (g : FinPairs N → ℝ) := integral_sq_sub_le
    (fun (σ : Fin N → ℤˣ) i => ((σ i : ℤ) : ℝ)) (hw0 g) (hw1 g) hq01.1 (ρ := 1) hq01.2 hf h0 h1 h2
  simp only [dotProduct_units_cast_self, Fintype.card_fin, inv_mul_cancel₀ hN0, sub_self, abs_zero,
    mul_zero, Finset.sum_const_zero, add_zero] at hpt
  have hM : 0 ≤ 2 * (2 * M1 ^ 2 + M0 * M2) := by
    have := mul_nonneg ((abs_nonneg _).trans (h0 0)) ((abs_nonneg _).trans (h2 0))
    positivity
  have hb (g : FinPairs N → ℝ) : (fun i => ∑ σ : Fin N → ℤˣ,
      Real.exp (E g σ) / (∑ b, Real.exp (E g b)) * ((σ i : ℤ) : ℝ)) =
      ∑ σ : Fin N → ℤˣ, (Real.exp (E g σ) / ∑ b, Real.exp (E g b)) • fun i => ((σ i : ℤ) : ℝ) := by
    funext i
    simp [Finset.sum_apply]
  simp only [integral_count_tilted_smul, smul_eq_mul, hb]
  refine (integral_mono_of_nonneg (ae_of_all _ fun g => integral_nonneg fun z => sq_nonneg _)
    ((integrable_comp_weights hw0 hw1 hwm (Ψ := fun v : (Fin N → ℤˣ) → ℝ => ∑ a, ∑ a',
      v a * v a' * |(N : ℝ)⁻¹ * ((fun i => ((a i : ℤ) : ℝ)) ⬝ᵥ fun i => ((a' i : ℤ) : ℝ)) - q|)
      (by fun_prop)).const_mul _) (ae_of_all _ hpt)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left ((integral_sum_sum_abs_le_sqrt hw0 hw1 hwm _).trans
    (Real.sqrt_le_sqrt (sk_expected_sq_overlap_le_weights hN β h q hfix hβ E hE))) hM

end SK

end SpinGlasses
